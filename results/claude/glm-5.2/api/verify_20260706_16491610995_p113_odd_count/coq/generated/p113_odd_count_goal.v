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
Require Import p113_odd_count.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import ptr_array2_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import ptr_array2_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.
From SimpleC.StdLib Require Import string_strategy_goal.
From SimpleC.StdLib Require Import string_strategy_proof.

(*----- Function odd_count -----*)

Definition odd_count_safety_wit_1 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (0 <= lst_size_pre)) (PreH4 : (lst_size_pre <= 100)) (PreH5 : (rows_well_formed_113 rows lst_size_pre )) (PreH6 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH7 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH8 : (problem_113_pre_z rows )) ,
  ((( &( "cur" ) )) # Ptr  |->_)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (PtrArray.undef_full retval_2 lst_size_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  (CharPtrArray2.full lst_pre lst_size_pre rows )
  **  (GlobalStrings LitMap )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition odd_count_safety_wit_2 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (0 <= lst_size_pre)) (PreH4 : (lst_size_pre <= 100)) (PreH5 : (rows_well_formed_113 rows lst_size_pre )) (PreH6 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH7 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH8 : (problem_113_pre_z rows )) ,
  ((( &( "n" ) )) # Int  |->_)
  **  ((( &( "cur" ) )) # Ptr  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (PtrArray.undef_full retval_2 lst_size_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  (CharPtrArray2.full lst_pre lst_size_pre rows )
  **  (GlobalStrings LitMap )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition odd_count_safety_wit_3 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (0 <= lst_size_pre)) (PreH4 : (lst_size_pre <= 100)) (PreH5 : (rows_well_formed_113 rows lst_size_pre )) (PreH6 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH7 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH8 : (problem_113_pre_z rows )) ,
  ((( &( "sum" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> 0)
  **  ((( &( "cur" ) )) # Ptr  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (PtrArray.undef_full retval_2 lst_size_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  (CharPtrArray2.full lst_pre lst_size_pre rows )
  **  (GlobalStrings LitMap )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition odd_count_safety_wit_4 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (0 <= lst_size_pre)) (PreH4 : (lst_size_pre <= 100)) (PreH5 : (rows_well_formed_113 rows lst_size_pre )) (PreH6 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH7 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH8 : (problem_113_pre_z rows )) ,
  ((( &( "ch" ) )) # Int  |->_)
  **  ((( &( "sum" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> 0)
  **  ((( &( "cur" ) )) # Ptr  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (PtrArray.undef_full retval_2 lst_size_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  (CharPtrArray2.full lst_pre lst_size_pre rows )
  **  (GlobalStrings LitMap )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition odd_count_safety_wit_5 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (0 <= lst_size_pre)) (PreH4 : (lst_size_pre <= 100)) (PreH5 : (rows_well_formed_113 rows lst_size_pre )) (PreH6 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH7 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH8 : (problem_113_pre_z rows )) ,
  ((( &( "numlen" ) )) # Int  |->_)
  **  ((( &( "ch" ) )) # Int  |-> 0)
  **  ((( &( "sum" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> 0)
  **  ((( &( "cur" ) )) # Ptr  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (PtrArray.undef_full retval_2 lst_size_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  (CharPtrArray2.full lst_pre lst_size_pre rows )
  **  (GlobalStrings LitMap )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition odd_count_safety_wit_6 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (0 <= lst_size_pre)) (PreH4 : (lst_size_pre <= 100)) (PreH5 : (rows_well_formed_113 rows lst_size_pre )) (PreH6 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH7 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH8 : (problem_113_pre_z rows )) ,
  ((( &( "outlen" ) )) # Int  |->_)
  **  ((( &( "numlen" ) )) # Int  |-> 0)
  **  ((( &( "ch" ) )) # Int  |-> 0)
  **  ((( &( "sum" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> 0)
  **  ((( &( "cur" ) )) # Ptr  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (PtrArray.undef_full retval_2 lst_size_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  (CharPtrArray2.full lst_pre lst_size_pre rows )
  **  (GlobalStrings LitMap )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition odd_count_safety_wit_7 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (0 <= lst_size_pre)) (PreH4 : (lst_size_pre <= 100)) (PreH5 : (rows_well_formed_113 rows lst_size_pre )) (PreH6 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH7 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH8 : (problem_113_pre_z rows )) ,
  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "outlen" ) )) # Int  |-> 0)
  **  ((( &( "numlen" ) )) # Int  |-> 0)
  **  ((( &( "ch" ) )) # Int  |-> 0)
  **  ((( &( "sum" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> 0)
  **  ((( &( "cur" ) )) # Ptr  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (PtrArray.undef_full retval_2 lst_size_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  (CharPtrArray2.full lst_pre lst_size_pre rows )
  **  (GlobalStrings LitMap )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition odd_count_safety_wit_8 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (0 <= lst_size_pre)) (PreH4 : (lst_size_pre <= 100)) (PreH5 : (rows_well_formed_113 rows lst_size_pre )) (PreH6 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH7 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH8 : (problem_113_pre_z rows )) ,
  ((( &( "t" ) )) # Int  |->_)
  **  ((( &( "k" ) )) # Int  |-> 0)
  **  ((( &( "outlen" ) )) # Int  |-> 0)
  **  ((( &( "numlen" ) )) # Int  |-> 0)
  **  ((( &( "ch" ) )) # Int  |-> 0)
  **  ((( &( "sum" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> 0)
  **  ((( &( "cur" ) )) # Ptr  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (PtrArray.undef_full retval_2 lst_size_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  (CharPtrArray2.full lst_pre lst_size_pre rows )
  **  (GlobalStrings LitMap )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition odd_count_safety_wit_9 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (0 <= lst_size_pre)) (PreH4 : (lst_size_pre <= 100)) (PreH5 : (rows_well_formed_113 rows lst_size_pre )) (PreH6 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH7 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH8 : (problem_113_pre_z rows )) ,
  (store_stringLit (LitMap (("the number of odd elements in the string i of the input."%string))) ("the number of odd elements in the string i of the input."%string) )
  **  (GlobalStrings_missing LitMap (cons (("the number of odd elements in the string i of the input."%string)) ((@nil string))) )
  **  ((( &( "tpl" ) )) # Ptr  |->_)
  **  ((( &( "t" ) )) # Int  |-> 0)
  **  ((( &( "k" ) )) # Int  |-> 0)
  **  ((( &( "outlen" ) )) # Int  |-> 0)
  **  ((( &( "numlen" ) )) # Int  |-> 0)
  **  ((( &( "ch" ) )) # Int  |-> 0)
  **  ((( &( "sum" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> 0)
  **  ((( &( "cur" ) )) # Ptr  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (PtrArray.undef_full retval_2 lst_size_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  (CharPtrArray2.full lst_pre lst_size_pre rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition odd_count_safety_wit_10 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (0 <= lst_size_pre)) (PreH4 : (lst_size_pre <= 100)) (PreH5 : (rows_well_formed_113 rows lst_size_pre )) (PreH6 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH7 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH8 : (problem_113_pre_z rows )) ,
  ((( &( "numbuf" ) )) # Ptr  |->_)
  **  (store_stringLit (LitMap (("the number of odd elements in the string i of the input."%string))) ("the number of odd elements in the string i of the input."%string) )
  **  (GlobalStrings_missing LitMap (cons (("the number of odd elements in the string i of the input."%string)) ((@nil string))) )
  **  ((( &( "tpl" ) )) # Ptr  |-> ((LitMap (("the number of odd elements in the string i of the input."%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "t" ) )) # Int  |-> 0)
  **  ((( &( "k" ) )) # Int  |-> 0)
  **  ((( &( "outlen" ) )) # Int  |-> 0)
  **  ((( &( "numlen" ) )) # Int  |-> 0)
  **  ((( &( "ch" ) )) # Int  |-> 0)
  **  ((( &( "sum" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> 0)
  **  ((( &( "cur" ) )) # Ptr  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (PtrArray.undef_full retval_2 lst_size_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  (CharPtrArray2.full lst_pre lst_size_pre rows )
|--
  “ (32 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 32) ”
.

Definition odd_count_safety_wit_11 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (0 <= lst_size_pre)) (PreH5 : (lst_size_pre <= 100)) (PreH6 : (rows_well_formed_113 rows lst_size_pre )) (PreH7 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH9 : (problem_113_pre_z rows )) ,
  ((( &( "i" ) )) # Int  |->_)
  **  (CharArray.undef_full retval_3 32 )
  **  (GlobalStrings LitMap )
  **  ((( &( "numbuf" ) )) # Ptr  |-> retval_3)
  **  ((( &( "tpl" ) )) # Ptr  |-> ((LitMap (("the number of odd elements in the string i of the input."%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "t" ) )) # Int  |-> 0)
  **  ((( &( "k" ) )) # Int  |-> 0)
  **  ((( &( "outlen" ) )) # Int  |-> 0)
  **  ((( &( "numlen" ) )) # Int  |-> 0)
  **  ((( &( "ch" ) )) # Int  |-> 0)
  **  ((( &( "sum" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> 0)
  **  ((( &( "cur" ) )) # Ptr  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (PtrArray.undef_full retval_2 lst_size_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  (CharPtrArray2.full lst_pre lst_size_pre rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition odd_count_safety_wit_12 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (cur0: Z) (data0: Z) (output_rows0: (@list (@list Z))) (output_ptrs0: (@list Z)) (tpl0: Z) (out: Z) (numbuf: Z) (n: Z) (sum: Z) (ch: Z) (numlen: Z) (outlen: Z) (k: Z) (t: Z) (i: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (cur0 <> 0)) (PreH4 : (out <> 0)) (PreH5 : (data0 <> 0)) (PreH6 : (numbuf <> 0)) (PreH7 : (tpl0 <> 0)) (PreH8 : (tpl0 = (LitMap (template_literal_113)))) (PreH9 : (n = 0)) (PreH10 : (sum = 0)) (PreH11 : (ch = 0)) (PreH12 : (numlen = 0)) (PreH13 : (outlen = 0)) (PreH14 : (k = 0)) (PreH15 : (t = 0)) (PreH16 : (0 <= i)) (PreH17 : (i < lst_size_pre)) (PreH18 : (rows_well_formed_113 rows lst_size_pre )) (PreH19 : (odd_count_state_113 rows i output_rows0 )) (PreH20 : ((Zlength (output_rows0)) = i)) (PreH21 : ((Zlength (output_ptrs0)) = i)) (PreH22 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH23 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  (store_string cur0 (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "data" ) )) # Ptr  |-> data0)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition odd_count_safety_wit_13 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (cur0: Z) (data0: Z) (output_rows0: (@list (@list Z))) (output_ptrs0: (@list Z)) (tpl0: Z) (out: Z) (numbuf: Z) (n: Z) (sum: Z) (ch: Z) (numlen: Z) (outlen: Z) (k: Z) (t: Z) (i: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (cur0 <> 0)) (PreH4 : (out <> 0)) (PreH5 : (data0 <> 0)) (PreH6 : (numbuf <> 0)) (PreH7 : (tpl0 <> 0)) (PreH8 : (tpl0 = (LitMap (template_literal_113)))) (PreH9 : (n = 0)) (PreH10 : (sum = 0)) (PreH11 : (ch = 0)) (PreH12 : (numlen = 0)) (PreH13 : (outlen = 0)) (PreH14 : (k = 0)) (PreH15 : (t = 0)) (PreH16 : (0 <= i)) (PreH17 : (i < lst_size_pre)) (PreH18 : (rows_well_formed_113 rows lst_size_pre )) (PreH19 : (odd_count_state_113 rows i output_rows0 )) (PreH20 : ((Zlength (output_rows0)) = i)) (PreH21 : ((Zlength (output_ptrs0)) = i)) (PreH22 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH23 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  ((( &( "j" ) )) # Int  |->_)
  **  (store_string cur0 (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "data" ) )) # Ptr  |-> data0)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "sum" ) )) # Int  |-> 0)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition odd_count_safety_wit_14 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs0: (@list Z)) (output_rows0: (@list (@list Z))) (t: Z) (k: Z) (outlen: Z) (numlen: Z) (ch: Z) (sum: Z) (n: Z) (j: Z) (i: Z) (numbuf: Z) (out: Z) (tpl0: Z) (data0: Z) (cur0: Z) (PreH1 : (j < n)) (PreH2 : (cur0 <> 0)) (PreH3 : (out <> 0)) (PreH4 : (data0 <> 0)) (PreH5 : (numbuf <> 0)) (PreH6 : (tpl0 <> 0)) (PreH7 : (tpl0 = (LitMap (template_literal_113)))) (PreH8 : (0 <= i)) (PreH9 : (i < lst_size_pre)) (PreH10 : (0 <= j)) (PreH11 : (j <= n)) (PreH12 : (sum <= j)) (PreH13 : (0 <= ch)) (PreH14 : (0 <= numlen)) (PreH15 : (0 <= outlen)) (PreH16 : (0 <= k)) (PreH17 : (0 <= t)) (PreH18 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH19 : (rows_well_formed_113 rows lst_size_pre )) (PreH20 : (odd_count_state_113 rows i output_rows0 )) (PreH21 : ((Zlength (output_rows0)) = i)) (PreH22 : ((Zlength (output_ptrs0)) = i)) (PreH23 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) ,
  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "data" ) )) # Ptr  |-> data0)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> (Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0))
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  (store_string cur0 (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
|--
  “ (48 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 48) ”
.

Definition odd_count_safety_wit_15 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs0: (@list Z)) (output_rows0: (@list (@list Z))) (t: Z) (k: Z) (outlen: Z) (numlen: Z) (ch: Z) (sum: Z) (n: Z) (j: Z) (i: Z) (numbuf: Z) (out: Z) (tpl0: Z) (data0: Z) (cur0: Z) (PreH1 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) >= 48)) (PreH2 : (j < n)) (PreH3 : (cur0 <> 0)) (PreH4 : (out <> 0)) (PreH5 : (data0 <> 0)) (PreH6 : (numbuf <> 0)) (PreH7 : (tpl0 <> 0)) (PreH8 : (tpl0 = (LitMap (template_literal_113)))) (PreH9 : (0 <= i)) (PreH10 : (i < lst_size_pre)) (PreH11 : (0 <= j)) (PreH12 : (j <= n)) (PreH13 : (sum <= j)) (PreH14 : (0 <= ch)) (PreH15 : (0 <= numlen)) (PreH16 : (0 <= outlen)) (PreH17 : (0 <= k)) (PreH18 : (0 <= t)) (PreH19 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH20 : (rows_well_formed_113 rows lst_size_pre )) (PreH21 : (odd_count_state_113 rows i output_rows0 )) (PreH22 : ((Zlength (output_rows0)) = i)) (PreH23 : ((Zlength (output_ptrs0)) = i)) (PreH24 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) ,
  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "data" ) )) # Ptr  |-> data0)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> (Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0))
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  (store_string cur0 (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
|--
  “ (57 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 57) ”
.

Definition odd_count_safety_wit_16 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs0: (@list Z)) (output_rows0: (@list (@list Z))) (t: Z) (k: Z) (outlen: Z) (numlen: Z) (ch: Z) (sum: Z) (n: Z) (j: Z) (i: Z) (numbuf: Z) (out: Z) (tpl0: Z) (data0: Z) (cur0: Z) (PreH1 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) <= 57)) (PreH2 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) >= 48)) (PreH3 : (j < n)) (PreH4 : (cur0 <> 0)) (PreH5 : (out <> 0)) (PreH6 : (data0 <> 0)) (PreH7 : (numbuf <> 0)) (PreH8 : (tpl0 <> 0)) (PreH9 : (tpl0 = (LitMap (template_literal_113)))) (PreH10 : (0 <= i)) (PreH11 : (i < lst_size_pre)) (PreH12 : (0 <= j)) (PreH13 : (j <= n)) (PreH14 : (sum <= j)) (PreH15 : (0 <= ch)) (PreH16 : (0 <= numlen)) (PreH17 : (0 <= outlen)) (PreH18 : (0 <= k)) (PreH19 : (0 <= t)) (PreH20 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH21 : (rows_well_formed_113 rows lst_size_pre )) (PreH22 : (odd_count_state_113 rows i output_rows0 )) (PreH23 : ((Zlength (output_rows0)) = i)) (PreH24 : ((Zlength (output_ptrs0)) = i)) (PreH25 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) ,
  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "data" ) )) # Ptr  |-> data0)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> (Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0))
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  (store_string cur0 (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
|--
  “ (((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) <> (INT_MIN)) \/ (2 <> (-1))) ” 
  &&  “ (2 <> 0) ”
.

Definition odd_count_safety_wit_17 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs0: (@list Z)) (output_rows0: (@list (@list Z))) (t: Z) (k: Z) (outlen: Z) (numlen: Z) (ch: Z) (sum: Z) (n: Z) (j: Z) (i: Z) (numbuf: Z) (out: Z) (tpl0: Z) (data0: Z) (cur0: Z) (PreH1 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) <= 57)) (PreH2 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) >= 48)) (PreH3 : (j < n)) (PreH4 : (cur0 <> 0)) (PreH5 : (out <> 0)) (PreH6 : (data0 <> 0)) (PreH7 : (numbuf <> 0)) (PreH8 : (tpl0 <> 0)) (PreH9 : (tpl0 = (LitMap (template_literal_113)))) (PreH10 : (0 <= i)) (PreH11 : (i < lst_size_pre)) (PreH12 : (0 <= j)) (PreH13 : (j <= n)) (PreH14 : (sum <= j)) (PreH15 : (0 <= ch)) (PreH16 : (0 <= numlen)) (PreH17 : (0 <= outlen)) (PreH18 : (0 <= k)) (PreH19 : (0 <= t)) (PreH20 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH21 : (rows_well_formed_113 rows lst_size_pre )) (PreH22 : (odd_count_state_113 rows i output_rows0 )) (PreH23 : ((Zlength (output_rows0)) = i)) (PreH24 : ((Zlength (output_ptrs0)) = i)) (PreH25 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) ,
  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "data" ) )) # Ptr  |-> data0)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> (Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0))
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  (store_string cur0 (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition odd_count_safety_wit_18 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs0: (@list Z)) (output_rows0: (@list (@list Z))) (t: Z) (k: Z) (outlen: Z) (numlen: Z) (ch: Z) (sum: Z) (n: Z) (j: Z) (i: Z) (numbuf: Z) (out: Z) (tpl0: Z) (data0: Z) (cur0: Z) (PreH1 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) <= 57)) (PreH2 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) >= 48)) (PreH3 : (j < n)) (PreH4 : (cur0 <> 0)) (PreH5 : (out <> 0)) (PreH6 : (data0 <> 0)) (PreH7 : (numbuf <> 0)) (PreH8 : (tpl0 <> 0)) (PreH9 : (tpl0 = (LitMap (template_literal_113)))) (PreH10 : (0 <= i)) (PreH11 : (i < lst_size_pre)) (PreH12 : (0 <= j)) (PreH13 : (j <= n)) (PreH14 : (sum <= j)) (PreH15 : (0 <= ch)) (PreH16 : (0 <= numlen)) (PreH17 : (0 <= outlen)) (PreH18 : (0 <= k)) (PreH19 : (0 <= t)) (PreH20 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH21 : (rows_well_formed_113 rows lst_size_pre )) (PreH22 : (odd_count_state_113 rows i output_rows0 )) (PreH23 : ((Zlength (output_rows0)) = i)) (PreH24 : ((Zlength (output_ptrs0)) = i)) (PreH25 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) ,
  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "data" ) )) # Ptr  |-> data0)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> (Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0))
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  (store_string cur0 (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition odd_count_safety_wit_19 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs0: (@list Z)) (output_rows0: (@list (@list Z))) (t: Z) (k: Z) (outlen: Z) (numlen: Z) (ch: Z) (sum: Z) (n: Z) (j: Z) (i: Z) (numbuf: Z) (out: Z) (tpl0: Z) (data0: Z) (cur0: Z) (PreH1 : (((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) % ( 2 ) ) = 1)) (PreH2 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) <= 57)) (PreH3 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) >= 48)) (PreH4 : (j < n)) (PreH5 : (cur0 <> 0)) (PreH6 : (out <> 0)) (PreH7 : (data0 <> 0)) (PreH8 : (numbuf <> 0)) (PreH9 : (tpl0 <> 0)) (PreH10 : (tpl0 = (LitMap (template_literal_113)))) (PreH11 : (0 <= i)) (PreH12 : (i < lst_size_pre)) (PreH13 : (0 <= j)) (PreH14 : (j <= n)) (PreH15 : (sum <= j)) (PreH16 : (0 <= ch)) (PreH17 : (0 <= numlen)) (PreH18 : (0 <= outlen)) (PreH19 : (0 <= k)) (PreH20 : (0 <= t)) (PreH21 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH22 : (rows_well_formed_113 rows lst_size_pre )) (PreH23 : (odd_count_state_113 rows i output_rows0 )) (PreH24 : ((Zlength (output_rows0)) = i)) (PreH25 : ((Zlength (output_ptrs0)) = i)) (PreH26 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) ,
  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "data" ) )) # Ptr  |-> data0)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> (Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0))
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  (store_string cur0 (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
|--
  “ ((sum + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (sum + 1 )) ”
.

Definition odd_count_safety_wit_20 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs0: (@list Z)) (output_rows0: (@list (@list Z))) (t: Z) (k: Z) (outlen: Z) (numlen: Z) (ch: Z) (sum: Z) (n: Z) (j: Z) (i: Z) (numbuf: Z) (out: Z) (tpl0: Z) (data0: Z) (cur0: Z) (PreH1 : (((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) % ( 2 ) ) = 1)) (PreH2 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) <= 57)) (PreH3 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) >= 48)) (PreH4 : (j < n)) (PreH5 : (cur0 <> 0)) (PreH6 : (out <> 0)) (PreH7 : (data0 <> 0)) (PreH8 : (numbuf <> 0)) (PreH9 : (tpl0 <> 0)) (PreH10 : (tpl0 = (LitMap (template_literal_113)))) (PreH11 : (0 <= i)) (PreH12 : (i < lst_size_pre)) (PreH13 : (0 <= j)) (PreH14 : (j <= n)) (PreH15 : (sum <= j)) (PreH16 : (0 <= ch)) (PreH17 : (0 <= numlen)) (PreH18 : (0 <= outlen)) (PreH19 : (0 <= k)) (PreH20 : (0 <= t)) (PreH21 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH22 : (rows_well_formed_113 rows lst_size_pre )) (PreH23 : (odd_count_state_113 rows i output_rows0 )) (PreH24 : ((Zlength (output_rows0)) = i)) (PreH25 : ((Zlength (output_ptrs0)) = i)) (PreH26 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) ,
  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "data" ) )) # Ptr  |-> data0)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> (Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0))
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  (store_string cur0 (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition odd_count_safety_wit_21 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs0: (@list Z)) (output_rows0: (@list (@list Z))) (t: Z) (k: Z) (outlen: Z) (numlen: Z) (ch: Z) (sum: Z) (n: Z) (j: Z) (i: Z) (numbuf: Z) (out: Z) (tpl0: Z) (data0: Z) (cur0: Z) (PreH1 : (((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) % ( 2 ) ) = 1)) (PreH2 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) <= 57)) (PreH3 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) >= 48)) (PreH4 : (j < n)) (PreH5 : (cur0 <> 0)) (PreH6 : (out <> 0)) (PreH7 : (data0 <> 0)) (PreH8 : (numbuf <> 0)) (PreH9 : (tpl0 <> 0)) (PreH10 : (tpl0 = (LitMap (template_literal_113)))) (PreH11 : (0 <= i)) (PreH12 : (i < lst_size_pre)) (PreH13 : (0 <= j)) (PreH14 : (j <= n)) (PreH15 : (sum <= j)) (PreH16 : (0 <= ch)) (PreH17 : (0 <= numlen)) (PreH18 : (0 <= outlen)) (PreH19 : (0 <= k)) (PreH20 : (0 <= t)) (PreH21 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH22 : (rows_well_formed_113 rows lst_size_pre )) (PreH23 : (odd_count_state_113 rows i output_rows0 )) (PreH24 : ((Zlength (output_rows0)) = i)) (PreH25 : ((Zlength (output_ptrs0)) = i)) (PreH26 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) ,
  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "data" ) )) # Ptr  |-> data0)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> (sum + 1 ))
  **  ((( &( "ch" ) )) # Int  |-> (Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0))
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  (store_string cur0 (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition odd_count_safety_wit_22 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs0: (@list Z)) (output_rows0: (@list (@list Z))) (t: Z) (k: Z) (outlen: Z) (numlen: Z) (ch: Z) (sum: Z) (n: Z) (j: Z) (i: Z) (numbuf: Z) (out: Z) (tpl0: Z) (data0: Z) (cur0: Z) (PreH1 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) > 57)) (PreH2 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) >= 48)) (PreH3 : (j < n)) (PreH4 : (cur0 <> 0)) (PreH5 : (out <> 0)) (PreH6 : (data0 <> 0)) (PreH7 : (numbuf <> 0)) (PreH8 : (tpl0 <> 0)) (PreH9 : (tpl0 = (LitMap (template_literal_113)))) (PreH10 : (0 <= i)) (PreH11 : (i < lst_size_pre)) (PreH12 : (0 <= j)) (PreH13 : (j <= n)) (PreH14 : (sum <= j)) (PreH15 : (0 <= ch)) (PreH16 : (0 <= numlen)) (PreH17 : (0 <= outlen)) (PreH18 : (0 <= k)) (PreH19 : (0 <= t)) (PreH20 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH21 : (rows_well_formed_113 rows lst_size_pre )) (PreH22 : (odd_count_state_113 rows i output_rows0 )) (PreH23 : ((Zlength (output_rows0)) = i)) (PreH24 : ((Zlength (output_ptrs0)) = i)) (PreH25 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) ,
  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "data" ) )) # Ptr  |-> data0)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> (Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0))
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  (store_string cur0 (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition odd_count_safety_wit_23 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs0: (@list Z)) (output_rows0: (@list (@list Z))) (t: Z) (k: Z) (outlen: Z) (numlen: Z) (ch: Z) (sum: Z) (n: Z) (j: Z) (i: Z) (numbuf: Z) (out: Z) (tpl0: Z) (data0: Z) (cur0: Z) (PreH1 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) < 48)) (PreH2 : (j < n)) (PreH3 : (cur0 <> 0)) (PreH4 : (out <> 0)) (PreH5 : (data0 <> 0)) (PreH6 : (numbuf <> 0)) (PreH7 : (tpl0 <> 0)) (PreH8 : (tpl0 = (LitMap (template_literal_113)))) (PreH9 : (0 <= i)) (PreH10 : (i < lst_size_pre)) (PreH11 : (0 <= j)) (PreH12 : (j <= n)) (PreH13 : (sum <= j)) (PreH14 : (0 <= ch)) (PreH15 : (0 <= numlen)) (PreH16 : (0 <= outlen)) (PreH17 : (0 <= k)) (PreH18 : (0 <= t)) (PreH19 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH20 : (rows_well_formed_113 rows lst_size_pre )) (PreH21 : (odd_count_state_113 rows i output_rows0 )) (PreH22 : ((Zlength (output_rows0)) = i)) (PreH23 : ((Zlength (output_ptrs0)) = i)) (PreH24 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) ,
  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "data" ) )) # Ptr  |-> data0)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> (Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0))
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  (store_string cur0 (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition odd_count_safety_wit_24 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs0: (@list Z)) (output_rows0: (@list (@list Z))) (t: Z) (k: Z) (outlen: Z) (numlen: Z) (ch: Z) (sum: Z) (n: Z) (j: Z) (i: Z) (numbuf: Z) (out: Z) (tpl0: Z) (data0: Z) (cur0: Z) (PreH1 : (((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) % ( 2 ) ) <> 1)) (PreH2 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) <= 57)) (PreH3 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) >= 48)) (PreH4 : (j < n)) (PreH5 : (cur0 <> 0)) (PreH6 : (out <> 0)) (PreH7 : (data0 <> 0)) (PreH8 : (numbuf <> 0)) (PreH9 : (tpl0 <> 0)) (PreH10 : (tpl0 = (LitMap (template_literal_113)))) (PreH11 : (0 <= i)) (PreH12 : (i < lst_size_pre)) (PreH13 : (0 <= j)) (PreH14 : (j <= n)) (PreH15 : (sum <= j)) (PreH16 : (0 <= ch)) (PreH17 : (0 <= numlen)) (PreH18 : (0 <= outlen)) (PreH19 : (0 <= k)) (PreH20 : (0 <= t)) (PreH21 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH22 : (rows_well_formed_113 rows lst_size_pre )) (PreH23 : (odd_count_state_113 rows i output_rows0 )) (PreH24 : ((Zlength (output_rows0)) = i)) (PreH25 : ((Zlength (output_ptrs0)) = i)) (PreH26 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) ,
  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "data" ) )) # Ptr  |-> data0)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> (Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0))
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  (store_string cur0 (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition odd_count_safety_wit_25 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (cur0: Z) (data0: Z) (output_rows0: (@list (@list Z))) (output_ptrs0: (@list Z)) (tpl0: Z) (digits0: (@list Z)) (out: Z) (numbuf: Z) (i: Z) (ch: Z) (numlen: Z) (outlen: Z) (k: Z) (t: Z) (n: Z) (sum: Z) (PreH1 : (cur0 <> 0)) (PreH2 : (out <> 0)) (PreH3 : (data0 <> 0)) (PreH4 : (numbuf <> 0)) (PreH5 : (tpl0 <> 0)) (PreH6 : (tpl0 = (LitMap (template_literal_113)))) (PreH7 : (0 <= i)) (PreH8 : (i < lst_size_pre)) (PreH9 : (0 <= ch)) (PreH10 : (0 <= numlen)) (PreH11 : (0 <= outlen)) (PreH12 : (0 <= k)) (PreH13 : (0 <= t)) (PreH14 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH15 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH16 : (digits0 = (decimal_digits_113 (sum)))) (PreH17 : (numlen = (Zlength (digits0)))) (PreH18 : (((Zlength ((decimal_digits_113 (sum)))) + 1 ) < 32)) (PreH19 : (rows_well_formed_113 rows lst_size_pre )) (PreH20 : (odd_count_state_113 rows i output_rows0 )) (PreH21 : ((Zlength (output_rows0)) = i)) (PreH22 : ((Zlength (output_ptrs0)) = i)) ,
  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "data" ) )) # Ptr  |-> data0)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  (store_string cur0 (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.full numbuf numlen digits0 )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (GlobalStrings LitMap )
|--
  “ ((56 + (4 * (numlen - 1 ) ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (56 + (4 * (numlen - 1 ) ) )) ”
.

Definition odd_count_safety_wit_26 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (cur0: Z) (data0: Z) (output_rows0: (@list (@list Z))) (output_ptrs0: (@list Z)) (tpl0: Z) (digits0: (@list Z)) (out: Z) (numbuf: Z) (i: Z) (ch: Z) (numlen: Z) (outlen: Z) (k: Z) (t: Z) (n: Z) (sum: Z) (PreH1 : (cur0 <> 0)) (PreH2 : (out <> 0)) (PreH3 : (data0 <> 0)) (PreH4 : (numbuf <> 0)) (PreH5 : (tpl0 <> 0)) (PreH6 : (tpl0 = (LitMap (template_literal_113)))) (PreH7 : (0 <= i)) (PreH8 : (i < lst_size_pre)) (PreH9 : (0 <= ch)) (PreH10 : (0 <= numlen)) (PreH11 : (0 <= outlen)) (PreH12 : (0 <= k)) (PreH13 : (0 <= t)) (PreH14 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH15 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH16 : (digits0 = (decimal_digits_113 (sum)))) (PreH17 : (numlen = (Zlength (digits0)))) (PreH18 : (((Zlength ((decimal_digits_113 (sum)))) + 1 ) < 32)) (PreH19 : (rows_well_formed_113 rows lst_size_pre )) (PreH20 : (odd_count_state_113 rows i output_rows0 )) (PreH21 : ((Zlength (output_rows0)) = i)) (PreH22 : ((Zlength (output_ptrs0)) = i)) ,
  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "data" ) )) # Ptr  |-> data0)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  (store_string cur0 (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.full numbuf numlen digits0 )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (GlobalStrings LitMap )
|--
  “ ((4 * (numlen - 1 ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (4 * (numlen - 1 ) )) ”
.

Definition odd_count_safety_wit_27 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (cur0: Z) (data0: Z) (output_rows0: (@list (@list Z))) (output_ptrs0: (@list Z)) (tpl0: Z) (digits0: (@list Z)) (out: Z) (numbuf: Z) (i: Z) (ch: Z) (numlen: Z) (outlen: Z) (k: Z) (t: Z) (n: Z) (sum: Z) (PreH1 : (cur0 <> 0)) (PreH2 : (out <> 0)) (PreH3 : (data0 <> 0)) (PreH4 : (numbuf <> 0)) (PreH5 : (tpl0 <> 0)) (PreH6 : (tpl0 = (LitMap (template_literal_113)))) (PreH7 : (0 <= i)) (PreH8 : (i < lst_size_pre)) (PreH9 : (0 <= ch)) (PreH10 : (0 <= numlen)) (PreH11 : (0 <= outlen)) (PreH12 : (0 <= k)) (PreH13 : (0 <= t)) (PreH14 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH15 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH16 : (digits0 = (decimal_digits_113 (sum)))) (PreH17 : (numlen = (Zlength (digits0)))) (PreH18 : (((Zlength ((decimal_digits_113 (sum)))) + 1 ) < 32)) (PreH19 : (rows_well_formed_113 rows lst_size_pre )) (PreH20 : (odd_count_state_113 rows i output_rows0 )) (PreH21 : ((Zlength (output_rows0)) = i)) (PreH22 : ((Zlength (output_ptrs0)) = i)) ,
  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "data" ) )) # Ptr  |-> data0)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  (store_string cur0 (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.full numbuf numlen digits0 )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (GlobalStrings LitMap )
|--
  “ ((numlen - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (numlen - 1 )) ”
.

Definition odd_count_safety_wit_28 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (cur0: Z) (data0: Z) (output_rows0: (@list (@list Z))) (output_ptrs0: (@list Z)) (tpl0: Z) (digits0: (@list Z)) (out: Z) (numbuf: Z) (i: Z) (ch: Z) (numlen: Z) (outlen: Z) (k: Z) (t: Z) (n: Z) (sum: Z) (PreH1 : (cur0 <> 0)) (PreH2 : (out <> 0)) (PreH3 : (data0 <> 0)) (PreH4 : (numbuf <> 0)) (PreH5 : (tpl0 <> 0)) (PreH6 : (tpl0 = (LitMap (template_literal_113)))) (PreH7 : (0 <= i)) (PreH8 : (i < lst_size_pre)) (PreH9 : (0 <= ch)) (PreH10 : (0 <= numlen)) (PreH11 : (0 <= outlen)) (PreH12 : (0 <= k)) (PreH13 : (0 <= t)) (PreH14 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH15 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH16 : (digits0 = (decimal_digits_113 (sum)))) (PreH17 : (numlen = (Zlength (digits0)))) (PreH18 : (((Zlength ((decimal_digits_113 (sum)))) + 1 ) < 32)) (PreH19 : (rows_well_formed_113 rows lst_size_pre )) (PreH20 : (odd_count_state_113 rows i output_rows0 )) (PreH21 : ((Zlength (output_rows0)) = i)) (PreH22 : ((Zlength (output_ptrs0)) = i)) ,
  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "data" ) )) # Ptr  |-> data0)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  (store_string cur0 (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.full numbuf numlen digits0 )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (GlobalStrings LitMap )
|--
  “ (56 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 56) ”
.

Definition odd_count_safety_wit_29 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (cur0: Z) (data0: Z) (output_rows0: (@list (@list Z))) (output_ptrs0: (@list Z)) (tpl0: Z) (digits0: (@list Z)) (out: Z) (numbuf: Z) (i: Z) (ch: Z) (numlen: Z) (outlen: Z) (k: Z) (t: Z) (n: Z) (sum: Z) (PreH1 : (cur0 <> 0)) (PreH2 : (out <> 0)) (PreH3 : (data0 <> 0)) (PreH4 : (numbuf <> 0)) (PreH5 : (tpl0 <> 0)) (PreH6 : (tpl0 = (LitMap (template_literal_113)))) (PreH7 : (0 <= i)) (PreH8 : (i < lst_size_pre)) (PreH9 : (0 <= ch)) (PreH10 : (0 <= numlen)) (PreH11 : (0 <= outlen)) (PreH12 : (0 <= k)) (PreH13 : (0 <= t)) (PreH14 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH15 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH16 : (digits0 = (decimal_digits_113 (sum)))) (PreH17 : (numlen = (Zlength (digits0)))) (PreH18 : (((Zlength ((decimal_digits_113 (sum)))) + 1 ) < 32)) (PreH19 : (rows_well_formed_113 rows lst_size_pre )) (PreH20 : (odd_count_state_113 rows i output_rows0 )) (PreH21 : ((Zlength (output_rows0)) = i)) (PreH22 : ((Zlength (output_ptrs0)) = i)) ,
  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "data" ) )) # Ptr  |-> data0)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  (store_string cur0 (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.full numbuf numlen digits0 )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (GlobalStrings LitMap )
|--
  “ (4 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 4) ”
.

Definition odd_count_safety_wit_30 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (cur0: Z) (data0: Z) (output_rows0: (@list (@list Z))) (output_ptrs0: (@list Z)) (tpl0: Z) (digits0: (@list Z)) (out: Z) (numbuf: Z) (i: Z) (ch: Z) (numlen: Z) (outlen: Z) (k: Z) (t: Z) (n: Z) (sum: Z) (PreH1 : (cur0 <> 0)) (PreH2 : (out <> 0)) (PreH3 : (data0 <> 0)) (PreH4 : (numbuf <> 0)) (PreH5 : (tpl0 <> 0)) (PreH6 : (tpl0 = (LitMap (template_literal_113)))) (PreH7 : (0 <= i)) (PreH8 : (i < lst_size_pre)) (PreH9 : (0 <= ch)) (PreH10 : (0 <= numlen)) (PreH11 : (0 <= outlen)) (PreH12 : (0 <= k)) (PreH13 : (0 <= t)) (PreH14 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH15 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH16 : (digits0 = (decimal_digits_113 (sum)))) (PreH17 : (numlen = (Zlength (digits0)))) (PreH18 : (((Zlength ((decimal_digits_113 (sum)))) + 1 ) < 32)) (PreH19 : (rows_well_formed_113 rows lst_size_pre )) (PreH20 : (odd_count_state_113 rows i output_rows0 )) (PreH21 : ((Zlength (output_rows0)) = i)) (PreH22 : ((Zlength (output_ptrs0)) = i)) ,
  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "data" ) )) # Ptr  |-> data0)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  (store_string cur0 (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.full numbuf numlen digits0 )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (GlobalStrings LitMap )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition odd_count_safety_wit_31 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (cur0: Z) (data0: Z) (output_rows0: (@list (@list Z))) (output_ptrs0: (@list Z)) (tpl0: Z) (digits0: (@list Z)) (out: Z) (numbuf: Z) (i: Z) (ch: Z) (numlen: Z) (outlen: Z) (k: Z) (t: Z) (n: Z) (sum: Z) (PreH1 : (cur0 <> 0)) (PreH2 : (out <> 0)) (PreH3 : (data0 <> 0)) (PreH4 : (numbuf <> 0)) (PreH5 : (tpl0 <> 0)) (PreH6 : (tpl0 = (LitMap (template_literal_113)))) (PreH7 : (0 <= i)) (PreH8 : (i < lst_size_pre)) (PreH9 : (0 <= ch)) (PreH10 : (0 <= numlen)) (PreH11 : (0 <= outlen)) (PreH12 : (0 <= k)) (PreH13 : (0 <= t)) (PreH14 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH15 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH16 : (digits0 = (decimal_digits_113 (sum)))) (PreH17 : (numlen = (Zlength (digits0)))) (PreH18 : (((Zlength ((decimal_digits_113 (sum)))) + 1 ) < 32)) (PreH19 : (rows_well_formed_113 rows lst_size_pre )) (PreH20 : (odd_count_state_113 rows i output_rows0 )) (PreH21 : ((Zlength (output_rows0)) = i)) (PreH22 : ((Zlength (output_ptrs0)) = i)) ,
  ((( &( "row_out" ) )) # Ptr  |->_)
  **  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "data" ) )) # Ptr  |-> data0)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> (56 + (4 * (numlen - 1 ) ) ))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  (store_string cur0 (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.full numbuf numlen digits0 )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (GlobalStrings LitMap )
|--
  “ (((56 + (4 * (numlen - 1 ) ) ) + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((56 + (4 * (numlen - 1 ) ) ) + 1 )) ”
.

Definition odd_count_safety_wit_32 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (cur0: Z) (data0: Z) (output_rows0: (@list (@list Z))) (output_ptrs0: (@list Z)) (tpl0: Z) (digits0: (@list Z)) (out: Z) (numbuf: Z) (i: Z) (ch: Z) (numlen: Z) (outlen: Z) (k: Z) (t: Z) (n: Z) (sum: Z) (PreH1 : (cur0 <> 0)) (PreH2 : (out <> 0)) (PreH3 : (data0 <> 0)) (PreH4 : (numbuf <> 0)) (PreH5 : (tpl0 <> 0)) (PreH6 : (tpl0 = (LitMap (template_literal_113)))) (PreH7 : (0 <= i)) (PreH8 : (i < lst_size_pre)) (PreH9 : (0 <= ch)) (PreH10 : (0 <= numlen)) (PreH11 : (0 <= outlen)) (PreH12 : (0 <= k)) (PreH13 : (0 <= t)) (PreH14 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH15 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH16 : (digits0 = (decimal_digits_113 (sum)))) (PreH17 : (numlen = (Zlength (digits0)))) (PreH18 : (((Zlength ((decimal_digits_113 (sum)))) + 1 ) < 32)) (PreH19 : (rows_well_formed_113 rows lst_size_pre )) (PreH20 : (odd_count_state_113 rows i output_rows0 )) (PreH21 : ((Zlength (output_rows0)) = i)) (PreH22 : ((Zlength (output_ptrs0)) = i)) ,
  ((( &( "row_out" ) )) # Ptr  |->_)
  **  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "data" ) )) # Ptr  |-> data0)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> (56 + (4 * (numlen - 1 ) ) ))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  (store_string cur0 (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.full numbuf numlen digits0 )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (GlobalStrings LitMap )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition odd_count_safety_wit_33 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (cur0: Z) (data0: Z) (output_rows0: (@list (@list Z))) (output_ptrs0: (@list Z)) (tpl0: Z) (digits0: (@list Z)) (out: Z) (numbuf: Z) (i: Z) (ch: Z) (numlen: Z) (outlen: Z) (k: Z) (t: Z) (n: Z) (sum: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (0 <= 1)) (PreH4 : (cur0 <> 0)) (PreH5 : (out <> 0)) (PreH6 : (data0 <> 0)) (PreH7 : (numbuf <> 0)) (PreH8 : (tpl0 <> 0)) (PreH9 : (tpl0 = (LitMap (template_literal_113)))) (PreH10 : (0 <= i)) (PreH11 : (i < lst_size_pre)) (PreH12 : (0 <= ch)) (PreH13 : (0 <= numlen)) (PreH14 : (0 <= outlen)) (PreH15 : (0 <= k)) (PreH16 : (0 <= t)) (PreH17 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH18 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH19 : (digits0 = (decimal_digits_113 (sum)))) (PreH20 : (numlen = (Zlength (digits0)))) (PreH21 : (((Zlength ((decimal_digits_113 (sum)))) + 1 ) < 32)) (PreH22 : (rows_well_formed_113 rows lst_size_pre )) (PreH23 : (odd_count_state_113 rows i output_rows0 )) (PreH24 : ((Zlength (output_rows0)) = i)) (PreH25 : ((Zlength (output_ptrs0)) = i)) ,
  (CharArray.undef_full retval ((56 + (4 * (numlen - 1 ) ) ) + 1 ) )
  **  (CharArray.full cur0 ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "row_out" ) )) # Ptr  |-> retval)
  **  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "data" ) )) # Ptr  |-> data0)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> (56 + (4 * (numlen - 1 ) ) ))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.full numbuf numlen digits0 )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (GlobalStrings LitMap )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition odd_count_safety_wit_34 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (cur0: Z) (data0: Z) (output_rows0: (@list (@list Z))) (output_ptrs0: (@list Z)) (tpl0: Z) (digits0: (@list Z)) (out: Z) (numbuf: Z) (i: Z) (ch: Z) (numlen: Z) (outlen: Z) (k: Z) (t: Z) (n: Z) (sum: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (0 <= 1)) (PreH4 : (cur0 <> 0)) (PreH5 : (out <> 0)) (PreH6 : (data0 <> 0)) (PreH7 : (numbuf <> 0)) (PreH8 : (tpl0 <> 0)) (PreH9 : (tpl0 = (LitMap (template_literal_113)))) (PreH10 : (0 <= i)) (PreH11 : (i < lst_size_pre)) (PreH12 : (0 <= ch)) (PreH13 : (0 <= numlen)) (PreH14 : (0 <= outlen)) (PreH15 : (0 <= k)) (PreH16 : (0 <= t)) (PreH17 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH18 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH19 : (digits0 = (decimal_digits_113 (sum)))) (PreH20 : (numlen = (Zlength (digits0)))) (PreH21 : (((Zlength ((decimal_digits_113 (sum)))) + 1 ) < 32)) (PreH22 : (rows_well_formed_113 rows lst_size_pre )) (PreH23 : (odd_count_state_113 rows i output_rows0 )) (PreH24 : ((Zlength (output_rows0)) = i)) (PreH25 : ((Zlength (output_ptrs0)) = i)) ,
  (CharArray.undef_full retval ((56 + (4 * (numlen - 1 ) ) ) + 1 ) )
  **  (CharArray.full cur0 ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "row_out" ) )) # Ptr  |-> retval)
  **  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "data" ) )) # Ptr  |-> data0)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> (56 + (4 * (numlen - 1 ) ) ))
  **  ((( &( "k" ) )) # Int  |-> 0)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.full numbuf numlen digits0 )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (GlobalStrings LitMap )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition odd_count_safety_wit_35 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs0: (@list Z)) (output_rows0: (@list (@list Z))) (out_l0: (@list Z)) (k: Z) (t: Z) (outlen: Z) (digits0: (@list Z)) (sum: Z) (n: Z) (numlen: Z) (ch: Z) (i: Z) (row_out: Z) (numbuf: Z) (out: Z) (tpl0: Z) (data0: Z) (cur0: Z) (PreH1 : (cur0 <> 0)) (PreH2 : (out <> 0)) (PreH3 : (data0 <> 0)) (PreH4 : (numbuf <> 0)) (PreH5 : (row_out <> 0)) (PreH6 : (tpl0 <> 0)) (PreH7 : (tpl0 = (LitMap (template_literal_113)))) (PreH8 : (0 <= i)) (PreH9 : (i < lst_size_pre)) (PreH10 : (0 <= ch)) (PreH11 : (0 <= numlen)) (PreH12 : (1 <= numlen)) (PreH13 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH14 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH15 : (digits0 = (decimal_digits_113 (sum)))) (PreH16 : (numlen = (Zlength (digits0)))) (PreH17 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH18 : ((Zlength ((replace_i_payload_113 (template_payload_113) (digits0)))) = outlen)) (PreH19 : (0 <= t)) (PreH20 : (t <= template_len_113)) (PreH21 : (0 <= k)) (PreH22 : ((k + numlen ) <= (outlen + 1 ))) (PreH23 : ((outlen + 1 ) < INT_MAX)) (PreH24 : (template_fill_state_113 t digits0 k out_l0 )) (PreH25 : (rows_well_formed_113 rows lst_size_pre )) (PreH26 : (odd_count_state_113 rows i output_rows0 )) (PreH27 : ((Zlength (output_rows0)) = i)) (PreH28 : ((Zlength (output_ptrs0)) = i)) ,
  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "data" ) )) # Ptr  |-> data0)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  (store_string cur0 (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.full numbuf numlen digits0 )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full row_out k out_l0 )
  **  (CharArray.undef_seg row_out k (outlen + 1 ) )
  **  (store_stringLit tpl0 template_literal_113 )
  **  (GlobalStrings LitMap )
|--
  “ (56 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 56) ”
.

Definition odd_count_safety_wit_36 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs0: (@list Z)) (output_rows0: (@list (@list Z))) (out_l0: (@list Z)) (k: Z) (t: Z) (outlen: Z) (digits0: (@list Z)) (sum: Z) (n: Z) (numlen: Z) (ch: Z) (i: Z) (row_out: Z) (numbuf: Z) (out: Z) (tpl0: Z) (data0: Z) (cur0: Z) (PreH1 : (t < 56)) (PreH2 : (cur0 <> 0)) (PreH3 : (out <> 0)) (PreH4 : (data0 <> 0)) (PreH5 : (numbuf <> 0)) (PreH6 : (row_out <> 0)) (PreH7 : (tpl0 <> 0)) (PreH8 : (tpl0 = (LitMap (template_literal_113)))) (PreH9 : (0 <= i)) (PreH10 : (i < lst_size_pre)) (PreH11 : (0 <= ch)) (PreH12 : (0 <= numlen)) (PreH13 : (1 <= numlen)) (PreH14 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH15 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH16 : (digits0 = (decimal_digits_113 (sum)))) (PreH17 : (numlen = (Zlength (digits0)))) (PreH18 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH19 : ((Zlength ((replace_i_payload_113 (template_payload_113) (digits0)))) = outlen)) (PreH20 : (0 <= t)) (PreH21 : (t <= template_len_113)) (PreH22 : (0 <= k)) (PreH23 : ((k + numlen ) <= (outlen + 1 ))) (PreH24 : ((outlen + 1 ) < INT_MAX)) (PreH25 : (template_fill_state_113 t digits0 k out_l0 )) (PreH26 : (rows_well_formed_113 rows lst_size_pre )) (PreH27 : (odd_count_state_113 rows i output_rows0 )) (PreH28 : ((Zlength (output_rows0)) = i)) (PreH29 : ((Zlength (output_ptrs0)) = i)) ,
  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "data" ) )) # Ptr  |-> data0)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ch" ) )) # Int  |-> (Znth t (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0))
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  (store_string cur0 (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.full numbuf numlen digits0 )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full row_out k out_l0 )
  **  (CharArray.undef_seg row_out k (outlen + 1 ) )
  **  (store_stringLit tpl0 template_literal_113 )
  **  (GlobalStrings LitMap )
|--
  “ (105 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 105) ”
.

Definition odd_count_safety_wit_37 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (cur0: Z) (data0: Z) (output_rows0: (@list (@list Z))) (output_ptrs0: (@list Z)) (digits0: (@list Z)) (out_l0: (@list Z)) (tpl0: Z) (out: Z) (numbuf: Z) (row_out: Z) (i: Z) (ch: Z) (t: Z) (n: Z) (sum: Z) (numlen: Z) (outlen: Z) (k: Z) (retval: Z) (PreH1 : (retval = (row_out + (k * sizeof(CHAR) ) ))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (0 <= k)) (PreH4 : (0 <= 1)) (PreH5 : (cur0 <> 0)) (PreH6 : (out <> 0)) (PreH7 : (data0 <> 0)) (PreH8 : (numbuf <> 0)) (PreH9 : (row_out <> 0)) (PreH10 : (tpl0 <> 0)) (PreH11 : (tpl0 = (LitMap (template_literal_113)))) (PreH12 : (0 <= i)) (PreH13 : (i < lst_size_pre)) (PreH14 : (0 <= ch)) (PreH15 : (ch = 105)) (PreH16 : (0 <= t)) (PreH17 : (t < template_len_113)) (PreH18 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH19 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH20 : (digits0 = (decimal_digits_113 (sum)))) (PreH21 : (numlen = (Zlength (digits0)))) (PreH22 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH23 : ((Zlength ((replace_i_payload_113 (template_payload_113) (digits0)))) = outlen)) (PreH24 : ((k + numlen ) <= (outlen + 1 ))) (PreH25 : (0 <= numlen)) (PreH26 : (numlen < INT_MAX)) (PreH27 : (all_ascii digits0 )) (PreH28 : (template_fill_state_113 t digits0 k out_l0 )) (PreH29 : (rows_well_formed_113 rows lst_size_pre )) (PreH30 : (odd_count_state_113 rows i output_rows0 )) (PreH31 : ((Zlength (output_rows0)) = i)) (PreH32 : ((Zlength (output_ptrs0)) = i)) ,
  (CharArray.full (row_out + (k * sizeof(CHAR) ) ) numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
  **  (CharArray.full cur0 ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "data" ) )) # Ptr  |-> data0)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full row_out k out_l0 )
  **  (CharArray.undef_seg row_out (k + numlen ) (outlen + 1 ) )
  **  (store_stringLit tpl0 template_literal_113 )
|--
  “ ((k + numlen ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + numlen )) ”
) \/
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (cur0: Z) (data0: Z) (output_rows0: (@list (@list Z))) (output_ptrs0: (@list Z)) (digits0: (@list Z)) (out_l0: (@list Z)) (tpl0: Z) (out: Z) (numbuf: Z) (row_out: Z) (i: Z) (ch: Z) (t: Z) (n: Z) (sum: Z) (numlen: Z) (outlen: Z) (k: Z) (retval: Z) (PreH1 : (retval = (row_out + (k * sizeof(CHAR) ) ))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (0 <= k)) (PreH4 : (0 <= 1)) (PreH5 : (cur0 <> 0)) (PreH6 : (out <> 0)) (PreH7 : (data0 <> 0)) (PreH8 : (numbuf <> 0)) (PreH9 : (row_out <> 0)) (PreH10 : (tpl0 <> 0)) (PreH11 : (tpl0 = (LitMap (template_literal_113)))) (PreH12 : (0 <= i)) (PreH13 : (i < lst_size_pre)) (PreH14 : (0 <= ch)) (PreH15 : (ch = 105)) (PreH16 : (0 <= t)) (PreH17 : (t < template_len_113)) (PreH18 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH19 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH20 : (digits0 = (decimal_digits_113 (sum)))) (PreH21 : (numlen = (Zlength (digits0)))) (PreH22 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH23 : ((Zlength ((replace_i_payload_113 (template_payload_113) (digits0)))) = outlen)) (PreH24 : ((k + numlen ) <= (outlen + 1 ))) (PreH25 : (0 <= numlen)) (PreH26 : (numlen < INT_MAX)) (PreH27 : (all_ascii digits0 )) (PreH28 : (template_fill_state_113 t digits0 k out_l0 )) (PreH29 : (rows_well_formed_113 rows lst_size_pre )) (PreH30 : (odd_count_state_113 rows i output_rows0 )) (PreH31 : ((Zlength (output_rows0)) = i)) (PreH32 : ((Zlength (output_ptrs0)) = i)) ,
  (CharArray.full (row_out + (k * sizeof(CHAR) ) ) numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
  **  (CharArray.full cur0 ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "data" ) )) # Ptr  |-> data0)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full row_out k out_l0 )
  **  (CharArray.undef_seg row_out (k + numlen ) (outlen + 1 ) )
  **  (store_stringLit tpl0 template_literal_113 )
|--
  “ ((k + numlen ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + numlen )) ”
).

Definition odd_count_safety_wit_37_split_goal_1 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (cur0: Z) (data0: Z) (output_rows0: (@list (@list Z))) (output_ptrs0: (@list Z)) (digits0: (@list Z)) (out_l0: (@list Z)) (tpl0: Z) (out: Z) (numbuf: Z) (row_out: Z) (i: Z) (ch: Z) (t: Z) (n: Z) (sum: Z) (numlen: Z) (outlen: Z) (k: Z) (retval: Z) (PreH1 : (retval = (row_out + (k * sizeof(CHAR) ) ))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (0 <= k)) (PreH4 : (0 <= 1)) (PreH5 : (cur0 <> 0)) (PreH6 : (out <> 0)) (PreH7 : (data0 <> 0)) (PreH8 : (numbuf <> 0)) (PreH9 : (row_out <> 0)) (PreH10 : (tpl0 <> 0)) (PreH11 : (tpl0 = (LitMap (template_literal_113)))) (PreH12 : (0 <= i)) (PreH13 : (i < lst_size_pre)) (PreH14 : (0 <= ch)) (PreH15 : (ch = 105)) (PreH16 : (0 <= t)) (PreH17 : (t < template_len_113)) (PreH18 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH19 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH20 : (digits0 = (decimal_digits_113 (sum)))) (PreH21 : (numlen = (Zlength (digits0)))) (PreH22 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH23 : ((Zlength ((replace_i_payload_113 (template_payload_113) (digits0)))) = outlen)) (PreH24 : ((k + numlen ) <= (outlen + 1 ))) (PreH25 : (0 <= numlen)) (PreH26 : (numlen < INT_MAX)) (PreH27 : (all_ascii digits0 )) (PreH28 : (template_fill_state_113 t digits0 k out_l0 )) (PreH29 : (rows_well_formed_113 rows lst_size_pre )) (PreH30 : (odd_count_state_113 rows i output_rows0 )) (PreH31 : ((Zlength (output_rows0)) = i)) (PreH32 : ((Zlength (output_ptrs0)) = i)) ,
  (CharArray.full (row_out + (k * sizeof(CHAR) ) ) numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
  **  (CharArray.full cur0 ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "data" ) )) # Ptr  |-> data0)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full row_out k out_l0 )
  **  (CharArray.undef_seg row_out (k + numlen ) (outlen + 1 ) )
  **  (store_stringLit tpl0 template_literal_113 )
|--
  “ ((k + numlen ) <= INT_MAX) ”
.

Definition odd_count_safety_wit_37_split_goal_2 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (cur0: Z) (data0: Z) (output_rows0: (@list (@list Z))) (output_ptrs0: (@list Z)) (digits0: (@list Z)) (out_l0: (@list Z)) (tpl0: Z) (out: Z) (numbuf: Z) (row_out: Z) (i: Z) (ch: Z) (t: Z) (n: Z) (sum: Z) (numlen: Z) (outlen: Z) (k: Z) (retval: Z) (PreH1 : (retval = (row_out + (k * sizeof(CHAR) ) ))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (0 <= k)) (PreH4 : (0 <= 1)) (PreH5 : (cur0 <> 0)) (PreH6 : (out <> 0)) (PreH7 : (data0 <> 0)) (PreH8 : (numbuf <> 0)) (PreH9 : (row_out <> 0)) (PreH10 : (tpl0 <> 0)) (PreH11 : (tpl0 = (LitMap (template_literal_113)))) (PreH12 : (0 <= i)) (PreH13 : (i < lst_size_pre)) (PreH14 : (0 <= ch)) (PreH15 : (ch = 105)) (PreH16 : (0 <= t)) (PreH17 : (t < template_len_113)) (PreH18 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH19 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH20 : (digits0 = (decimal_digits_113 (sum)))) (PreH21 : (numlen = (Zlength (digits0)))) (PreH22 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH23 : ((Zlength ((replace_i_payload_113 (template_payload_113) (digits0)))) = outlen)) (PreH24 : ((k + numlen ) <= (outlen + 1 ))) (PreH25 : (0 <= numlen)) (PreH26 : (numlen < INT_MAX)) (PreH27 : (all_ascii digits0 )) (PreH28 : (template_fill_state_113 t digits0 k out_l0 )) (PreH29 : (rows_well_formed_113 rows lst_size_pre )) (PreH30 : (odd_count_state_113 rows i output_rows0 )) (PreH31 : ((Zlength (output_rows0)) = i)) (PreH32 : ((Zlength (output_ptrs0)) = i)) ,
  (CharArray.full (row_out + (k * sizeof(CHAR) ) ) numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
  **  (CharArray.full cur0 ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "data" ) )) # Ptr  |-> data0)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full row_out k out_l0 )
  **  (CharArray.undef_seg row_out (k + numlen ) (outlen + 1 ) )
  **  (store_stringLit tpl0 template_literal_113 )
|--
  “ ((INT_MIN) <= (k + numlen )) ”
.

Definition odd_count_safety_wit_38 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (cur0: Z) (data0: Z) (output_rows0: (@list (@list Z))) (output_ptrs0: (@list Z)) (digits0: (@list Z)) (out_l0: (@list Z)) (tpl0: Z) (out: Z) (numbuf: Z) (row_out: Z) (i: Z) (ch: Z) (t: Z) (n: Z) (sum: Z) (numlen: Z) (outlen: Z) (k: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH2 : (0 <= k)) (PreH3 : (0 <= 1)) (PreH4 : (0 <= numlen)) (PreH5 : (cur0 <> 0)) (PreH6 : (out <> 0)) (PreH7 : (data0 <> 0)) (PreH8 : (numbuf <> 0)) (PreH9 : (row_out <> 0)) (PreH10 : (tpl0 <> 0)) (PreH11 : (tpl0 = (LitMap (template_literal_113)))) (PreH12 : (0 <= i)) (PreH13 : (i < lst_size_pre)) (PreH14 : (0 <= ch)) (PreH15 : (ch <> 105)) (PreH16 : (0 <= t)) (PreH17 : (t < template_len_113)) (PreH18 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH19 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH20 : (digits0 = (decimal_digits_113 (sum)))) (PreH21 : (numlen = (Zlength (digits0)))) (PreH22 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH23 : ((Zlength ((replace_i_payload_113 (template_payload_113) (digits0)))) = outlen)) (PreH24 : ((k + 1 ) <= (outlen + 1 ))) (PreH25 : (template_fill_state_113 t digits0 k out_l0 )) (PreH26 : (rows_well_formed_113 rows lst_size_pre )) (PreH27 : (odd_count_state_113 rows i output_rows0 )) (PreH28 : ((Zlength (output_rows0)) = i)) (PreH29 : ((Zlength (output_ptrs0)) = i)) ,
  (CharArray.full row_out (k + 1 ) (app (out_l0) ((cons ((signed_last_nbits (ch) (8))) ((@nil Z))))) )
  **  (CharArray.undef_seg row_out (k + 1 ) (outlen + 1 ) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
  **  (CharArray.full cur0 ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "data" ) )) # Ptr  |-> data0)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.full numbuf numlen digits0 )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (store_stringLit tpl0 template_literal_113 )
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
) \/
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (cur0: Z) (data0: Z) (output_rows0: (@list (@list Z))) (output_ptrs0: (@list Z)) (digits0: (@list Z)) (out_l0: (@list Z)) (tpl0: Z) (out: Z) (numbuf: Z) (row_out: Z) (i: Z) (ch: Z) (t: Z) (n: Z) (sum: Z) (numlen: Z) (outlen: Z) (k: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH2 : (0 <= k)) (PreH3 : (0 <= 1)) (PreH4 : (0 <= numlen)) (PreH5 : (cur0 <> 0)) (PreH6 : (out <> 0)) (PreH7 : (data0 <> 0)) (PreH8 : (numbuf <> 0)) (PreH9 : (row_out <> 0)) (PreH10 : (tpl0 <> 0)) (PreH11 : (tpl0 = (LitMap (template_literal_113)))) (PreH12 : (0 <= i)) (PreH13 : (i < lst_size_pre)) (PreH14 : (0 <= ch)) (PreH15 : (ch <> 105)) (PreH16 : (0 <= t)) (PreH17 : (t < template_len_113)) (PreH18 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH19 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH20 : (digits0 = (decimal_digits_113 (sum)))) (PreH21 : (numlen = (Zlength (digits0)))) (PreH22 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH23 : ((Zlength ((replace_i_payload_113 (template_payload_113) (digits0)))) = outlen)) (PreH24 : ((k + 1 ) <= (outlen + 1 ))) (PreH25 : (template_fill_state_113 t digits0 k out_l0 )) (PreH26 : (rows_well_formed_113 rows lst_size_pre )) (PreH27 : (odd_count_state_113 rows i output_rows0 )) (PreH28 : ((Zlength (output_rows0)) = i)) (PreH29 : ((Zlength (output_ptrs0)) = i)) ,
  (CharArray.full row_out (k + 1 ) (app (out_l0) ((cons ((signed_last_nbits (ch) (8))) ((@nil Z))))) )
  **  (CharArray.undef_seg row_out (k + 1 ) (outlen + 1 ) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
  **  (CharArray.full cur0 ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "data" ) )) # Ptr  |-> data0)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.full numbuf numlen digits0 )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (store_stringLit tpl0 template_literal_113 )
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
).

Definition odd_count_safety_wit_38_split_goal_1 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (cur0: Z) (data0: Z) (output_rows0: (@list (@list Z))) (output_ptrs0: (@list Z)) (digits0: (@list Z)) (out_l0: (@list Z)) (tpl0: Z) (out: Z) (numbuf: Z) (row_out: Z) (i: Z) (ch: Z) (t: Z) (n: Z) (sum: Z) (numlen: Z) (outlen: Z) (k: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH2 : (0 <= k)) (PreH3 : (0 <= 1)) (PreH4 : (0 <= numlen)) (PreH5 : (cur0 <> 0)) (PreH6 : (out <> 0)) (PreH7 : (data0 <> 0)) (PreH8 : (numbuf <> 0)) (PreH9 : (row_out <> 0)) (PreH10 : (tpl0 <> 0)) (PreH11 : (tpl0 = (LitMap (template_literal_113)))) (PreH12 : (0 <= i)) (PreH13 : (i < lst_size_pre)) (PreH14 : (0 <= ch)) (PreH15 : (ch <> 105)) (PreH16 : (0 <= t)) (PreH17 : (t < template_len_113)) (PreH18 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH19 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH20 : (digits0 = (decimal_digits_113 (sum)))) (PreH21 : (numlen = (Zlength (digits0)))) (PreH22 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH23 : ((Zlength ((replace_i_payload_113 (template_payload_113) (digits0)))) = outlen)) (PreH24 : ((k + 1 ) <= (outlen + 1 ))) (PreH25 : (template_fill_state_113 t digits0 k out_l0 )) (PreH26 : (rows_well_formed_113 rows lst_size_pre )) (PreH27 : (odd_count_state_113 rows i output_rows0 )) (PreH28 : ((Zlength (output_rows0)) = i)) (PreH29 : ((Zlength (output_ptrs0)) = i)) ,
  (CharArray.full row_out (k + 1 ) (app (out_l0) ((cons ((signed_last_nbits (ch) (8))) ((@nil Z))))) )
  **  (CharArray.undef_seg row_out (k + 1 ) (outlen + 1 ) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
  **  (CharArray.full cur0 ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "data" ) )) # Ptr  |-> data0)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.full numbuf numlen digits0 )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (store_stringLit tpl0 template_literal_113 )
|--
  “ ((k + 1 ) <= INT_MAX) ”
.

Definition odd_count_safety_wit_38_split_goal_2 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (cur0: Z) (data0: Z) (output_rows0: (@list (@list Z))) (output_ptrs0: (@list Z)) (digits0: (@list Z)) (out_l0: (@list Z)) (tpl0: Z) (out: Z) (numbuf: Z) (row_out: Z) (i: Z) (ch: Z) (t: Z) (n: Z) (sum: Z) (numlen: Z) (outlen: Z) (k: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH2 : (0 <= k)) (PreH3 : (0 <= 1)) (PreH4 : (0 <= numlen)) (PreH5 : (cur0 <> 0)) (PreH6 : (out <> 0)) (PreH7 : (data0 <> 0)) (PreH8 : (numbuf <> 0)) (PreH9 : (row_out <> 0)) (PreH10 : (tpl0 <> 0)) (PreH11 : (tpl0 = (LitMap (template_literal_113)))) (PreH12 : (0 <= i)) (PreH13 : (i < lst_size_pre)) (PreH14 : (0 <= ch)) (PreH15 : (ch <> 105)) (PreH16 : (0 <= t)) (PreH17 : (t < template_len_113)) (PreH18 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH19 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH20 : (digits0 = (decimal_digits_113 (sum)))) (PreH21 : (numlen = (Zlength (digits0)))) (PreH22 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH23 : ((Zlength ((replace_i_payload_113 (template_payload_113) (digits0)))) = outlen)) (PreH24 : ((k + 1 ) <= (outlen + 1 ))) (PreH25 : (template_fill_state_113 t digits0 k out_l0 )) (PreH26 : (rows_well_formed_113 rows lst_size_pre )) (PreH27 : (odd_count_state_113 rows i output_rows0 )) (PreH28 : ((Zlength (output_rows0)) = i)) (PreH29 : ((Zlength (output_ptrs0)) = i)) ,
  (CharArray.full row_out (k + 1 ) (app (out_l0) ((cons ((signed_last_nbits (ch) (8))) ((@nil Z))))) )
  **  (CharArray.undef_seg row_out (k + 1 ) (outlen + 1 ) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
  **  (CharArray.full cur0 ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "data" ) )) # Ptr  |-> data0)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.full numbuf numlen digits0 )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (store_stringLit tpl0 template_literal_113 )
|--
  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition odd_count_safety_wit_39 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (cur0: Z) (data0: Z) (output_rows0: (@list (@list Z))) (output_ptrs0: (@list Z)) (digits0: (@list Z)) (out_l0: (@list Z)) (tpl0: Z) (out: Z) (numbuf: Z) (row_out: Z) (i: Z) (ch: Z) (t: Z) (n: Z) (sum: Z) (numlen: Z) (outlen: Z) (k: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH2 : (0 <= k)) (PreH3 : (0 <= 1)) (PreH4 : (0 <= numlen)) (PreH5 : (cur0 <> 0)) (PreH6 : (out <> 0)) (PreH7 : (data0 <> 0)) (PreH8 : (numbuf <> 0)) (PreH9 : (row_out <> 0)) (PreH10 : (tpl0 <> 0)) (PreH11 : (tpl0 = (LitMap (template_literal_113)))) (PreH12 : (0 <= i)) (PreH13 : (i < lst_size_pre)) (PreH14 : (0 <= ch)) (PreH15 : (ch <> 105)) (PreH16 : (0 <= t)) (PreH17 : (t < template_len_113)) (PreH18 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH19 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH20 : (digits0 = (decimal_digits_113 (sum)))) (PreH21 : (numlen = (Zlength (digits0)))) (PreH22 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH23 : ((Zlength ((replace_i_payload_113 (template_payload_113) (digits0)))) = outlen)) (PreH24 : ((k + 1 ) <= (outlen + 1 ))) (PreH25 : (template_fill_state_113 t digits0 k out_l0 )) (PreH26 : (rows_well_formed_113 rows lst_size_pre )) (PreH27 : (odd_count_state_113 rows i output_rows0 )) (PreH28 : ((Zlength (output_rows0)) = i)) (PreH29 : ((Zlength (output_ptrs0)) = i)) ,
  (CharArray.full row_out (k + 1 ) (app (out_l0) ((cons ((signed_last_nbits (ch) (8))) ((@nil Z))))) )
  **  (CharArray.undef_seg row_out (k + 1 ) (outlen + 1 ) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
  **  (CharArray.full cur0 ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "data" ) )) # Ptr  |-> data0)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.full numbuf numlen digits0 )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (store_stringLit tpl0 template_literal_113 )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition odd_count_safety_wit_40 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (cur0: Z) (data0: Z) (output_rows0: (@list (@list Z))) (output_ptrs0: (@list Z)) (digits0: (@list Z)) (out_l0: (@list Z)) (tpl0: Z) (out: Z) (numbuf: Z) (row_out: Z) (i: Z) (ch: Z) (t: Z) (n: Z) (sum: Z) (numlen: Z) (outlen: Z) (k: Z) (retval: Z) (PreH1 : (retval = (row_out + (k * sizeof(CHAR) ) ))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (0 <= k)) (PreH4 : (0 <= 1)) (PreH5 : (cur0 <> 0)) (PreH6 : (out <> 0)) (PreH7 : (data0 <> 0)) (PreH8 : (numbuf <> 0)) (PreH9 : (row_out <> 0)) (PreH10 : (tpl0 <> 0)) (PreH11 : (tpl0 = (LitMap (template_literal_113)))) (PreH12 : (0 <= i)) (PreH13 : (i < lst_size_pre)) (PreH14 : (0 <= ch)) (PreH15 : (ch = 105)) (PreH16 : (0 <= t)) (PreH17 : (t < template_len_113)) (PreH18 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH19 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH20 : (digits0 = (decimal_digits_113 (sum)))) (PreH21 : (numlen = (Zlength (digits0)))) (PreH22 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH23 : ((Zlength ((replace_i_payload_113 (template_payload_113) (digits0)))) = outlen)) (PreH24 : ((k + numlen ) <= (outlen + 1 ))) (PreH25 : (0 <= numlen)) (PreH26 : (numlen < INT_MAX)) (PreH27 : (all_ascii digits0 )) (PreH28 : (template_fill_state_113 t digits0 k out_l0 )) (PreH29 : (rows_well_formed_113 rows lst_size_pre )) (PreH30 : (odd_count_state_113 rows i output_rows0 )) (PreH31 : ((Zlength (output_rows0)) = i)) (PreH32 : ((Zlength (output_ptrs0)) = i)) ,
  (CharArray.full (row_out + (k * sizeof(CHAR) ) ) numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
  **  (CharArray.full cur0 ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "data" ) )) # Ptr  |-> data0)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> (k + numlen ))
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full row_out k out_l0 )
  **  (CharArray.undef_seg row_out (k + numlen ) (outlen + 1 ) )
  **  (store_stringLit tpl0 template_literal_113 )
|--
  “ ((t + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (t + 1 )) ”
) \/
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (cur0: Z) (data0: Z) (output_rows0: (@list (@list Z))) (output_ptrs0: (@list Z)) (digits0: (@list Z)) (out_l0: (@list Z)) (tpl0: Z) (out: Z) (numbuf: Z) (row_out: Z) (i: Z) (ch: Z) (t: Z) (n: Z) (sum: Z) (numlen: Z) (outlen: Z) (k: Z) (retval: Z) (PreH1 : (retval = (row_out + (k * sizeof(CHAR) ) ))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (0 <= k)) (PreH4 : (0 <= 1)) (PreH5 : (cur0 <> 0)) (PreH6 : (out <> 0)) (PreH7 : (data0 <> 0)) (PreH8 : (numbuf <> 0)) (PreH9 : (row_out <> 0)) (PreH10 : (tpl0 <> 0)) (PreH11 : (tpl0 = (LitMap (template_literal_113)))) (PreH12 : (0 <= i)) (PreH13 : (i < lst_size_pre)) (PreH14 : (0 <= ch)) (PreH15 : (ch = 105)) (PreH16 : (0 <= t)) (PreH17 : (t < template_len_113)) (PreH18 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH19 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH20 : (digits0 = (decimal_digits_113 (sum)))) (PreH21 : (numlen = (Zlength (digits0)))) (PreH22 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH23 : ((Zlength ((replace_i_payload_113 (template_payload_113) (digits0)))) = outlen)) (PreH24 : ((k + numlen ) <= (outlen + 1 ))) (PreH25 : (0 <= numlen)) (PreH26 : (numlen < INT_MAX)) (PreH27 : (all_ascii digits0 )) (PreH28 : (template_fill_state_113 t digits0 k out_l0 )) (PreH29 : (rows_well_formed_113 rows lst_size_pre )) (PreH30 : (odd_count_state_113 rows i output_rows0 )) (PreH31 : ((Zlength (output_rows0)) = i)) (PreH32 : ((Zlength (output_ptrs0)) = i)) ,
  (CharArray.full (row_out + (k * sizeof(CHAR) ) ) numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
  **  (CharArray.full cur0 ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "data" ) )) # Ptr  |-> data0)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> (k + numlen ))
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full row_out k out_l0 )
  **  (CharArray.undef_seg row_out (k + numlen ) (outlen + 1 ) )
  **  (store_stringLit tpl0 template_literal_113 )
|--
  “ ((t + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (t + 1 )) ”
).

Definition odd_count_safety_wit_40_split_goal_1 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (cur0: Z) (data0: Z) (output_rows0: (@list (@list Z))) (output_ptrs0: (@list Z)) (digits0: (@list Z)) (out_l0: (@list Z)) (tpl0: Z) (out: Z) (numbuf: Z) (row_out: Z) (i: Z) (ch: Z) (t: Z) (n: Z) (sum: Z) (numlen: Z) (outlen: Z) (k: Z) (retval: Z) (PreH1 : (retval = (row_out + (k * sizeof(CHAR) ) ))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (0 <= k)) (PreH4 : (0 <= 1)) (PreH5 : (cur0 <> 0)) (PreH6 : (out <> 0)) (PreH7 : (data0 <> 0)) (PreH8 : (numbuf <> 0)) (PreH9 : (row_out <> 0)) (PreH10 : (tpl0 <> 0)) (PreH11 : (tpl0 = (LitMap (template_literal_113)))) (PreH12 : (0 <= i)) (PreH13 : (i < lst_size_pre)) (PreH14 : (0 <= ch)) (PreH15 : (ch = 105)) (PreH16 : (0 <= t)) (PreH17 : (t < template_len_113)) (PreH18 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH19 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH20 : (digits0 = (decimal_digits_113 (sum)))) (PreH21 : (numlen = (Zlength (digits0)))) (PreH22 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH23 : ((Zlength ((replace_i_payload_113 (template_payload_113) (digits0)))) = outlen)) (PreH24 : ((k + numlen ) <= (outlen + 1 ))) (PreH25 : (0 <= numlen)) (PreH26 : (numlen < INT_MAX)) (PreH27 : (all_ascii digits0 )) (PreH28 : (template_fill_state_113 t digits0 k out_l0 )) (PreH29 : (rows_well_formed_113 rows lst_size_pre )) (PreH30 : (odd_count_state_113 rows i output_rows0 )) (PreH31 : ((Zlength (output_rows0)) = i)) (PreH32 : ((Zlength (output_ptrs0)) = i)) ,
  (CharArray.full (row_out + (k * sizeof(CHAR) ) ) numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
  **  (CharArray.full cur0 ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "data" ) )) # Ptr  |-> data0)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> (k + numlen ))
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full row_out k out_l0 )
  **  (CharArray.undef_seg row_out (k + numlen ) (outlen + 1 ) )
  **  (store_stringLit tpl0 template_literal_113 )
|--
  “ ((t + 1 ) <= INT_MAX) ”
.

Definition odd_count_safety_wit_40_split_goal_2 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (cur0: Z) (data0: Z) (output_rows0: (@list (@list Z))) (output_ptrs0: (@list Z)) (digits0: (@list Z)) (out_l0: (@list Z)) (tpl0: Z) (out: Z) (numbuf: Z) (row_out: Z) (i: Z) (ch: Z) (t: Z) (n: Z) (sum: Z) (numlen: Z) (outlen: Z) (k: Z) (retval: Z) (PreH1 : (retval = (row_out + (k * sizeof(CHAR) ) ))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (0 <= k)) (PreH4 : (0 <= 1)) (PreH5 : (cur0 <> 0)) (PreH6 : (out <> 0)) (PreH7 : (data0 <> 0)) (PreH8 : (numbuf <> 0)) (PreH9 : (row_out <> 0)) (PreH10 : (tpl0 <> 0)) (PreH11 : (tpl0 = (LitMap (template_literal_113)))) (PreH12 : (0 <= i)) (PreH13 : (i < lst_size_pre)) (PreH14 : (0 <= ch)) (PreH15 : (ch = 105)) (PreH16 : (0 <= t)) (PreH17 : (t < template_len_113)) (PreH18 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH19 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH20 : (digits0 = (decimal_digits_113 (sum)))) (PreH21 : (numlen = (Zlength (digits0)))) (PreH22 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH23 : ((Zlength ((replace_i_payload_113 (template_payload_113) (digits0)))) = outlen)) (PreH24 : ((k + numlen ) <= (outlen + 1 ))) (PreH25 : (0 <= numlen)) (PreH26 : (numlen < INT_MAX)) (PreH27 : (all_ascii digits0 )) (PreH28 : (template_fill_state_113 t digits0 k out_l0 )) (PreH29 : (rows_well_formed_113 rows lst_size_pre )) (PreH30 : (odd_count_state_113 rows i output_rows0 )) (PreH31 : ((Zlength (output_rows0)) = i)) (PreH32 : ((Zlength (output_ptrs0)) = i)) ,
  (CharArray.full (row_out + (k * sizeof(CHAR) ) ) numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
  **  (CharArray.full cur0 ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "data" ) )) # Ptr  |-> data0)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> (k + numlen ))
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full row_out k out_l0 )
  **  (CharArray.undef_seg row_out (k + numlen ) (outlen + 1 ) )
  **  (store_stringLit tpl0 template_literal_113 )
|--
  “ ((INT_MIN) <= (t + 1 )) ”
.

Definition odd_count_safety_wit_41 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (cur0: Z) (data0: Z) (output_rows0: (@list (@list Z))) (output_ptrs0: (@list Z)) (digits0: (@list Z)) (out_l0: (@list Z)) (tpl0: Z) (out: Z) (numbuf: Z) (row_out: Z) (i: Z) (ch: Z) (t: Z) (n: Z) (sum: Z) (numlen: Z) (outlen: Z) (k: Z) (retval: Z) (PreH1 : (retval = (row_out + (k * sizeof(CHAR) ) ))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (0 <= k)) (PreH4 : (0 <= 1)) (PreH5 : (cur0 <> 0)) (PreH6 : (out <> 0)) (PreH7 : (data0 <> 0)) (PreH8 : (numbuf <> 0)) (PreH9 : (row_out <> 0)) (PreH10 : (tpl0 <> 0)) (PreH11 : (tpl0 = (LitMap (template_literal_113)))) (PreH12 : (0 <= i)) (PreH13 : (i < lst_size_pre)) (PreH14 : (0 <= ch)) (PreH15 : (ch = 105)) (PreH16 : (0 <= t)) (PreH17 : (t < template_len_113)) (PreH18 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH19 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH20 : (digits0 = (decimal_digits_113 (sum)))) (PreH21 : (numlen = (Zlength (digits0)))) (PreH22 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH23 : ((Zlength ((replace_i_payload_113 (template_payload_113) (digits0)))) = outlen)) (PreH24 : ((k + numlen ) <= (outlen + 1 ))) (PreH25 : (0 <= numlen)) (PreH26 : (numlen < INT_MAX)) (PreH27 : (all_ascii digits0 )) (PreH28 : (template_fill_state_113 t digits0 k out_l0 )) (PreH29 : (rows_well_formed_113 rows lst_size_pre )) (PreH30 : (odd_count_state_113 rows i output_rows0 )) (PreH31 : ((Zlength (output_rows0)) = i)) (PreH32 : ((Zlength (output_ptrs0)) = i)) ,
  (CharArray.full (row_out + (k * sizeof(CHAR) ) ) numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
  **  (CharArray.full cur0 ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "data" ) )) # Ptr  |-> data0)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> (k + numlen ))
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full row_out k out_l0 )
  **  (CharArray.undef_seg row_out (k + numlen ) (outlen + 1 ) )
  **  (store_stringLit tpl0 template_literal_113 )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition odd_count_safety_wit_42 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (cur0: Z) (data0: Z) (output_rows0: (@list (@list Z))) (output_ptrs0: (@list Z)) (digits0: (@list Z)) (out_l0: (@list Z)) (tpl0: Z) (out: Z) (numbuf: Z) (row_out: Z) (i: Z) (ch: Z) (t: Z) (n: Z) (sum: Z) (numlen: Z) (outlen: Z) (k: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH2 : (0 <= k)) (PreH3 : (0 <= 1)) (PreH4 : (0 <= numlen)) (PreH5 : (cur0 <> 0)) (PreH6 : (out <> 0)) (PreH7 : (data0 <> 0)) (PreH8 : (numbuf <> 0)) (PreH9 : (row_out <> 0)) (PreH10 : (tpl0 <> 0)) (PreH11 : (tpl0 = (LitMap (template_literal_113)))) (PreH12 : (0 <= i)) (PreH13 : (i < lst_size_pre)) (PreH14 : (0 <= ch)) (PreH15 : (ch <> 105)) (PreH16 : (0 <= t)) (PreH17 : (t < template_len_113)) (PreH18 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH19 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH20 : (digits0 = (decimal_digits_113 (sum)))) (PreH21 : (numlen = (Zlength (digits0)))) (PreH22 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH23 : ((Zlength ((replace_i_payload_113 (template_payload_113) (digits0)))) = outlen)) (PreH24 : ((k + 1 ) <= (outlen + 1 ))) (PreH25 : (template_fill_state_113 t digits0 k out_l0 )) (PreH26 : (rows_well_formed_113 rows lst_size_pre )) (PreH27 : (odd_count_state_113 rows i output_rows0 )) (PreH28 : ((Zlength (output_rows0)) = i)) (PreH29 : ((Zlength (output_ptrs0)) = i)) ,
  (CharArray.full row_out (k + 1 ) (app (out_l0) ((cons ((signed_last_nbits (ch) (8))) ((@nil Z))))) )
  **  (CharArray.undef_seg row_out (k + 1 ) (outlen + 1 ) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
  **  (CharArray.full cur0 ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "data" ) )) # Ptr  |-> data0)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.full numbuf numlen digits0 )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (store_stringLit tpl0 template_literal_113 )
|--
  “ ((t + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (t + 1 )) ”
) \/
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (cur0: Z) (data0: Z) (output_rows0: (@list (@list Z))) (output_ptrs0: (@list Z)) (digits0: (@list Z)) (out_l0: (@list Z)) (tpl0: Z) (out: Z) (numbuf: Z) (row_out: Z) (i: Z) (ch: Z) (t: Z) (n: Z) (sum: Z) (numlen: Z) (outlen: Z) (k: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH2 : (0 <= k)) (PreH3 : (0 <= 1)) (PreH4 : (0 <= numlen)) (PreH5 : (cur0 <> 0)) (PreH6 : (out <> 0)) (PreH7 : (data0 <> 0)) (PreH8 : (numbuf <> 0)) (PreH9 : (row_out <> 0)) (PreH10 : (tpl0 <> 0)) (PreH11 : (tpl0 = (LitMap (template_literal_113)))) (PreH12 : (0 <= i)) (PreH13 : (i < lst_size_pre)) (PreH14 : (0 <= ch)) (PreH15 : (ch <> 105)) (PreH16 : (0 <= t)) (PreH17 : (t < template_len_113)) (PreH18 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH19 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH20 : (digits0 = (decimal_digits_113 (sum)))) (PreH21 : (numlen = (Zlength (digits0)))) (PreH22 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH23 : ((Zlength ((replace_i_payload_113 (template_payload_113) (digits0)))) = outlen)) (PreH24 : ((k + 1 ) <= (outlen + 1 ))) (PreH25 : (template_fill_state_113 t digits0 k out_l0 )) (PreH26 : (rows_well_formed_113 rows lst_size_pre )) (PreH27 : (odd_count_state_113 rows i output_rows0 )) (PreH28 : ((Zlength (output_rows0)) = i)) (PreH29 : ((Zlength (output_ptrs0)) = i)) ,
  (CharArray.full row_out (k + 1 ) (app (out_l0) ((cons ((signed_last_nbits (ch) (8))) ((@nil Z))))) )
  **  (CharArray.undef_seg row_out (k + 1 ) (outlen + 1 ) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
  **  (CharArray.full cur0 ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "data" ) )) # Ptr  |-> data0)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.full numbuf numlen digits0 )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (store_stringLit tpl0 template_literal_113 )
|--
  “ ((t + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (t + 1 )) ”
).

Definition odd_count_safety_wit_42_split_goal_1 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (cur0: Z) (data0: Z) (output_rows0: (@list (@list Z))) (output_ptrs0: (@list Z)) (digits0: (@list Z)) (out_l0: (@list Z)) (tpl0: Z) (out: Z) (numbuf: Z) (row_out: Z) (i: Z) (ch: Z) (t: Z) (n: Z) (sum: Z) (numlen: Z) (outlen: Z) (k: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH2 : (0 <= k)) (PreH3 : (0 <= 1)) (PreH4 : (0 <= numlen)) (PreH5 : (cur0 <> 0)) (PreH6 : (out <> 0)) (PreH7 : (data0 <> 0)) (PreH8 : (numbuf <> 0)) (PreH9 : (row_out <> 0)) (PreH10 : (tpl0 <> 0)) (PreH11 : (tpl0 = (LitMap (template_literal_113)))) (PreH12 : (0 <= i)) (PreH13 : (i < lst_size_pre)) (PreH14 : (0 <= ch)) (PreH15 : (ch <> 105)) (PreH16 : (0 <= t)) (PreH17 : (t < template_len_113)) (PreH18 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH19 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH20 : (digits0 = (decimal_digits_113 (sum)))) (PreH21 : (numlen = (Zlength (digits0)))) (PreH22 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH23 : ((Zlength ((replace_i_payload_113 (template_payload_113) (digits0)))) = outlen)) (PreH24 : ((k + 1 ) <= (outlen + 1 ))) (PreH25 : (template_fill_state_113 t digits0 k out_l0 )) (PreH26 : (rows_well_formed_113 rows lst_size_pre )) (PreH27 : (odd_count_state_113 rows i output_rows0 )) (PreH28 : ((Zlength (output_rows0)) = i)) (PreH29 : ((Zlength (output_ptrs0)) = i)) ,
  (CharArray.full row_out (k + 1 ) (app (out_l0) ((cons ((signed_last_nbits (ch) (8))) ((@nil Z))))) )
  **  (CharArray.undef_seg row_out (k + 1 ) (outlen + 1 ) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
  **  (CharArray.full cur0 ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "data" ) )) # Ptr  |-> data0)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.full numbuf numlen digits0 )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (store_stringLit tpl0 template_literal_113 )
|--
  “ ((t + 1 ) <= INT_MAX) ”
.

Definition odd_count_safety_wit_42_split_goal_2 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (cur0: Z) (data0: Z) (output_rows0: (@list (@list Z))) (output_ptrs0: (@list Z)) (digits0: (@list Z)) (out_l0: (@list Z)) (tpl0: Z) (out: Z) (numbuf: Z) (row_out: Z) (i: Z) (ch: Z) (t: Z) (n: Z) (sum: Z) (numlen: Z) (outlen: Z) (k: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH2 : (0 <= k)) (PreH3 : (0 <= 1)) (PreH4 : (0 <= numlen)) (PreH5 : (cur0 <> 0)) (PreH6 : (out <> 0)) (PreH7 : (data0 <> 0)) (PreH8 : (numbuf <> 0)) (PreH9 : (row_out <> 0)) (PreH10 : (tpl0 <> 0)) (PreH11 : (tpl0 = (LitMap (template_literal_113)))) (PreH12 : (0 <= i)) (PreH13 : (i < lst_size_pre)) (PreH14 : (0 <= ch)) (PreH15 : (ch <> 105)) (PreH16 : (0 <= t)) (PreH17 : (t < template_len_113)) (PreH18 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH19 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH20 : (digits0 = (decimal_digits_113 (sum)))) (PreH21 : (numlen = (Zlength (digits0)))) (PreH22 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH23 : ((Zlength ((replace_i_payload_113 (template_payload_113) (digits0)))) = outlen)) (PreH24 : ((k + 1 ) <= (outlen + 1 ))) (PreH25 : (template_fill_state_113 t digits0 k out_l0 )) (PreH26 : (rows_well_formed_113 rows lst_size_pre )) (PreH27 : (odd_count_state_113 rows i output_rows0 )) (PreH28 : ((Zlength (output_rows0)) = i)) (PreH29 : ((Zlength (output_ptrs0)) = i)) ,
  (CharArray.full row_out (k + 1 ) (app (out_l0) ((cons ((signed_last_nbits (ch) (8))) ((@nil Z))))) )
  **  (CharArray.undef_seg row_out (k + 1 ) (outlen + 1 ) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
  **  (CharArray.full cur0 ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "data" ) )) # Ptr  |-> data0)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.full numbuf numlen digits0 )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (store_stringLit tpl0 template_literal_113 )
|--
  “ ((INT_MIN) <= (t + 1 )) ”
.

Definition odd_count_safety_wit_43 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (cur0: Z) (data0: Z) (output_rows0: (@list (@list Z))) (output_ptrs0: (@list Z)) (digits0: (@list Z)) (out_l0: (@list Z)) (tpl0: Z) (out: Z) (numbuf: Z) (row_out: Z) (i: Z) (ch: Z) (t: Z) (n: Z) (sum: Z) (numlen: Z) (outlen: Z) (k: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH2 : (0 <= k)) (PreH3 : (0 <= 1)) (PreH4 : (0 <= numlen)) (PreH5 : (cur0 <> 0)) (PreH6 : (out <> 0)) (PreH7 : (data0 <> 0)) (PreH8 : (numbuf <> 0)) (PreH9 : (row_out <> 0)) (PreH10 : (tpl0 <> 0)) (PreH11 : (tpl0 = (LitMap (template_literal_113)))) (PreH12 : (0 <= i)) (PreH13 : (i < lst_size_pre)) (PreH14 : (0 <= ch)) (PreH15 : (ch <> 105)) (PreH16 : (0 <= t)) (PreH17 : (t < template_len_113)) (PreH18 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH19 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH20 : (digits0 = (decimal_digits_113 (sum)))) (PreH21 : (numlen = (Zlength (digits0)))) (PreH22 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH23 : ((Zlength ((replace_i_payload_113 (template_payload_113) (digits0)))) = outlen)) (PreH24 : ((k + 1 ) <= (outlen + 1 ))) (PreH25 : (template_fill_state_113 t digits0 k out_l0 )) (PreH26 : (rows_well_formed_113 rows lst_size_pre )) (PreH27 : (odd_count_state_113 rows i output_rows0 )) (PreH28 : ((Zlength (output_rows0)) = i)) (PreH29 : ((Zlength (output_ptrs0)) = i)) ,
  (CharArray.full row_out (k + 1 ) (app (out_l0) ((cons ((signed_last_nbits (ch) (8))) ((@nil Z))))) )
  **  (CharArray.undef_seg row_out (k + 1 ) (outlen + 1 ) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
  **  (CharArray.full cur0 ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "data" ) )) # Ptr  |-> data0)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.full numbuf numlen digits0 )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (store_stringLit tpl0 template_literal_113 )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition odd_count_safety_wit_44 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (cur0: Z) (data0: Z) (output_rows0: (@list (@list Z))) (output_ptrs0: (@list Z)) (digits0: (@list Z)) (out_l0: (@list Z)) (tpl0: Z) (out: Z) (numbuf: Z) (row_out: Z) (i: Z) (ch: Z) (n: Z) (sum: Z) (numlen: Z) (outlen: Z) (k: Z) (PreH1 : (cur0 <> 0)) (PreH2 : (out <> 0)) (PreH3 : (data0 <> 0)) (PreH4 : (numbuf <> 0)) (PreH5 : (row_out <> 0)) (PreH6 : (tpl0 <> 0)) (PreH7 : (tpl0 = (LitMap (template_literal_113)))) (PreH8 : (0 <= i)) (PreH9 : (i < lst_size_pre)) (PreH10 : (0 <= ch)) (PreH11 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH12 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH13 : (digits0 = (decimal_digits_113 (sum)))) (PreH14 : (numlen = (Zlength (digits0)))) (PreH15 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH16 : (out_l0 = (replace_i_payload_113 (template_payload_113) (digits0)))) (PreH17 : (k = (Zlength (out_l0)))) (PreH18 : (k = outlen)) (PreH19 : ((k + 1 ) <= (outlen + 1 ))) (PreH20 : ((outlen + 1 ) < INT_MAX)) (PreH21 : (rows_well_formed_113 rows lst_size_pre )) (PreH22 : (odd_count_state_113 rows i output_rows0 )) (PreH23 : ((Zlength (output_rows0)) = i)) (PreH24 : ((Zlength (output_ptrs0)) = i)) ,
  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "data" ) )) # Ptr  |-> data0)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "t" ) )) # Int  |-> template_len_113)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  (store_string cur0 (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.undef_full numbuf 32 )
  **  (CharArray.full row_out k out_l0 )
  **  (CharArray.undef_seg row_out k (outlen + 1 ) )
  **  (store_stringLit tpl0 template_literal_113 )
  **  (GlobalStrings LitMap )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition odd_count_safety_wit_45 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (cur0: Z) (data0: Z) (output_rows0: (@list (@list Z))) (output_ptrs0: (@list Z)) (digits0: (@list Z)) (out_l0: (@list Z)) (tpl0: Z) (out: Z) (numbuf: Z) (row_out: Z) (i: Z) (ch: Z) (sum: Z) (numlen: Z) (outlen: Z) (k: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH2 : (0 <= (k + 1 ))) (PreH3 : (cur0 <> 0)) (PreH4 : (out <> 0)) (PreH5 : (data0 <> 0)) (PreH6 : (numbuf <> 0)) (PreH7 : (row_out <> 0)) (PreH8 : (tpl0 <> 0)) (PreH9 : (tpl0 = (LitMap (template_literal_113)))) (PreH10 : (0 <= i)) (PreH11 : (i < lst_size_pre)) (PreH12 : (0 <= ch)) (PreH13 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH14 : (digits0 = (decimal_digits_113 (sum)))) (PreH15 : (numlen = (Zlength (digits0)))) (PreH16 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH17 : (out_l0 = (replace_i_payload_113 (template_payload_113) (digits0)))) (PreH18 : (k = outlen)) (PreH19 : ((k + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))))) (PreH20 : (rows_well_formed_113 rows lst_size_pre )) (PreH21 : (odd_count_state_113 rows i output_rows0 )) (PreH22 : ((Zlength (output_rows0)) = i)) (PreH23 : ((Zlength (output_ptrs0)) = i)) ,
  (PtrArray.seg data0 0 (i + 1 ) (app (output_ptrs0) ((cons (row_out) ((@nil Z))))) )
  **  (PtrArray.undef_seg data0 (i + 1 ) lst_size_pre )
  **  (CharArray.full cur0 ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "data" ) )) # Ptr  |-> data0)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "t" ) )) # Int  |-> template_len_113)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (CharArray.undef_full numbuf 32 )
  **  (CharArray.full row_out (k + 1 ) (odd_count_row_113 ((row_at_113 (i) (rows)))) )
  **  (GlobalStrings LitMap )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition odd_count_entail_wit_1 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (0 <= lst_size_pre)) (PreH5 : (lst_size_pre <= 100)) (PreH6 : (rows_well_formed_113 rows lst_size_pre )) (PreH7 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH9 : (problem_113_pre_z rows )) ,
  (CharArray.undef_full retval_3 32 )
  **  (GlobalStrings LitMap )
  **  (PtrArray.undef_full retval_2 lst_size_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.full lst_pre lst_size_pre rows )
|--
  EX (output_ptrs0: (@list Z))  (output_rows0: (@list (@list Z))) ,
  “ (retval <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval_3 <> 0) ” 
  &&  “ (((LitMap (("the number of odd elements in the string i of the input."%string))) + (0 * sizeof(CHAR) ) ) <> 0) ” 
  &&  “ (((LitMap (("the number of odd elements in the string i of the input."%string))) + (0 * sizeof(CHAR) ) ) = (LitMap (template_literal_113))) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (odd_count_state_113 rows 0 output_rows0 ) ” 
  &&  “ ((Zlength (output_rows0)) = 0) ” 
  &&  “ ((Zlength (output_ptrs0)) = 0) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.full lst_pre lst_size_pre rows )
  **  (PtrArray.seg retval_2 0 0 output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg retval_2 0 lst_size_pre )
  **  (CharArray.undef_full retval_3 32 )
  **  (GlobalStrings LitMap )
) \/
(
forall (lst_size_pre: Z) (rows: (@list (@list Z))) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (0 <= lst_size_pre)) (PreH5 : (lst_size_pre <= 100)) (PreH6 : (rows_well_formed_113 rows lst_size_pre )) (PreH7 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH9 : (problem_113_pre_z rows )) ,
  (CharArray.undef_full retval_3 32 )
  **  (GlobalStrings LitMap )
|--
  EX (output_rows0: (@list (@list Z))) ,
  “ (retval <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval_3 <> 0) ” 
  &&  “ (((LitMap (("the number of odd elements in the string i of the input."%string))) + (0 * sizeof(CHAR) ) ) <> 0) ” 
  &&  “ (((LitMap (("the number of odd elements in the string i of the input."%string))) + (0 * sizeof(CHAR) ) ) = (LitMap (template_literal_113))) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (odd_count_state_113 rows 0 output_rows0 ) ” 
  &&  “ ((Zlength (output_rows0)) = 0) ” 
  &&  “ ((Zlength ((@nil Z))) = 0) ”
  &&  (odd_count_rows_heap_113 (@nil Z) output_rows0 )
  **  (CharArray.undef_full retval_3 32 )
  **  (GlobalStrings LitMap )
).

Definition odd_count_entail_wit_2 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs0_2: (@list Z)) (output_rows0_2: (@list (@list Z))) (t: Z) (k: Z) (outlen: Z) (numlen: Z) (ch: Z) (sum: Z) (n: Z) (i: Z) (numbuf: Z) (out: Z) (tpl0: Z) (data0: Z) (row_ptr: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < lst_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (data0 <> 0)) (PreH5 : (numbuf <> 0)) (PreH6 : (tpl0 <> 0)) (PreH7 : (tpl0 = (LitMap (template_literal_113)))) (PreH8 : (0 <= i)) (PreH9 : (i <= lst_size_pre)) (PreH10 : (0 <= n)) (PreH11 : (0 <= sum)) (PreH12 : (0 <= ch)) (PreH13 : (0 <= numlen)) (PreH14 : (0 <= outlen)) (PreH15 : (0 <= k)) (PreH16 : (0 <= t)) (PreH17 : (rows_well_formed_113 rows lst_size_pre )) (PreH18 : (odd_count_state_113 rows i output_rows0_2 )) (PreH19 : ((Zlength (output_rows0_2)) = i)) (PreH20 : ((Zlength (output_ptrs0_2)) = i)) ,
  (CharPtrArray2.full lst_pre lst_size_pre rows )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0_2 )
  **  (odd_count_rows_heap_113 output_ptrs0_2 output_rows0_2 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
|--
  EX (output_ptrs0: (@list Z))  (output_rows0: (@list (@list Z))) ,
  “ (row_ptr <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data0 <> 0) ” 
  &&  “ (numbuf <> 0) ” 
  &&  “ (tpl0 <> 0) ” 
  &&  “ (tpl0 = (LitMap (template_literal_113))) ” 
  &&  “ (n = 0) ” 
  &&  “ (sum = 0) ” 
  &&  “ (ch = 0) ” 
  &&  “ (numlen = 0) ” 
  &&  “ (outlen = 0) ” 
  &&  “ (k = 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (odd_count_state_113 rows i output_rows0 ) ” 
  &&  “ ((Zlength (output_rows0)) = i) ” 
  &&  “ ((Zlength (output_ptrs0)) = i) ” 
  &&  “ (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) ) ” 
  &&  “ ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX) ”
  &&  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
) \/
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs0_2: (@list Z)) (output_rows0_2: (@list (@list Z))) (t: Z) (k: Z) (outlen: Z) (numlen: Z) (ch: Z) (sum: Z) (n: Z) (i: Z) (numbuf: Z) (out: Z) (tpl0: Z) (data0: Z) (row_ptr: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < lst_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (data0 <> 0)) (PreH5 : (numbuf <> 0)) (PreH6 : (tpl0 <> 0)) (PreH7 : (tpl0 = (LitMap (template_literal_113)))) (PreH8 : (0 <= i)) (PreH9 : (i <= lst_size_pre)) (PreH10 : (0 <= n)) (PreH11 : (0 <= sum)) (PreH12 : (0 <= ch)) (PreH13 : (0 <= numlen)) (PreH14 : (0 <= outlen)) (PreH15 : (0 <= k)) (PreH16 : (0 <= t)) (PreH17 : (rows_well_formed_113 rows lst_size_pre )) (PreH18 : (odd_count_state_113 rows i output_rows0_2 )) (PreH19 : ((Zlength (output_rows0_2)) = i)) (PreH20 : ((Zlength (output_ptrs0_2)) = i)) ,
  (CharPtrArray2.full lst_pre lst_size_pre rows )
  **  (odd_count_rows_heap_113 output_ptrs0_2 output_rows0_2 )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
|--
  EX (output_rows0: (@list (@list Z))) ,
  “ (row_ptr <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data0 <> 0) ” 
  &&  “ (numbuf <> 0) ” 
  &&  “ (tpl0 <> 0) ” 
  &&  “ (tpl0 = (LitMap (template_literal_113))) ” 
  &&  “ (n = 0) ” 
  &&  “ (sum = 0) ” 
  &&  “ (ch = 0) ” 
  &&  “ (numlen = 0) ” 
  &&  “ (outlen = 0) ” 
  &&  “ (k = 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (odd_count_state_113 rows i output_rows0 ) ” 
  &&  “ ((Zlength (output_rows0)) = i) ” 
  &&  “ ((Zlength (output_ptrs0_2)) = i) ” 
  &&  “ (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) ) ” 
  &&  “ ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX) ”
  &&  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (odd_count_rows_heap_113 output_ptrs0_2 output_rows0 )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
).

Definition odd_count_entail_wit_3 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (cur0: Z) (data0: Z) (output_rows0_2: (@list (@list Z))) (output_ptrs0_2: (@list Z)) (tpl0: Z) (out: Z) (numbuf: Z) (n: Z) (sum: Z) (ch: Z) (numlen: Z) (outlen: Z) (k: Z) (t: Z) (i: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (cur0 <> 0)) (PreH4 : (out <> 0)) (PreH5 : (data0 <> 0)) (PreH6 : (numbuf <> 0)) (PreH7 : (tpl0 <> 0)) (PreH8 : (tpl0 = (LitMap (template_literal_113)))) (PreH9 : (n = 0)) (PreH10 : (sum = 0)) (PreH11 : (ch = 0)) (PreH12 : (numlen = 0)) (PreH13 : (outlen = 0)) (PreH14 : (k = 0)) (PreH15 : (t = 0)) (PreH16 : (0 <= i)) (PreH17 : (i < lst_size_pre)) (PreH18 : (rows_well_formed_113 rows lst_size_pre )) (PreH19 : (odd_count_state_113 rows i output_rows0_2 )) (PreH20 : ((Zlength (output_rows0_2)) = i)) (PreH21 : ((Zlength (output_ptrs0_2)) = i)) (PreH22 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH23 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  (store_string cur0 (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0_2 )
  **  (odd_count_rows_heap_113 output_ptrs0_2 output_rows0_2 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
|--
  EX (output_ptrs0: (@list Z))  (output_rows0: (@list (@list Z))) ,
  “ (cur0 <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data0 <> 0) ” 
  &&  “ (numbuf <> 0) ” 
  &&  “ (tpl0 <> 0) ” 
  &&  “ (tpl0 = (LitMap (template_literal_113))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (0 <= numlen) ” 
  &&  “ (0 <= outlen) ” 
  &&  “ (0 <= k) ” 
  &&  “ (0 <= t) ” 
  &&  “ (retval = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (odd_count_state_113 rows i output_rows0 ) ” 
  &&  “ ((Zlength (output_rows0)) = i) ” 
  &&  “ ((Zlength (output_ptrs0)) = i) ” 
  &&  “ (0 = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (0))) ”
  &&  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  (store_string cur0 (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
) \/
(
forall (lst_size_pre: Z) (rows: (@list (@list Z))) (cur0: Z) (data0: Z) (output_rows0_2: (@list (@list Z))) (output_ptrs0_2: (@list Z)) (tpl0: Z) (out: Z) (numbuf: Z) (n: Z) (sum: Z) (ch: Z) (numlen: Z) (outlen: Z) (k: Z) (t: Z) (i: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (cur0 <> 0)) (PreH4 : (out <> 0)) (PreH5 : (data0 <> 0)) (PreH6 : (numbuf <> 0)) (PreH7 : (tpl0 <> 0)) (PreH8 : (tpl0 = (LitMap (template_literal_113)))) (PreH9 : (n = 0)) (PreH10 : (sum = 0)) (PreH11 : (ch = 0)) (PreH12 : (numlen = 0)) (PreH13 : (outlen = 0)) (PreH14 : (k = 0)) (PreH15 : (t = 0)) (PreH16 : (0 <= i)) (PreH17 : (i < lst_size_pre)) (PreH18 : (rows_well_formed_113 rows lst_size_pre )) (PreH19 : (odd_count_state_113 rows i output_rows0_2 )) (PreH20 : ((Zlength (output_rows0_2)) = i)) (PreH21 : ((Zlength (output_ptrs0_2)) = i)) (PreH22 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH23 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  (odd_count_rows_heap_113 output_ptrs0_2 output_rows0_2 )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
|--
  EX (output_rows0: (@list (@list Z))) ,
  “ (cur0 <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data0 <> 0) ” 
  &&  “ (numbuf <> 0) ” 
  &&  “ (tpl0 <> 0) ” 
  &&  “ (tpl0 = (LitMap (template_literal_113))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (0 <= numlen) ” 
  &&  “ (0 <= outlen) ” 
  &&  “ (0 <= k) ” 
  &&  “ (0 <= t) ” 
  &&  “ (retval = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (odd_count_state_113 rows i output_rows0 ) ” 
  &&  “ ((Zlength (output_rows0)) = i) ” 
  &&  “ ((Zlength (output_ptrs0_2)) = i) ” 
  &&  “ (0 = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (0))) ”
  &&  (odd_count_rows_heap_113 output_ptrs0_2 output_rows0 )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
).

Definition odd_count_entail_wit_4_1 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs0_2: (@list Z)) (output_rows0_2: (@list (@list Z))) (t: Z) (k: Z) (outlen: Z) (numlen: Z) (ch: Z) (sum: Z) (n: Z) (j: Z) (i: Z) (numbuf: Z) (out: Z) (tpl0: Z) (data0: Z) (cur0: Z) (PreH1 : (((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) % ( 2 ) ) = 1)) (PreH2 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) <= 57)) (PreH3 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) >= 48)) (PreH4 : (j < n)) (PreH5 : (cur0 <> 0)) (PreH6 : (out <> 0)) (PreH7 : (data0 <> 0)) (PreH8 : (numbuf <> 0)) (PreH9 : (tpl0 <> 0)) (PreH10 : (tpl0 = (LitMap (template_literal_113)))) (PreH11 : (0 <= i)) (PreH12 : (i < lst_size_pre)) (PreH13 : (0 <= j)) (PreH14 : (j <= n)) (PreH15 : (sum <= j)) (PreH16 : (0 <= ch)) (PreH17 : (0 <= numlen)) (PreH18 : (0 <= outlen)) (PreH19 : (0 <= k)) (PreH20 : (0 <= t)) (PreH21 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH22 : (rows_well_formed_113 rows lst_size_pre )) (PreH23 : (odd_count_state_113 rows i output_rows0_2 )) (PreH24 : ((Zlength (output_rows0_2)) = i)) (PreH25 : ((Zlength (output_ptrs0_2)) = i)) (PreH26 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) ,
  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  (store_string cur0 (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0_2 )
  **  (odd_count_rows_heap_113 output_ptrs0_2 output_rows0_2 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
|--
  EX (output_ptrs0: (@list Z))  (output_rows0: (@list (@list Z))) ,
  “ (cur0 <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data0 <> 0) ” 
  &&  “ (numbuf <> 0) ” 
  &&  “ (tpl0 <> 0) ” 
  &&  “ (tpl0 = (LitMap (template_literal_113))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= n) ” 
  &&  “ ((sum + 1 ) <= (j + 1 )) ” 
  &&  “ (0 <= (Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0)) ” 
  &&  “ (0 <= numlen) ” 
  &&  “ (0 <= outlen) ” 
  &&  “ (0 <= k) ” 
  &&  “ (0 <= t) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (odd_count_state_113 rows i output_rows0 ) ” 
  &&  “ ((Zlength (output_rows0)) = i) ” 
  &&  “ ((Zlength (output_ptrs0)) = i) ” 
  &&  “ ((sum + 1 ) = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) ((j + 1 )))) ”
  &&  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  (store_string cur0 (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
) \/
(
forall (lst_size_pre: Z) (rows: (@list (@list Z))) (output_ptrs0_2: (@list Z)) (output_rows0_2: (@list (@list Z))) (t: Z) (k: Z) (outlen: Z) (numlen: Z) (ch: Z) (sum: Z) (n: Z) (j: Z) (i: Z) (numbuf: Z) (out: Z) (tpl0: Z) (data0: Z) (cur0: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH2 : (((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) % ( 2 ) ) = 1)) (PreH3 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) <= 57)) (PreH4 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) >= 48)) (PreH5 : (j < n)) (PreH6 : (cur0 <> 0)) (PreH7 : (out <> 0)) (PreH8 : (data0 <> 0)) (PreH9 : (numbuf <> 0)) (PreH10 : (tpl0 <> 0)) (PreH11 : (tpl0 = (LitMap (template_literal_113)))) (PreH12 : (0 <= i)) (PreH13 : (i < lst_size_pre)) (PreH14 : (0 <= j)) (PreH15 : (j <= n)) (PreH16 : (sum <= j)) (PreH17 : (0 <= ch)) (PreH18 : (0 <= numlen)) (PreH19 : (0 <= outlen)) (PreH20 : (0 <= k)) (PreH21 : (0 <= t)) (PreH22 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH23 : (rows_well_formed_113 rows lst_size_pre )) (PreH24 : (odd_count_state_113 rows i output_rows0_2 )) (PreH25 : ((Zlength (output_rows0_2)) = i)) (PreH26 : ((Zlength (output_ptrs0_2)) = i)) (PreH27 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) ,
  (odd_count_rows_heap_113 output_ptrs0_2 output_rows0_2 )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
|--
  EX (output_rows0: (@list (@list Z))) ,
  “ (cur0 <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data0 <> 0) ” 
  &&  “ (numbuf <> 0) ” 
  &&  “ (tpl0 <> 0) ” 
  &&  “ (tpl0 = (LitMap (template_literal_113))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= n) ” 
  &&  “ ((sum + 1 ) <= (j + 1 )) ” 
  &&  “ (0 <= (Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0)) ” 
  &&  “ (0 <= numlen) ” 
  &&  “ (0 <= outlen) ” 
  &&  “ (0 <= k) ” 
  &&  “ (0 <= t) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (odd_count_state_113 rows i output_rows0 ) ” 
  &&  “ ((Zlength (output_rows0)) = i) ” 
  &&  “ ((Zlength (output_ptrs0_2)) = i) ” 
  &&  “ ((sum + 1 ) = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) ((j + 1 )))) ”
  &&  (odd_count_rows_heap_113 output_ptrs0_2 output_rows0 )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
).

Definition odd_count_entail_wit_4_2 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs0_2: (@list Z)) (output_rows0_2: (@list (@list Z))) (t: Z) (k: Z) (outlen: Z) (numlen: Z) (ch: Z) (sum: Z) (n: Z) (j: Z) (i: Z) (numbuf: Z) (out: Z) (tpl0: Z) (data0: Z) (cur0: Z) (PreH1 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) > 57)) (PreH2 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) >= 48)) (PreH3 : (j < n)) (PreH4 : (cur0 <> 0)) (PreH5 : (out <> 0)) (PreH6 : (data0 <> 0)) (PreH7 : (numbuf <> 0)) (PreH8 : (tpl0 <> 0)) (PreH9 : (tpl0 = (LitMap (template_literal_113)))) (PreH10 : (0 <= i)) (PreH11 : (i < lst_size_pre)) (PreH12 : (0 <= j)) (PreH13 : (j <= n)) (PreH14 : (sum <= j)) (PreH15 : (0 <= ch)) (PreH16 : (0 <= numlen)) (PreH17 : (0 <= outlen)) (PreH18 : (0 <= k)) (PreH19 : (0 <= t)) (PreH20 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH21 : (rows_well_formed_113 rows lst_size_pre )) (PreH22 : (odd_count_state_113 rows i output_rows0_2 )) (PreH23 : ((Zlength (output_rows0_2)) = i)) (PreH24 : ((Zlength (output_ptrs0_2)) = i)) (PreH25 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) ,
  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  (store_string cur0 (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0_2 )
  **  (odd_count_rows_heap_113 output_ptrs0_2 output_rows0_2 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
|--
  EX (output_ptrs0: (@list Z))  (output_rows0: (@list (@list Z))) ,
  “ (cur0 <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data0 <> 0) ” 
  &&  “ (numbuf <> 0) ” 
  &&  “ (tpl0 <> 0) ” 
  &&  “ (tpl0 = (LitMap (template_literal_113))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= n) ” 
  &&  “ (sum <= (j + 1 )) ” 
  &&  “ (0 <= (Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0)) ” 
  &&  “ (0 <= numlen) ” 
  &&  “ (0 <= outlen) ” 
  &&  “ (0 <= k) ” 
  &&  “ (0 <= t) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (odd_count_state_113 rows i output_rows0 ) ” 
  &&  “ ((Zlength (output_rows0)) = i) ” 
  &&  “ ((Zlength (output_ptrs0)) = i) ” 
  &&  “ (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) ((j + 1 )))) ”
  &&  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  (store_string cur0 (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
) \/
(
forall (lst_size_pre: Z) (rows: (@list (@list Z))) (output_ptrs0_2: (@list Z)) (output_rows0_2: (@list (@list Z))) (t: Z) (k: Z) (outlen: Z) (numlen: Z) (ch: Z) (sum: Z) (n: Z) (j: Z) (i: Z) (numbuf: Z) (out: Z) (tpl0: Z) (data0: Z) (cur0: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH2 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) > 57)) (PreH3 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) >= 48)) (PreH4 : (j < n)) (PreH5 : (cur0 <> 0)) (PreH6 : (out <> 0)) (PreH7 : (data0 <> 0)) (PreH8 : (numbuf <> 0)) (PreH9 : (tpl0 <> 0)) (PreH10 : (tpl0 = (LitMap (template_literal_113)))) (PreH11 : (0 <= i)) (PreH12 : (i < lst_size_pre)) (PreH13 : (0 <= j)) (PreH14 : (j <= n)) (PreH15 : (sum <= j)) (PreH16 : (0 <= ch)) (PreH17 : (0 <= numlen)) (PreH18 : (0 <= outlen)) (PreH19 : (0 <= k)) (PreH20 : (0 <= t)) (PreH21 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH22 : (rows_well_formed_113 rows lst_size_pre )) (PreH23 : (odd_count_state_113 rows i output_rows0_2 )) (PreH24 : ((Zlength (output_rows0_2)) = i)) (PreH25 : ((Zlength (output_ptrs0_2)) = i)) (PreH26 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) ,
  (odd_count_rows_heap_113 output_ptrs0_2 output_rows0_2 )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
|--
  EX (output_rows0: (@list (@list Z))) ,
  “ (cur0 <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data0 <> 0) ” 
  &&  “ (numbuf <> 0) ” 
  &&  “ (tpl0 <> 0) ” 
  &&  “ (tpl0 = (LitMap (template_literal_113))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= n) ” 
  &&  “ (sum <= (j + 1 )) ” 
  &&  “ (0 <= (Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0)) ” 
  &&  “ (0 <= numlen) ” 
  &&  “ (0 <= outlen) ” 
  &&  “ (0 <= k) ” 
  &&  “ (0 <= t) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (odd_count_state_113 rows i output_rows0 ) ” 
  &&  “ ((Zlength (output_rows0)) = i) ” 
  &&  “ ((Zlength (output_ptrs0_2)) = i) ” 
  &&  “ (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) ((j + 1 )))) ”
  &&  (odd_count_rows_heap_113 output_ptrs0_2 output_rows0 )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
).

Definition odd_count_entail_wit_4_3 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs0_2: (@list Z)) (output_rows0_2: (@list (@list Z))) (t: Z) (k: Z) (outlen: Z) (numlen: Z) (ch: Z) (sum: Z) (n: Z) (j: Z) (i: Z) (numbuf: Z) (out: Z) (tpl0: Z) (data0: Z) (cur0: Z) (PreH1 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) < 48)) (PreH2 : (j < n)) (PreH3 : (cur0 <> 0)) (PreH4 : (out <> 0)) (PreH5 : (data0 <> 0)) (PreH6 : (numbuf <> 0)) (PreH7 : (tpl0 <> 0)) (PreH8 : (tpl0 = (LitMap (template_literal_113)))) (PreH9 : (0 <= i)) (PreH10 : (i < lst_size_pre)) (PreH11 : (0 <= j)) (PreH12 : (j <= n)) (PreH13 : (sum <= j)) (PreH14 : (0 <= ch)) (PreH15 : (0 <= numlen)) (PreH16 : (0 <= outlen)) (PreH17 : (0 <= k)) (PreH18 : (0 <= t)) (PreH19 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH20 : (rows_well_formed_113 rows lst_size_pre )) (PreH21 : (odd_count_state_113 rows i output_rows0_2 )) (PreH22 : ((Zlength (output_rows0_2)) = i)) (PreH23 : ((Zlength (output_ptrs0_2)) = i)) (PreH24 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) ,
  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  (store_string cur0 (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0_2 )
  **  (odd_count_rows_heap_113 output_ptrs0_2 output_rows0_2 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
|--
  EX (output_ptrs0: (@list Z))  (output_rows0: (@list (@list Z))) ,
  “ (cur0 <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data0 <> 0) ” 
  &&  “ (numbuf <> 0) ” 
  &&  “ (tpl0 <> 0) ” 
  &&  “ (tpl0 = (LitMap (template_literal_113))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= n) ” 
  &&  “ (sum <= (j + 1 )) ” 
  &&  “ (0 <= (Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0)) ” 
  &&  “ (0 <= numlen) ” 
  &&  “ (0 <= outlen) ” 
  &&  “ (0 <= k) ” 
  &&  “ (0 <= t) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (odd_count_state_113 rows i output_rows0 ) ” 
  &&  “ ((Zlength (output_rows0)) = i) ” 
  &&  “ ((Zlength (output_ptrs0)) = i) ” 
  &&  “ (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) ((j + 1 )))) ”
  &&  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  (store_string cur0 (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
) \/
(
forall (lst_size_pre: Z) (rows: (@list (@list Z))) (output_ptrs0_2: (@list Z)) (output_rows0_2: (@list (@list Z))) (t: Z) (k: Z) (outlen: Z) (numlen: Z) (ch: Z) (sum: Z) (n: Z) (j: Z) (i: Z) (numbuf: Z) (out: Z) (tpl0: Z) (data0: Z) (cur0: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH2 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) < 48)) (PreH3 : (j < n)) (PreH4 : (cur0 <> 0)) (PreH5 : (out <> 0)) (PreH6 : (data0 <> 0)) (PreH7 : (numbuf <> 0)) (PreH8 : (tpl0 <> 0)) (PreH9 : (tpl0 = (LitMap (template_literal_113)))) (PreH10 : (0 <= i)) (PreH11 : (i < lst_size_pre)) (PreH12 : (0 <= j)) (PreH13 : (j <= n)) (PreH14 : (sum <= j)) (PreH15 : (0 <= ch)) (PreH16 : (0 <= numlen)) (PreH17 : (0 <= outlen)) (PreH18 : (0 <= k)) (PreH19 : (0 <= t)) (PreH20 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH21 : (rows_well_formed_113 rows lst_size_pre )) (PreH22 : (odd_count_state_113 rows i output_rows0_2 )) (PreH23 : ((Zlength (output_rows0_2)) = i)) (PreH24 : ((Zlength (output_ptrs0_2)) = i)) (PreH25 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) ,
  (odd_count_rows_heap_113 output_ptrs0_2 output_rows0_2 )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
|--
  EX (output_rows0: (@list (@list Z))) ,
  “ (cur0 <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data0 <> 0) ” 
  &&  “ (numbuf <> 0) ” 
  &&  “ (tpl0 <> 0) ” 
  &&  “ (tpl0 = (LitMap (template_literal_113))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= n) ” 
  &&  “ (sum <= (j + 1 )) ” 
  &&  “ (0 <= (Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0)) ” 
  &&  “ (0 <= numlen) ” 
  &&  “ (0 <= outlen) ” 
  &&  “ (0 <= k) ” 
  &&  “ (0 <= t) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (odd_count_state_113 rows i output_rows0 ) ” 
  &&  “ ((Zlength (output_rows0)) = i) ” 
  &&  “ ((Zlength (output_ptrs0_2)) = i) ” 
  &&  “ (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) ((j + 1 )))) ”
  &&  (odd_count_rows_heap_113 output_ptrs0_2 output_rows0 )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
).

Definition odd_count_entail_wit_4_4 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs0_2: (@list Z)) (output_rows0_2: (@list (@list Z))) (t: Z) (k: Z) (outlen: Z) (numlen: Z) (ch: Z) (sum: Z) (n: Z) (j: Z) (i: Z) (numbuf: Z) (out: Z) (tpl0: Z) (data0: Z) (cur0: Z) (PreH1 : (((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) % ( 2 ) ) <> 1)) (PreH2 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) <= 57)) (PreH3 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) >= 48)) (PreH4 : (j < n)) (PreH5 : (cur0 <> 0)) (PreH6 : (out <> 0)) (PreH7 : (data0 <> 0)) (PreH8 : (numbuf <> 0)) (PreH9 : (tpl0 <> 0)) (PreH10 : (tpl0 = (LitMap (template_literal_113)))) (PreH11 : (0 <= i)) (PreH12 : (i < lst_size_pre)) (PreH13 : (0 <= j)) (PreH14 : (j <= n)) (PreH15 : (sum <= j)) (PreH16 : (0 <= ch)) (PreH17 : (0 <= numlen)) (PreH18 : (0 <= outlen)) (PreH19 : (0 <= k)) (PreH20 : (0 <= t)) (PreH21 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH22 : (rows_well_formed_113 rows lst_size_pre )) (PreH23 : (odd_count_state_113 rows i output_rows0_2 )) (PreH24 : ((Zlength (output_rows0_2)) = i)) (PreH25 : ((Zlength (output_ptrs0_2)) = i)) (PreH26 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) ,
  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  (store_string cur0 (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0_2 )
  **  (odd_count_rows_heap_113 output_ptrs0_2 output_rows0_2 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
|--
  EX (output_ptrs0: (@list Z))  (output_rows0: (@list (@list Z))) ,
  “ (cur0 <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data0 <> 0) ” 
  &&  “ (numbuf <> 0) ” 
  &&  “ (tpl0 <> 0) ” 
  &&  “ (tpl0 = (LitMap (template_literal_113))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= n) ” 
  &&  “ (sum <= (j + 1 )) ” 
  &&  “ (0 <= (Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0)) ” 
  &&  “ (0 <= numlen) ” 
  &&  “ (0 <= outlen) ” 
  &&  “ (0 <= k) ” 
  &&  “ (0 <= t) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (odd_count_state_113 rows i output_rows0 ) ” 
  &&  “ ((Zlength (output_rows0)) = i) ” 
  &&  “ ((Zlength (output_ptrs0)) = i) ” 
  &&  “ (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) ((j + 1 )))) ”
  &&  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  (store_string cur0 (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
) \/
(
forall (lst_size_pre: Z) (rows: (@list (@list Z))) (output_ptrs0_2: (@list Z)) (output_rows0_2: (@list (@list Z))) (t: Z) (k: Z) (outlen: Z) (numlen: Z) (ch: Z) (sum: Z) (n: Z) (j: Z) (i: Z) (numbuf: Z) (out: Z) (tpl0: Z) (data0: Z) (cur0: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH2 : (((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) % ( 2 ) ) <> 1)) (PreH3 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) <= 57)) (PreH4 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) >= 48)) (PreH5 : (j < n)) (PreH6 : (cur0 <> 0)) (PreH7 : (out <> 0)) (PreH8 : (data0 <> 0)) (PreH9 : (numbuf <> 0)) (PreH10 : (tpl0 <> 0)) (PreH11 : (tpl0 = (LitMap (template_literal_113)))) (PreH12 : (0 <= i)) (PreH13 : (i < lst_size_pre)) (PreH14 : (0 <= j)) (PreH15 : (j <= n)) (PreH16 : (sum <= j)) (PreH17 : (0 <= ch)) (PreH18 : (0 <= numlen)) (PreH19 : (0 <= outlen)) (PreH20 : (0 <= k)) (PreH21 : (0 <= t)) (PreH22 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH23 : (rows_well_formed_113 rows lst_size_pre )) (PreH24 : (odd_count_state_113 rows i output_rows0_2 )) (PreH25 : ((Zlength (output_rows0_2)) = i)) (PreH26 : ((Zlength (output_ptrs0_2)) = i)) (PreH27 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) ,
  (odd_count_rows_heap_113 output_ptrs0_2 output_rows0_2 )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
|--
  EX (output_rows0: (@list (@list Z))) ,
  “ (cur0 <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data0 <> 0) ” 
  &&  “ (numbuf <> 0) ” 
  &&  “ (tpl0 <> 0) ” 
  &&  “ (tpl0 = (LitMap (template_literal_113))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= n) ” 
  &&  “ (sum <= (j + 1 )) ” 
  &&  “ (0 <= (Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0)) ” 
  &&  “ (0 <= numlen) ” 
  &&  “ (0 <= outlen) ” 
  &&  “ (0 <= k) ” 
  &&  “ (0 <= t) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (odd_count_state_113 rows i output_rows0 ) ” 
  &&  “ ((Zlength (output_rows0)) = i) ” 
  &&  “ ((Zlength (output_ptrs0_2)) = i) ” 
  &&  “ (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) ((j + 1 )))) ”
  &&  (odd_count_rows_heap_113 output_ptrs0_2 output_rows0 )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
).

Definition odd_count_entail_wit_5 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs0_2: (@list Z)) (output_rows0_2: (@list (@list Z))) (t: Z) (k: Z) (outlen: Z) (numlen: Z) (ch: Z) (sum: Z) (n: Z) (j: Z) (i: Z) (numbuf: Z) (out: Z) (tpl0: Z) (data0: Z) (cur0: Z) (PreH1 : (j >= n)) (PreH2 : (cur0 <> 0)) (PreH3 : (out <> 0)) (PreH4 : (data0 <> 0)) (PreH5 : (numbuf <> 0)) (PreH6 : (tpl0 <> 0)) (PreH7 : (tpl0 = (LitMap (template_literal_113)))) (PreH8 : (0 <= i)) (PreH9 : (i < lst_size_pre)) (PreH10 : (0 <= j)) (PreH11 : (j <= n)) (PreH12 : (sum <= j)) (PreH13 : (0 <= ch)) (PreH14 : (0 <= numlen)) (PreH15 : (0 <= outlen)) (PreH16 : (0 <= k)) (PreH17 : (0 <= t)) (PreH18 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH19 : (rows_well_formed_113 rows lst_size_pre )) (PreH20 : (odd_count_state_113 rows i output_rows0_2 )) (PreH21 : ((Zlength (output_rows0_2)) = i)) (PreH22 : ((Zlength (output_ptrs0_2)) = i)) (PreH23 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) ,
  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  (store_string cur0 (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0_2 )
  **  (odd_count_rows_heap_113 output_ptrs0_2 output_rows0_2 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
|--
  EX (output_ptrs0: (@list Z))  (output_rows0: (@list (@list Z))) ,
  “ (cur0 <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data0 <> 0) ” 
  &&  “ (numbuf <> 0) ” 
  &&  “ (tpl0 <> 0) ” 
  &&  “ (tpl0 = (LitMap (template_literal_113))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (numlen = 0) ” 
  &&  “ (outlen = 0) ” 
  &&  “ (k = 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (odd_count_state_113 rows i output_rows0 ) ” 
  &&  “ ((Zlength (output_rows0)) = i) ” 
  &&  “ ((Zlength (output_ptrs0)) = i) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (((Zlength ((decimal_digits_113 (sum)))) + 1 ) < 32) ”
  &&  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  (store_string cur0 (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
) \/
(
forall (lst_size_pre: Z) (rows: (@list (@list Z))) (output_ptrs0_2: (@list Z)) (output_rows0_2: (@list (@list Z))) (t: Z) (k: Z) (outlen: Z) (numlen: Z) (ch: Z) (sum: Z) (n: Z) (j: Z) (i: Z) (numbuf: Z) (out: Z) (tpl0: Z) (data0: Z) (cur0: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH2 : (j >= n)) (PreH3 : (cur0 <> 0)) (PreH4 : (out <> 0)) (PreH5 : (data0 <> 0)) (PreH6 : (numbuf <> 0)) (PreH7 : (tpl0 <> 0)) (PreH8 : (tpl0 = (LitMap (template_literal_113)))) (PreH9 : (0 <= i)) (PreH10 : (i < lst_size_pre)) (PreH11 : (0 <= j)) (PreH12 : (j <= n)) (PreH13 : (sum <= j)) (PreH14 : (0 <= ch)) (PreH15 : (0 <= numlen)) (PreH16 : (0 <= outlen)) (PreH17 : (0 <= k)) (PreH18 : (0 <= t)) (PreH19 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH20 : (rows_well_formed_113 rows lst_size_pre )) (PreH21 : (odd_count_state_113 rows i output_rows0_2 )) (PreH22 : ((Zlength (output_rows0_2)) = i)) (PreH23 : ((Zlength (output_ptrs0_2)) = i)) (PreH24 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) ,
  (odd_count_rows_heap_113 output_ptrs0_2 output_rows0_2 )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
|--
  EX (output_rows0: (@list (@list Z))) ,
  “ (cur0 <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data0 <> 0) ” 
  &&  “ (numbuf <> 0) ” 
  &&  “ (tpl0 <> 0) ” 
  &&  “ (tpl0 = (LitMap (template_literal_113))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (numlen = 0) ” 
  &&  “ (outlen = 0) ” 
  &&  “ (k = 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (odd_count_state_113 rows i output_rows0 ) ” 
  &&  “ ((Zlength (output_rows0)) = i) ” 
  &&  “ ((Zlength (output_ptrs0_2)) = i) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (((Zlength ((decimal_digits_113 (sum)))) + 1 ) < 32) ”
  &&  (odd_count_rows_heap_113 output_ptrs0_2 output_rows0 )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
).

Definition odd_count_entail_wit_6 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (cur0: Z) (data0: Z) (output_rows0_2: (@list (@list Z))) (output_ptrs0_2: (@list Z)) (tpl0: Z) (out: Z) (numbuf: Z) (i: Z) (ch: Z) (numlen: Z) (outlen: Z) (k: Z) (t: Z) (n: Z) (sum: Z) (retval: Z) (PreH1 : (retval = (Zlength ((decimal_digits_113 (sum)))))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (cur0 <> 0)) (PreH4 : (out <> 0)) (PreH5 : (data0 <> 0)) (PreH6 : (numbuf <> 0)) (PreH7 : (tpl0 <> 0)) (PreH8 : (tpl0 = (LitMap (template_literal_113)))) (PreH9 : (0 <= i)) (PreH10 : (i < lst_size_pre)) (PreH11 : (0 <= ch)) (PreH12 : (numlen = 0)) (PreH13 : (outlen = 0)) (PreH14 : (k = 0)) (PreH15 : (t = 0)) (PreH16 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH17 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH18 : (rows_well_formed_113 rows lst_size_pre )) (PreH19 : (odd_count_state_113 rows i output_rows0_2 )) (PreH20 : ((Zlength (output_rows0_2)) = i)) (PreH21 : ((Zlength (output_ptrs0_2)) = i)) (PreH22 : (0 <= sum)) (PreH23 : (((Zlength ((decimal_digits_113 (sum)))) + 1 ) < 32)) ,
  (CharArray.full numbuf retval (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full cur0 ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0_2 )
  **  (odd_count_rows_heap_113 output_ptrs0_2 output_rows0_2 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (GlobalStrings LitMap )
|--
  EX (output_ptrs0: (@list Z))  (output_rows0: (@list (@list Z)))  (digits0: (@list Z)) ,
  “ (cur0 <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data0 <> 0) ” 
  &&  “ (numbuf <> 0) ” 
  &&  “ (tpl0 <> 0) ” 
  &&  “ (tpl0 = (LitMap (template_literal_113))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (0 <= outlen) ” 
  &&  “ (0 <= k) ” 
  &&  “ (0 <= t) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (digits0 = (decimal_digits_113 (sum))) ” 
  &&  “ (retval = (Zlength (digits0))) ” 
  &&  “ (((Zlength ((decimal_digits_113 (sum)))) + 1 ) < 32) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (odd_count_state_113 rows i output_rows0 ) ” 
  &&  “ ((Zlength (output_rows0)) = i) ” 
  &&  “ ((Zlength (output_ptrs0)) = i) ”
  &&  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  (store_string cur0 (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.full numbuf retval digits0 )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (GlobalStrings LitMap )
) \/
(
forall (lst_size_pre: Z) (rows: (@list (@list Z))) (cur0: Z) (data0: Z) (output_rows0_2: (@list (@list Z))) (output_ptrs0_2: (@list Z)) (tpl0: Z) (out: Z) (numbuf: Z) (i: Z) (ch: Z) (numlen: Z) (outlen: Z) (k: Z) (t: Z) (n: Z) (sum: Z) (retval: Z) (PreH1 : (retval = (Zlength ((decimal_digits_113 (sum)))))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (cur0 <> 0)) (PreH4 : (out <> 0)) (PreH5 : (data0 <> 0)) (PreH6 : (numbuf <> 0)) (PreH7 : (tpl0 <> 0)) (PreH8 : (tpl0 = (LitMap (template_literal_113)))) (PreH9 : (0 <= i)) (PreH10 : (i < lst_size_pre)) (PreH11 : (0 <= ch)) (PreH12 : (numlen = 0)) (PreH13 : (outlen = 0)) (PreH14 : (k = 0)) (PreH15 : (t = 0)) (PreH16 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH17 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH18 : (rows_well_formed_113 rows lst_size_pre )) (PreH19 : (odd_count_state_113 rows i output_rows0_2 )) (PreH20 : ((Zlength (output_rows0_2)) = i)) (PreH21 : ((Zlength (output_ptrs0_2)) = i)) (PreH22 : (0 <= sum)) (PreH23 : (((Zlength ((decimal_digits_113 (sum)))) + 1 ) < 32)) ,
  (odd_count_rows_heap_113 output_ptrs0_2 output_rows0_2 )
  **  (GlobalStrings LitMap )
|--
  EX (output_rows0: (@list (@list Z))) ,
  “ (cur0 <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data0 <> 0) ” 
  &&  “ (numbuf <> 0) ” 
  &&  “ (tpl0 <> 0) ” 
  &&  “ (tpl0 = (LitMap (template_literal_113))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (0 <= outlen) ” 
  &&  “ (0 <= k) ” 
  &&  “ (0 <= t) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (retval = (Zlength ((decimal_digits_113 (sum))))) ” 
  &&  “ (((Zlength ((decimal_digits_113 (sum)))) + 1 ) < 32) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (odd_count_state_113 rows i output_rows0 ) ” 
  &&  “ ((Zlength (output_rows0)) = i) ” 
  &&  “ ((Zlength (output_ptrs0_2)) = i) ”
  &&  (odd_count_rows_heap_113 output_ptrs0_2 output_rows0 )
  **  (GlobalStrings LitMap )
).

Definition odd_count_entail_wit_7 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (cur0: Z) (data0: Z) (output_rows0_2: (@list (@list Z))) (output_ptrs0_2: (@list Z)) (tpl0: Z) (digits0_2: (@list Z)) (out: Z) (numbuf: Z) (i: Z) (ch: Z) (numlen: Z) (outlen: Z) (k: Z) (t: Z) (n: Z) (sum: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (0 <= 1)) (PreH4 : (cur0 <> 0)) (PreH5 : (out <> 0)) (PreH6 : (data0 <> 0)) (PreH7 : (numbuf <> 0)) (PreH8 : (tpl0 <> 0)) (PreH9 : (tpl0 = (LitMap (template_literal_113)))) (PreH10 : (0 <= i)) (PreH11 : (i < lst_size_pre)) (PreH12 : (0 <= ch)) (PreH13 : (0 <= numlen)) (PreH14 : (0 <= outlen)) (PreH15 : (0 <= k)) (PreH16 : (0 <= t)) (PreH17 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH18 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH19 : (digits0_2 = (decimal_digits_113 (sum)))) (PreH20 : (numlen = (Zlength (digits0_2)))) (PreH21 : (((Zlength ((decimal_digits_113 (sum)))) + 1 ) < 32)) (PreH22 : (rows_well_formed_113 rows lst_size_pre )) (PreH23 : (odd_count_state_113 rows i output_rows0_2 )) (PreH24 : ((Zlength (output_rows0_2)) = i)) (PreH25 : ((Zlength (output_ptrs0_2)) = i)) ,
  (CharArray.undef_full retval ((56 + (4 * (numlen - 1 ) ) ) + 1 ) )
  **  (CharArray.full cur0 ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0_2 )
  **  (odd_count_rows_heap_113 output_ptrs0_2 output_rows0_2 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.full numbuf numlen digits0_2 )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (GlobalStrings LitMap )
|--
  EX (output_ptrs0: (@list Z))  (output_rows0: (@list (@list Z)))  (digits0: (@list Z)) ,
  “ (cur0 <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data0 <> 0) ” 
  &&  “ (numbuf <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (tpl0 <> 0) ” 
  &&  “ (tpl0 = (LitMap (template_literal_113))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (0 <= numlen) ” 
  &&  “ (1 <= numlen) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (digits0 = (decimal_digits_113 (sum))) ” 
  &&  “ (numlen = (Zlength (digits0))) ” 
  &&  “ ((56 + (4 * (numlen - 1 ) ) ) = (56 + (4 * (numlen - 1 ) ) )) ” 
  &&  “ ((Zlength ((replace_i_payload_113 (template_payload_113) (digits0)))) = (56 + (4 * (numlen - 1 ) ) )) ” 
  &&  “ (((56 + (4 * (numlen - 1 ) ) ) + 1 ) < INT_MAX) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (odd_count_state_113 rows i output_rows0 ) ” 
  &&  “ ((Zlength (output_rows0)) = i) ” 
  &&  “ ((Zlength (output_ptrs0)) = i) ”
  &&  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  (store_string cur0 (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.full numbuf numlen digits0 )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.undef_full retval ((56 + (4 * (numlen - 1 ) ) ) + 1 ) )
  **  (GlobalStrings LitMap )
) \/
(
forall (lst_size_pre: Z) (rows: (@list (@list Z))) (cur0: Z) (data0: Z) (output_rows0_2: (@list (@list Z))) (output_ptrs0_2: (@list Z)) (tpl0: Z) (digits0_2: (@list Z)) (out: Z) (numbuf: Z) (i: Z) (ch: Z) (numlen: Z) (outlen: Z) (k: Z) (t: Z) (n: Z) (sum: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (0 <= 1)) (PreH4 : (cur0 <> 0)) (PreH5 : (out <> 0)) (PreH6 : (data0 <> 0)) (PreH7 : (numbuf <> 0)) (PreH8 : (tpl0 <> 0)) (PreH9 : (tpl0 = (LitMap (template_literal_113)))) (PreH10 : (0 <= i)) (PreH11 : (i < lst_size_pre)) (PreH12 : (0 <= ch)) (PreH13 : (0 <= numlen)) (PreH14 : (0 <= outlen)) (PreH15 : (0 <= k)) (PreH16 : (0 <= t)) (PreH17 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH18 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH19 : (digits0_2 = (decimal_digits_113 (sum)))) (PreH20 : (numlen = (Zlength (digits0_2)))) (PreH21 : (((Zlength ((decimal_digits_113 (sum)))) + 1 ) < 32)) (PreH22 : (rows_well_formed_113 rows lst_size_pre )) (PreH23 : (odd_count_state_113 rows i output_rows0_2 )) (PreH24 : ((Zlength (output_rows0_2)) = i)) (PreH25 : ((Zlength (output_ptrs0_2)) = i)) ,
  (CharArray.undef_full retval ((56 + (4 * (numlen - 1 ) ) ) + 1 ) )
  **  (odd_count_rows_heap_113 output_ptrs0_2 output_rows0_2 )
  **  (GlobalStrings LitMap )
|--
  EX (output_rows0: (@list (@list Z))) ,
  “ (digits0_2 = (decimal_digits_113 (sum))) ” 
  &&  “ (cur0 <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data0 <> 0) ” 
  &&  “ (numbuf <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (tpl0 <> 0) ” 
  &&  “ (tpl0 = (LitMap (template_literal_113))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (0 <= numlen) ” 
  &&  “ (1 <= numlen) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (numlen = (Zlength ((decimal_digits_113 (sum))))) ” 
  &&  “ ((Zlength ((replace_i_payload_113 (template_payload_113) ((decimal_digits_113 (sum)))))) = (56 + (4 * (numlen - 1 ) ) )) ” 
  &&  “ (((56 + (4 * (numlen - 1 ) ) ) + 1 ) < INT_MAX) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (odd_count_state_113 rows i output_rows0 ) ” 
  &&  “ ((Zlength (output_rows0)) = i) ” 
  &&  “ ((Zlength (output_ptrs0_2)) = i) ”
  &&  (odd_count_rows_heap_113 output_ptrs0_2 output_rows0 )
  **  (CharArray.undef_full retval ((56 + (4 * (numlen - 1 ) ) ) + 1 ) )
  **  (GlobalStrings LitMap )
).

Definition odd_count_entail_wit_8 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (cur0: Z) (data0: Z) (output_rows0_2: (@list (@list Z))) (output_ptrs0_2: (@list Z)) (digits0_2: (@list Z)) (tpl0: Z) (out: Z) (numbuf: Z) (row_out: Z) (i: Z) (ch: Z) (numlen: Z) (n: Z) (sum: Z) (outlen: Z) (k: Z) (t: Z) (PreH1 : (cur0 <> 0)) (PreH2 : (out <> 0)) (PreH3 : (data0 <> 0)) (PreH4 : (numbuf <> 0)) (PreH5 : (row_out <> 0)) (PreH6 : (tpl0 <> 0)) (PreH7 : (tpl0 = (LitMap (template_literal_113)))) (PreH8 : (0 <= i)) (PreH9 : (i < lst_size_pre)) (PreH10 : (0 <= ch)) (PreH11 : (0 <= numlen)) (PreH12 : (1 <= numlen)) (PreH13 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH14 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH15 : (digits0_2 = (decimal_digits_113 (sum)))) (PreH16 : (numlen = (Zlength (digits0_2)))) (PreH17 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH18 : ((Zlength ((replace_i_payload_113 (template_payload_113) (digits0_2)))) = outlen)) (PreH19 : ((outlen + 1 ) < INT_MAX)) (PreH20 : (k = 0)) (PreH21 : (t = 0)) (PreH22 : (rows_well_formed_113 rows lst_size_pre )) (PreH23 : (odd_count_state_113 rows i output_rows0_2 )) (PreH24 : ((Zlength (output_rows0_2)) = i)) (PreH25 : ((Zlength (output_ptrs0_2)) = i)) ,
  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  (store_string cur0 (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0_2 )
  **  (odd_count_rows_heap_113 output_ptrs0_2 output_rows0_2 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.full numbuf numlen digits0_2 )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.undef_full row_out (outlen + 1 ) )
  **  (GlobalStrings LitMap )
|--
  EX (output_ptrs0: (@list Z))  (output_rows0: (@list (@list Z)))  (out_l0: (@list Z))  (digits0: (@list Z)) ,
  “ (cur0 <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data0 <> 0) ” 
  &&  “ (numbuf <> 0) ” 
  &&  “ (row_out <> 0) ” 
  &&  “ (tpl0 <> 0) ” 
  &&  “ (tpl0 = (LitMap (template_literal_113))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (0 <= numlen) ” 
  &&  “ (1 <= numlen) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (digits0 = (decimal_digits_113 (sum))) ” 
  &&  “ (numlen = (Zlength (digits0))) ” 
  &&  “ (outlen = (56 + (4 * (numlen - 1 ) ) )) ” 
  &&  “ ((Zlength ((replace_i_payload_113 (template_payload_113) (digits0)))) = outlen) ” 
  &&  “ (0 <= t) ” 
  &&  “ (t <= template_len_113) ” 
  &&  “ (0 <= k) ” 
  &&  “ ((k + numlen ) <= (outlen + 1 )) ” 
  &&  “ ((outlen + 1 ) < INT_MAX) ” 
  &&  “ (template_fill_state_113 t digits0 k out_l0 ) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (odd_count_state_113 rows i output_rows0 ) ” 
  &&  “ ((Zlength (output_rows0)) = i) ” 
  &&  “ ((Zlength (output_ptrs0)) = i) ”
  &&  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  (store_string cur0 (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.full numbuf numlen digits0 )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full row_out k out_l0 )
  **  (CharArray.undef_seg row_out k (outlen + 1 ) )
  **  (store_stringLit tpl0 template_literal_113 )
  **  (GlobalStrings LitMap )
) \/
(
forall (lst_size_pre: Z) (rows: (@list (@list Z))) (cur0: Z) (data0: Z) (output_rows0_2: (@list (@list Z))) (output_ptrs0_2: (@list Z)) (digits0_2: (@list Z)) (tpl0: Z) (out: Z) (numbuf: Z) (row_out: Z) (i: Z) (ch: Z) (numlen: Z) (n: Z) (sum: Z) (outlen: Z) (k: Z) (t: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH2 : (cur0 <> 0)) (PreH3 : (out <> 0)) (PreH4 : (data0 <> 0)) (PreH5 : (numbuf <> 0)) (PreH6 : (row_out <> 0)) (PreH7 : (tpl0 <> 0)) (PreH8 : (tpl0 = (LitMap (template_literal_113)))) (PreH9 : (0 <= i)) (PreH10 : (i < lst_size_pre)) (PreH11 : (0 <= ch)) (PreH12 : (0 <= numlen)) (PreH13 : (1 <= numlen)) (PreH14 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH15 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH16 : (digits0_2 = (decimal_digits_113 (sum)))) (PreH17 : (numlen = (Zlength (digits0_2)))) (PreH18 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH19 : ((Zlength ((replace_i_payload_113 (template_payload_113) (digits0_2)))) = outlen)) (PreH20 : ((outlen + 1 ) < INT_MAX)) (PreH21 : (k = 0)) (PreH22 : (t = 0)) (PreH23 : (rows_well_formed_113 rows lst_size_pre )) (PreH24 : (odd_count_state_113 rows i output_rows0_2 )) (PreH25 : ((Zlength (output_rows0_2)) = i)) (PreH26 : ((Zlength (output_ptrs0_2)) = i)) ,
  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
  **  (odd_count_rows_heap_113 output_ptrs0_2 output_rows0_2 )
  **  (CharArray.undef_full row_out (outlen + 1 ) )
|--
  EX (output_rows0: (@list (@list Z))) ,
  “ (digits0_2 = (decimal_digits_113 (sum))) ” 
  &&  “ (cur0 <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data0 <> 0) ” 
  &&  “ (numbuf <> 0) ” 
  &&  “ (row_out <> 0) ” 
  &&  “ (tpl0 <> 0) ” 
  &&  “ (tpl0 = (LitMap (template_literal_113))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (0 <= numlen) ” 
  &&  “ (1 <= numlen) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (numlen = (Zlength ((decimal_digits_113 (sum))))) ” 
  &&  “ (outlen = (56 + (4 * (numlen - 1 ) ) )) ” 
  &&  “ ((Zlength ((replace_i_payload_113 (template_payload_113) ((decimal_digits_113 (sum)))))) = outlen) ” 
  &&  “ (0 <= t) ” 
  &&  “ (t <= template_len_113) ” 
  &&  “ (0 <= k) ” 
  &&  “ ((k + numlen ) <= (outlen + 1 )) ” 
  &&  “ ((outlen + 1 ) < INT_MAX) ” 
  &&  “ (template_fill_state_113 t (decimal_digits_113 (sum)) k (@nil Z) ) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (odd_count_state_113 rows i output_rows0 ) ” 
  &&  “ ((Zlength (output_rows0)) = i) ” 
  &&  “ ((Zlength (output_ptrs0_2)) = i) ”
  &&  (CharArray.undef_full row_out (outlen + 1 ) )
  **  (odd_count_rows_heap_113 output_ptrs0_2 output_rows0 )
  **  (GlobalStrings LitMap )
).

Definition odd_count_entail_wit_9 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs0_2: (@list Z)) (output_rows0_2: (@list (@list Z))) (out_l0_2: (@list Z)) (k: Z) (t: Z) (outlen: Z) (digits0_2: (@list Z)) (sum: Z) (n: Z) (numlen: Z) (ch: Z) (i: Z) (row_out: Z) (numbuf: Z) (out: Z) (tpl0: Z) (data0: Z) (cur0: Z) (PreH1 : ((Znth t (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0) = 105)) (PreH2 : (t < 56)) (PreH3 : (cur0 <> 0)) (PreH4 : (out <> 0)) (PreH5 : (data0 <> 0)) (PreH6 : (numbuf <> 0)) (PreH7 : (row_out <> 0)) (PreH8 : (tpl0 <> 0)) (PreH9 : (tpl0 = (LitMap (template_literal_113)))) (PreH10 : (0 <= i)) (PreH11 : (i < lst_size_pre)) (PreH12 : (0 <= ch)) (PreH13 : (0 <= numlen)) (PreH14 : (1 <= numlen)) (PreH15 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH16 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH17 : (digits0_2 = (decimal_digits_113 (sum)))) (PreH18 : (numlen = (Zlength (digits0_2)))) (PreH19 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH20 : ((Zlength ((replace_i_payload_113 (template_payload_113) (digits0_2)))) = outlen)) (PreH21 : (0 <= t)) (PreH22 : (t <= template_len_113)) (PreH23 : (0 <= k)) (PreH24 : ((k + numlen ) <= (outlen + 1 ))) (PreH25 : ((outlen + 1 ) < INT_MAX)) (PreH26 : (template_fill_state_113 t digits0_2 k out_l0_2 )) (PreH27 : (rows_well_formed_113 rows lst_size_pre )) (PreH28 : (odd_count_state_113 rows i output_rows0_2 )) (PreH29 : ((Zlength (output_rows0_2)) = i)) (PreH30 : ((Zlength (output_ptrs0_2)) = i)) ,
  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  (store_string cur0 (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0_2 )
  **  (odd_count_rows_heap_113 output_ptrs0_2 output_rows0_2 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.full numbuf numlen digits0_2 )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full row_out k out_l0_2 )
  **  (CharArray.undef_seg row_out k (outlen + 1 ) )
  **  (store_stringLit tpl0 template_literal_113 )
  **  (GlobalStrings LitMap )
|--
  EX (output_ptrs0: (@list Z))  (output_rows0: (@list (@list Z)))  (out_l0: (@list Z))  (digits0: (@list Z)) ,
  “ (cur0 <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data0 <> 0) ” 
  &&  “ (numbuf <> 0) ” 
  &&  “ (row_out <> 0) ” 
  &&  “ (tpl0 <> 0) ” 
  &&  “ (tpl0 = (LitMap (template_literal_113))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= (Znth t (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0)) ” 
  &&  “ ((Znth t (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0) = 105) ” 
  &&  “ (0 <= t) ” 
  &&  “ (t < template_len_113) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (digits0 = (decimal_digits_113 (sum))) ” 
  &&  “ (numlen = (Zlength (digits0))) ” 
  &&  “ (outlen = (56 + (4 * (numlen - 1 ) ) )) ” 
  &&  “ ((Zlength ((replace_i_payload_113 (template_payload_113) (digits0)))) = outlen) ” 
  &&  “ ((k + numlen ) <= (outlen + 1 )) ” 
  &&  “ (0 <= numlen) ” 
  &&  “ (numlen < INT_MAX) ” 
  &&  “ (all_ascii digits0 ) ” 
  &&  “ (template_fill_state_113 t digits0 k out_l0 ) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (odd_count_state_113 rows i output_rows0 ) ” 
  &&  “ ((Zlength (output_rows0)) = i) ” 
  &&  “ ((Zlength (output_ptrs0)) = i) ”
  &&  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  (store_string cur0 (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.full numbuf numlen digits0 )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full row_out k out_l0 )
  **  (CharArray.undef_full (row_out + (k * sizeof(CHAR) ) ) numlen )
  **  (CharArray.undef_seg row_out (k + numlen ) (outlen + 1 ) )
  **  (store_stringLit tpl0 template_literal_113 )
  **  (GlobalStrings LitMap )
) \/
(
forall (lst_size_pre: Z) (rows: (@list (@list Z))) (output_ptrs0_2: (@list Z)) (output_rows0_2: (@list (@list Z))) (out_l0_2: (@list Z)) (k: Z) (t: Z) (outlen: Z) (digits0_2: (@list Z)) (sum: Z) (n: Z) (numlen: Z) (ch: Z) (i: Z) (row_out: Z) (numbuf: Z) (out: Z) (tpl0: Z) (data0: Z) (cur0: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH2 : ((Znth t (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0) = 105)) (PreH3 : (t < 56)) (PreH4 : (cur0 <> 0)) (PreH5 : (out <> 0)) (PreH6 : (data0 <> 0)) (PreH7 : (numbuf <> 0)) (PreH8 : (row_out <> 0)) (PreH9 : (tpl0 <> 0)) (PreH10 : (tpl0 = (LitMap (template_literal_113)))) (PreH11 : (0 <= i)) (PreH12 : (i < lst_size_pre)) (PreH13 : (0 <= ch)) (PreH14 : (0 <= numlen)) (PreH15 : (1 <= numlen)) (PreH16 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH17 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH18 : (digits0_2 = (decimal_digits_113 (sum)))) (PreH19 : (numlen = (Zlength (digits0_2)))) (PreH20 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH21 : ((Zlength ((replace_i_payload_113 (template_payload_113) (digits0_2)))) = outlen)) (PreH22 : (0 <= t)) (PreH23 : (t <= template_len_113)) (PreH24 : (0 <= k)) (PreH25 : ((k + numlen ) <= (outlen + 1 ))) (PreH26 : ((outlen + 1 ) < INT_MAX)) (PreH27 : (template_fill_state_113 t digits0_2 k out_l0_2 )) (PreH28 : (rows_well_formed_113 rows lst_size_pre )) (PreH29 : (odd_count_state_113 rows i output_rows0_2 )) (PreH30 : ((Zlength (output_rows0_2)) = i)) (PreH31 : ((Zlength (output_ptrs0_2)) = i)) ,
  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
  **  (odd_count_rows_heap_113 output_ptrs0_2 output_rows0_2 )
  **  (CharArray.undef_seg row_out k (outlen + 1 ) )
  **  (store_stringLit tpl0 template_literal_113 )
|--
  EX (output_rows0: (@list (@list Z))) ,
  “ (digits0_2 = (decimal_digits_113 (sum))) ” 
  &&  “ (cur0 <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data0 <> 0) ” 
  &&  “ (numbuf <> 0) ” 
  &&  “ (row_out <> 0) ” 
  &&  “ (tpl0 <> 0) ” 
  &&  “ (tpl0 = (LitMap (template_literal_113))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= (Znth t (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0)) ” 
  &&  “ ((Znth t (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0) = 105) ” 
  &&  “ (0 <= t) ” 
  &&  “ (t < template_len_113) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (numlen = (Zlength ((decimal_digits_113 (sum))))) ” 
  &&  “ (outlen = (56 + (4 * (numlen - 1 ) ) )) ” 
  &&  “ ((Zlength ((replace_i_payload_113 (template_payload_113) ((decimal_digits_113 (sum)))))) = outlen) ” 
  &&  “ ((k + numlen ) <= (outlen + 1 )) ” 
  &&  “ (0 <= numlen) ” 
  &&  “ (numlen < INT_MAX) ” 
  &&  “ (all_ascii (decimal_digits_113 (sum)) ) ” 
  &&  “ (template_fill_state_113 t (decimal_digits_113 (sum)) k out_l0_2 ) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (odd_count_state_113 rows i output_rows0 ) ” 
  &&  “ ((Zlength (output_rows0)) = i) ” 
  &&  “ ((Zlength (output_ptrs0_2)) = i) ”
  &&  (odd_count_rows_heap_113 output_ptrs0_2 output_rows0 )
  **  (CharArray.undef_full (row_out + (k * sizeof(CHAR) ) ) numlen )
  **  (CharArray.undef_seg row_out (k + numlen ) (outlen + 1 ) )
  **  (GlobalStrings LitMap )
).

Definition odd_count_entail_wit_10 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs0_2: (@list Z)) (output_rows0_2: (@list (@list Z))) (out_l0_2: (@list Z)) (k: Z) (t: Z) (outlen: Z) (digits0_2: (@list Z)) (sum: Z) (n: Z) (numlen: Z) (ch: Z) (i: Z) (row_out: Z) (numbuf: Z) (out: Z) (tpl0: Z) (data0: Z) (cur0: Z) (PreH1 : ((Znth t (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0) <> 105)) (PreH2 : (t < 56)) (PreH3 : (cur0 <> 0)) (PreH4 : (out <> 0)) (PreH5 : (data0 <> 0)) (PreH6 : (numbuf <> 0)) (PreH7 : (row_out <> 0)) (PreH8 : (tpl0 <> 0)) (PreH9 : (tpl0 = (LitMap (template_literal_113)))) (PreH10 : (0 <= i)) (PreH11 : (i < lst_size_pre)) (PreH12 : (0 <= ch)) (PreH13 : (0 <= numlen)) (PreH14 : (1 <= numlen)) (PreH15 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH16 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH17 : (digits0_2 = (decimal_digits_113 (sum)))) (PreH18 : (numlen = (Zlength (digits0_2)))) (PreH19 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH20 : ((Zlength ((replace_i_payload_113 (template_payload_113) (digits0_2)))) = outlen)) (PreH21 : (0 <= t)) (PreH22 : (t <= template_len_113)) (PreH23 : (0 <= k)) (PreH24 : ((k + numlen ) <= (outlen + 1 ))) (PreH25 : ((outlen + 1 ) < INT_MAX)) (PreH26 : (template_fill_state_113 t digits0_2 k out_l0_2 )) (PreH27 : (rows_well_formed_113 rows lst_size_pre )) (PreH28 : (odd_count_state_113 rows i output_rows0_2 )) (PreH29 : ((Zlength (output_rows0_2)) = i)) (PreH30 : ((Zlength (output_ptrs0_2)) = i)) ,
  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  (store_string cur0 (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0_2 )
  **  (odd_count_rows_heap_113 output_ptrs0_2 output_rows0_2 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.full numbuf numlen digits0_2 )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full row_out k out_l0_2 )
  **  (CharArray.undef_seg row_out k (outlen + 1 ) )
  **  (store_stringLit tpl0 template_literal_113 )
  **  (GlobalStrings LitMap )
|--
  EX (output_ptrs0: (@list Z))  (output_rows0: (@list (@list Z)))  (out_l0: (@list Z))  (digits0: (@list Z)) ,
  “ (cur0 <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data0 <> 0) ” 
  &&  “ (numbuf <> 0) ” 
  &&  “ (row_out <> 0) ” 
  &&  “ (tpl0 <> 0) ” 
  &&  “ (tpl0 = (LitMap (template_literal_113))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= (Znth t (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0)) ” 
  &&  “ ((Znth t (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0) <> 105) ” 
  &&  “ (0 <= t) ” 
  &&  “ (t < template_len_113) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (digits0 = (decimal_digits_113 (sum))) ” 
  &&  “ (numlen = (Zlength (digits0))) ” 
  &&  “ (outlen = (56 + (4 * (numlen - 1 ) ) )) ” 
  &&  “ ((Zlength ((replace_i_payload_113 (template_payload_113) (digits0)))) = outlen) ” 
  &&  “ ((k + 1 ) <= (outlen + 1 )) ” 
  &&  “ (template_fill_state_113 t digits0 k out_l0 ) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (odd_count_state_113 rows i output_rows0 ) ” 
  &&  “ ((Zlength (output_rows0)) = i) ” 
  &&  “ ((Zlength (output_ptrs0)) = i) ”
  &&  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  (store_string cur0 (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.full numbuf numlen digits0 )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full row_out k out_l0 )
  **  (CharArray.undef_seg row_out k (outlen + 1 ) )
  **  (store_stringLit tpl0 template_literal_113 )
  **  (GlobalStrings LitMap )
) \/
(
forall (lst_size_pre: Z) (rows: (@list (@list Z))) (output_ptrs0_2: (@list Z)) (output_rows0_2: (@list (@list Z))) (out_l0_2: (@list Z)) (k: Z) (t: Z) (outlen: Z) (digits0_2: (@list Z)) (sum: Z) (n: Z) (numlen: Z) (ch: Z) (i: Z) (row_out: Z) (numbuf: Z) (out: Z) (tpl0: Z) (data0: Z) (cur0: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH2 : ((Znth t (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0) <> 105)) (PreH3 : (t < 56)) (PreH4 : (cur0 <> 0)) (PreH5 : (out <> 0)) (PreH6 : (data0 <> 0)) (PreH7 : (numbuf <> 0)) (PreH8 : (row_out <> 0)) (PreH9 : (tpl0 <> 0)) (PreH10 : (tpl0 = (LitMap (template_literal_113)))) (PreH11 : (0 <= i)) (PreH12 : (i < lst_size_pre)) (PreH13 : (0 <= ch)) (PreH14 : (0 <= numlen)) (PreH15 : (1 <= numlen)) (PreH16 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH17 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH18 : (digits0_2 = (decimal_digits_113 (sum)))) (PreH19 : (numlen = (Zlength (digits0_2)))) (PreH20 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH21 : ((Zlength ((replace_i_payload_113 (template_payload_113) (digits0_2)))) = outlen)) (PreH22 : (0 <= t)) (PreH23 : (t <= template_len_113)) (PreH24 : (0 <= k)) (PreH25 : ((k + numlen ) <= (outlen + 1 ))) (PreH26 : ((outlen + 1 ) < INT_MAX)) (PreH27 : (template_fill_state_113 t digits0_2 k out_l0_2 )) (PreH28 : (rows_well_formed_113 rows lst_size_pre )) (PreH29 : (odd_count_state_113 rows i output_rows0_2 )) (PreH30 : ((Zlength (output_rows0_2)) = i)) (PreH31 : ((Zlength (output_ptrs0_2)) = i)) ,
  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
  **  (odd_count_rows_heap_113 output_ptrs0_2 output_rows0_2 )
  **  (store_stringLit tpl0 template_literal_113 )
|--
  EX (output_rows0: (@list (@list Z))) ,
  “ (digits0_2 = (decimal_digits_113 (sum))) ” 
  &&  “ (cur0 <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data0 <> 0) ” 
  &&  “ (numbuf <> 0) ” 
  &&  “ (row_out <> 0) ” 
  &&  “ (tpl0 <> 0) ” 
  &&  “ (tpl0 = (LitMap (template_literal_113))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= (Znth t (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0)) ” 
  &&  “ ((Znth t (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0) <> 105) ” 
  &&  “ (0 <= t) ” 
  &&  “ (t < template_len_113) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (numlen = (Zlength ((decimal_digits_113 (sum))))) ” 
  &&  “ (outlen = (56 + (4 * (numlen - 1 ) ) )) ” 
  &&  “ ((Zlength ((replace_i_payload_113 (template_payload_113) ((decimal_digits_113 (sum)))))) = outlen) ” 
  &&  “ ((k + 1 ) <= (outlen + 1 )) ” 
  &&  “ (template_fill_state_113 t (decimal_digits_113 (sum)) k out_l0_2 ) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (odd_count_state_113 rows i output_rows0 ) ” 
  &&  “ ((Zlength (output_rows0)) = i) ” 
  &&  “ ((Zlength (output_ptrs0_2)) = i) ”
  &&  (odd_count_rows_heap_113 output_ptrs0_2 output_rows0 )
  **  (GlobalStrings LitMap )
).

Definition odd_count_entail_wit_11_1 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (cur0: Z) (data0: Z) (output_rows0_2: (@list (@list Z))) (output_ptrs0_2: (@list Z)) (digits0_2: (@list Z)) (out_l0_2: (@list Z)) (tpl0: Z) (out: Z) (numbuf: Z) (row_out: Z) (i: Z) (ch: Z) (t: Z) (n: Z) (sum: Z) (numlen: Z) (outlen: Z) (k: Z) (retval: Z) (PreH1 : (retval = (row_out + (k * sizeof(CHAR) ) ))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (0 <= k)) (PreH4 : (0 <= 1)) (PreH5 : (cur0 <> 0)) (PreH6 : (out <> 0)) (PreH7 : (data0 <> 0)) (PreH8 : (numbuf <> 0)) (PreH9 : (row_out <> 0)) (PreH10 : (tpl0 <> 0)) (PreH11 : (tpl0 = (LitMap (template_literal_113)))) (PreH12 : (0 <= i)) (PreH13 : (i < lst_size_pre)) (PreH14 : (0 <= ch)) (PreH15 : (ch = 105)) (PreH16 : (0 <= t)) (PreH17 : (t < template_len_113)) (PreH18 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH19 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH20 : (digits0_2 = (decimal_digits_113 (sum)))) (PreH21 : (numlen = (Zlength (digits0_2)))) (PreH22 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH23 : ((Zlength ((replace_i_payload_113 (template_payload_113) (digits0_2)))) = outlen)) (PreH24 : ((k + numlen ) <= (outlen + 1 ))) (PreH25 : (0 <= numlen)) (PreH26 : (numlen < INT_MAX)) (PreH27 : (all_ascii digits0_2 )) (PreH28 : (template_fill_state_113 t digits0_2 k out_l0_2 )) (PreH29 : (rows_well_formed_113 rows lst_size_pre )) (PreH30 : (odd_count_state_113 rows i output_rows0_2 )) (PreH31 : ((Zlength (output_rows0_2)) = i)) (PreH32 : ((Zlength (output_ptrs0_2)) = i)) ,
  (CharArray.full (row_out + (k * sizeof(CHAR) ) ) numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
  **  (CharArray.full cur0 ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0_2 )
  **  (odd_count_rows_heap_113 output_ptrs0_2 output_rows0_2 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full row_out k out_l0_2 )
  **  (CharArray.undef_seg row_out (k + numlen ) (outlen + 1 ) )
  **  (store_stringLit tpl0 template_literal_113 )
|--
  EX (output_ptrs0: (@list Z))  (output_rows0: (@list (@list Z)))  (out_l0: (@list Z))  (digits0: (@list Z)) ,
  “ (cur0 <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data0 <> 0) ” 
  &&  “ (numbuf <> 0) ” 
  &&  “ (row_out <> 0) ” 
  &&  “ (tpl0 <> 0) ” 
  &&  “ (tpl0 = (LitMap (template_literal_113))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (0 <= numlen) ” 
  &&  “ (1 <= numlen) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (digits0 = (decimal_digits_113 (sum))) ” 
  &&  “ (numlen = (Zlength (digits0))) ” 
  &&  “ (outlen = (56 + (4 * (numlen - 1 ) ) )) ” 
  &&  “ ((Zlength ((replace_i_payload_113 (template_payload_113) (digits0)))) = outlen) ” 
  &&  “ (0 <= (t + 1 )) ” 
  &&  “ ((t + 1 ) <= template_len_113) ” 
  &&  “ (0 <= (k + numlen )) ” 
  &&  “ (((k + numlen ) + numlen ) <= (outlen + 1 )) ” 
  &&  “ ((outlen + 1 ) < INT_MAX) ” 
  &&  “ (template_fill_state_113 (t + 1 ) digits0 (k + numlen ) out_l0 ) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (odd_count_state_113 rows i output_rows0 ) ” 
  &&  “ ((Zlength (output_rows0)) = i) ” 
  &&  “ ((Zlength (output_ptrs0)) = i) ”
  &&  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  (store_string cur0 (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.full numbuf numlen digits0 )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full row_out (k + numlen ) out_l0 )
  **  (CharArray.undef_seg row_out (k + numlen ) (outlen + 1 ) )
  **  (store_stringLit tpl0 template_literal_113 )
  **  (GlobalStrings LitMap )
) \/
(
forall (lst_size_pre: Z) (rows: (@list (@list Z))) (cur0: Z) (data0: Z) (output_rows0_2: (@list (@list Z))) (output_ptrs0_2: (@list Z)) (digits0_2: (@list Z)) (out_l0_2: (@list Z)) (tpl0: Z) (out: Z) (numbuf: Z) (row_out: Z) (i: Z) (ch: Z) (t: Z) (n: Z) (sum: Z) (numlen: Z) (outlen: Z) (k: Z) (retval: Z) (PreH1 : (retval = (row_out + (k * sizeof(CHAR) ) ))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (0 <= k)) (PreH4 : (0 <= 1)) (PreH5 : (cur0 <> 0)) (PreH6 : (out <> 0)) (PreH7 : (data0 <> 0)) (PreH8 : (numbuf <> 0)) (PreH9 : (row_out <> 0)) (PreH10 : (tpl0 <> 0)) (PreH11 : (tpl0 = (LitMap (template_literal_113)))) (PreH12 : (0 <= i)) (PreH13 : (i < lst_size_pre)) (PreH14 : (0 <= ch)) (PreH15 : (ch = 105)) (PreH16 : (0 <= t)) (PreH17 : (t < template_len_113)) (PreH18 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH19 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH20 : (digits0_2 = (decimal_digits_113 (sum)))) (PreH21 : (numlen = (Zlength (digits0_2)))) (PreH22 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH23 : ((Zlength ((replace_i_payload_113 (template_payload_113) (digits0_2)))) = outlen)) (PreH24 : ((k + numlen ) <= (outlen + 1 ))) (PreH25 : (0 <= numlen)) (PreH26 : (numlen < INT_MAX)) (PreH27 : (all_ascii digits0_2 )) (PreH28 : (template_fill_state_113 t digits0_2 k out_l0_2 )) (PreH29 : (rows_well_formed_113 rows lst_size_pre )) (PreH30 : (odd_count_state_113 rows i output_rows0_2 )) (PreH31 : ((Zlength (output_rows0_2)) = i)) (PreH32 : ((Zlength (output_ptrs0_2)) = i)) ,
  (GlobalStrings_missing LitMap (cons (template_literal_113) ((cons (template_literal_113) ((@nil string))))) )
  **  (CharArray.full (row_out + (k * sizeof(CHAR) ) ) numlen (decimal_digits_113 (sum)) )
  **  (odd_count_rows_heap_113 output_ptrs0_2 output_rows0_2 )
  **  (CharArray.full row_out k out_l0_2 )
  **  (store_stringLit tpl0 template_literal_113 )
|--
  EX (output_rows0: (@list (@list Z)))  (out_l0: (@list Z)) ,
  “ (cur0 <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data0 <> 0) ” 
  &&  “ (numbuf <> 0) ” 
  &&  “ (row_out <> 0) ” 
  &&  “ (tpl0 <> 0) ” 
  &&  “ (tpl0 = (LitMap (template_literal_113))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (0 <= numlen) ” 
  &&  “ (1 <= numlen) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (numlen = (Zlength ((decimal_digits_113 (sum))))) ” 
  &&  “ (outlen = (56 + (4 * (numlen - 1 ) ) )) ” 
  &&  “ ((Zlength ((replace_i_payload_113 (template_payload_113) ((decimal_digits_113 (sum)))))) = outlen) ” 
  &&  “ (0 <= (t + 1 )) ” 
  &&  “ ((t + 1 ) <= template_len_113) ” 
  &&  “ (0 <= (k + numlen )) ” 
  &&  “ (((k + numlen ) + numlen ) <= (outlen + 1 )) ” 
  &&  “ ((outlen + 1 ) < INT_MAX) ” 
  &&  “ (template_fill_state_113 (t + 1 ) (decimal_digits_113 (sum)) (k + numlen ) out_l0 ) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (odd_count_state_113 rows i output_rows0 ) ” 
  &&  “ ((Zlength (output_rows0)) = i) ” 
  &&  “ ((Zlength (output_ptrs0_2)) = i) ”
  &&  (odd_count_rows_heap_113 output_ptrs0_2 output_rows0 )
  **  (CharArray.full row_out (k + numlen ) out_l0 )
  **  (GlobalStrings LitMap )
).

Definition odd_count_entail_wit_11_2 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (cur0: Z) (data0: Z) (output_rows0_2: (@list (@list Z))) (output_ptrs0_2: (@list Z)) (digits0_2: (@list Z)) (out_l0_2: (@list Z)) (tpl0: Z) (out: Z) (numbuf: Z) (row_out: Z) (i: Z) (ch: Z) (t: Z) (n: Z) (sum: Z) (numlen: Z) (outlen: Z) (k: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH2 : (0 <= k)) (PreH3 : (0 <= 1)) (PreH4 : (0 <= numlen)) (PreH5 : (cur0 <> 0)) (PreH6 : (out <> 0)) (PreH7 : (data0 <> 0)) (PreH8 : (numbuf <> 0)) (PreH9 : (row_out <> 0)) (PreH10 : (tpl0 <> 0)) (PreH11 : (tpl0 = (LitMap (template_literal_113)))) (PreH12 : (0 <= i)) (PreH13 : (i < lst_size_pre)) (PreH14 : (0 <= ch)) (PreH15 : (ch <> 105)) (PreH16 : (0 <= t)) (PreH17 : (t < template_len_113)) (PreH18 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH19 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH20 : (digits0_2 = (decimal_digits_113 (sum)))) (PreH21 : (numlen = (Zlength (digits0_2)))) (PreH22 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH23 : ((Zlength ((replace_i_payload_113 (template_payload_113) (digits0_2)))) = outlen)) (PreH24 : ((k + 1 ) <= (outlen + 1 ))) (PreH25 : (template_fill_state_113 t digits0_2 k out_l0_2 )) (PreH26 : (rows_well_formed_113 rows lst_size_pre )) (PreH27 : (odd_count_state_113 rows i output_rows0_2 )) (PreH28 : ((Zlength (output_rows0_2)) = i)) (PreH29 : ((Zlength (output_ptrs0_2)) = i)) ,
  (CharArray.full row_out (k + 1 ) (app (out_l0_2) ((cons ((signed_last_nbits (ch) (8))) ((@nil Z))))) )
  **  (CharArray.undef_seg row_out (k + 1 ) (outlen + 1 ) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
  **  (CharArray.full cur0 ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0_2 )
  **  (odd_count_rows_heap_113 output_ptrs0_2 output_rows0_2 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.full numbuf numlen digits0_2 )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (store_stringLit tpl0 template_literal_113 )
|--
  EX (output_ptrs0: (@list Z))  (output_rows0: (@list (@list Z)))  (out_l0: (@list Z))  (digits0: (@list Z)) ,
  “ (cur0 <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data0 <> 0) ” 
  &&  “ (numbuf <> 0) ” 
  &&  “ (row_out <> 0) ” 
  &&  “ (tpl0 <> 0) ” 
  &&  “ (tpl0 = (LitMap (template_literal_113))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (0 <= numlen) ” 
  &&  “ (1 <= numlen) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (digits0 = (decimal_digits_113 (sum))) ” 
  &&  “ (numlen = (Zlength (digits0))) ” 
  &&  “ (outlen = (56 + (4 * (numlen - 1 ) ) )) ” 
  &&  “ ((Zlength ((replace_i_payload_113 (template_payload_113) (digits0)))) = outlen) ” 
  &&  “ (0 <= (t + 1 )) ” 
  &&  “ ((t + 1 ) <= template_len_113) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ (((k + 1 ) + numlen ) <= (outlen + 1 )) ” 
  &&  “ ((outlen + 1 ) < INT_MAX) ” 
  &&  “ (template_fill_state_113 (t + 1 ) digits0 (k + 1 ) out_l0 ) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (odd_count_state_113 rows i output_rows0 ) ” 
  &&  “ ((Zlength (output_rows0)) = i) ” 
  &&  “ ((Zlength (output_ptrs0)) = i) ”
  &&  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  (store_string cur0 (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.full numbuf numlen digits0 )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full row_out (k + 1 ) out_l0 )
  **  (CharArray.undef_seg row_out (k + 1 ) (outlen + 1 ) )
  **  (store_stringLit tpl0 template_literal_113 )
  **  (GlobalStrings LitMap )
) \/
(
forall (lst_size_pre: Z) (rows: (@list (@list Z))) (cur0: Z) (data0: Z) (output_rows0_2: (@list (@list Z))) (output_ptrs0_2: (@list Z)) (digits0_2: (@list Z)) (out_l0_2: (@list Z)) (tpl0: Z) (out: Z) (numbuf: Z) (row_out: Z) (i: Z) (ch: Z) (t: Z) (n: Z) (sum: Z) (numlen: Z) (outlen: Z) (k: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH2 : (0 <= k)) (PreH3 : (0 <= 1)) (PreH4 : (0 <= numlen)) (PreH5 : (cur0 <> 0)) (PreH6 : (out <> 0)) (PreH7 : (data0 <> 0)) (PreH8 : (numbuf <> 0)) (PreH9 : (row_out <> 0)) (PreH10 : (tpl0 <> 0)) (PreH11 : (tpl0 = (LitMap (template_literal_113)))) (PreH12 : (0 <= i)) (PreH13 : (i < lst_size_pre)) (PreH14 : (0 <= ch)) (PreH15 : (ch <> 105)) (PreH16 : (0 <= t)) (PreH17 : (t < template_len_113)) (PreH18 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH19 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH20 : (digits0_2 = (decimal_digits_113 (sum)))) (PreH21 : (numlen = (Zlength (digits0_2)))) (PreH22 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH23 : ((Zlength ((replace_i_payload_113 (template_payload_113) (digits0_2)))) = outlen)) (PreH24 : ((k + 1 ) <= (outlen + 1 ))) (PreH25 : (template_fill_state_113 t digits0_2 k out_l0_2 )) (PreH26 : (rows_well_formed_113 rows lst_size_pre )) (PreH27 : (odd_count_state_113 rows i output_rows0_2 )) (PreH28 : ((Zlength (output_rows0_2)) = i)) (PreH29 : ((Zlength (output_ptrs0_2)) = i)) ,
  (GlobalStrings_missing LitMap (cons (template_literal_113) ((cons (template_literal_113) ((@nil string))))) )
  **  (odd_count_rows_heap_113 output_ptrs0_2 output_rows0_2 )
  **  (store_stringLit tpl0 template_literal_113 )
|--
  EX (output_rows0: (@list (@list Z))) ,
  “ (digits0_2 = (decimal_digits_113 (sum))) ” 
  &&  “ (cur0 <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data0 <> 0) ” 
  &&  “ (numbuf <> 0) ” 
  &&  “ (row_out <> 0) ” 
  &&  “ (tpl0 <> 0) ” 
  &&  “ (tpl0 = (LitMap (template_literal_113))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (0 <= numlen) ” 
  &&  “ (1 <= numlen) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (numlen = (Zlength ((decimal_digits_113 (sum))))) ” 
  &&  “ (outlen = (56 + (4 * (numlen - 1 ) ) )) ” 
  &&  “ ((Zlength ((replace_i_payload_113 (template_payload_113) ((decimal_digits_113 (sum)))))) = outlen) ” 
  &&  “ (0 <= (t + 1 )) ” 
  &&  “ ((t + 1 ) <= template_len_113) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ (((k + 1 ) + numlen ) <= (outlen + 1 )) ” 
  &&  “ ((outlen + 1 ) < INT_MAX) ” 
  &&  “ (template_fill_state_113 (t + 1 ) (decimal_digits_113 (sum)) (k + 1 ) (app (out_l0_2) ((cons ((signed_last_nbits (ch) (8))) ((@nil Z))))) ) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (odd_count_state_113 rows i output_rows0 ) ” 
  &&  “ ((Zlength (output_rows0)) = i) ” 
  &&  “ ((Zlength (output_ptrs0_2)) = i) ”
  &&  (odd_count_rows_heap_113 output_ptrs0_2 output_rows0 )
  **  (GlobalStrings LitMap )
).

Definition odd_count_entail_wit_12 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs0_2: (@list Z)) (output_rows0_2: (@list (@list Z))) (out_l0_2: (@list Z)) (k: Z) (t: Z) (outlen: Z) (digits0_2: (@list Z)) (sum: Z) (n: Z) (numlen: Z) (ch: Z) (i: Z) (row_out: Z) (numbuf: Z) (out: Z) (tpl0: Z) (data0: Z) (cur0: Z) (PreH1 : (t >= 56)) (PreH2 : (cur0 <> 0)) (PreH3 : (out <> 0)) (PreH4 : (data0 <> 0)) (PreH5 : (numbuf <> 0)) (PreH6 : (row_out <> 0)) (PreH7 : (tpl0 <> 0)) (PreH8 : (tpl0 = (LitMap (template_literal_113)))) (PreH9 : (0 <= i)) (PreH10 : (i < lst_size_pre)) (PreH11 : (0 <= ch)) (PreH12 : (0 <= numlen)) (PreH13 : (1 <= numlen)) (PreH14 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH15 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH16 : (digits0_2 = (decimal_digits_113 (sum)))) (PreH17 : (numlen = (Zlength (digits0_2)))) (PreH18 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH19 : ((Zlength ((replace_i_payload_113 (template_payload_113) (digits0_2)))) = outlen)) (PreH20 : (0 <= t)) (PreH21 : (t <= template_len_113)) (PreH22 : (0 <= k)) (PreH23 : ((k + numlen ) <= (outlen + 1 ))) (PreH24 : ((outlen + 1 ) < INT_MAX)) (PreH25 : (template_fill_state_113 t digits0_2 k out_l0_2 )) (PreH26 : (rows_well_formed_113 rows lst_size_pre )) (PreH27 : (odd_count_state_113 rows i output_rows0_2 )) (PreH28 : ((Zlength (output_rows0_2)) = i)) (PreH29 : ((Zlength (output_ptrs0_2)) = i)) ,
  ((( &( "t" ) )) # Int  |-> t)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  (store_string cur0 (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0_2 )
  **  (odd_count_rows_heap_113 output_ptrs0_2 output_rows0_2 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.full numbuf numlen digits0_2 )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full row_out k out_l0_2 )
  **  (CharArray.undef_seg row_out k (outlen + 1 ) )
  **  (store_stringLit tpl0 template_literal_113 )
  **  (GlobalStrings LitMap )
|--
  EX (output_ptrs0: (@list Z))  (output_rows0: (@list (@list Z)))  (out_l0: (@list Z))  (digits0: (@list Z)) ,
  “ (cur0 <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data0 <> 0) ” 
  &&  “ (numbuf <> 0) ” 
  &&  “ (row_out <> 0) ” 
  &&  “ (tpl0 <> 0) ” 
  &&  “ (tpl0 = (LitMap (template_literal_113))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (digits0 = (decimal_digits_113 (sum))) ” 
  &&  “ (numlen = (Zlength (digits0))) ” 
  &&  “ (outlen = (56 + (4 * (numlen - 1 ) ) )) ” 
  &&  “ (out_l0 = (replace_i_payload_113 (template_payload_113) (digits0))) ” 
  &&  “ (k = (Zlength (out_l0))) ” 
  &&  “ (k = outlen) ” 
  &&  “ ((k + 1 ) <= (outlen + 1 )) ” 
  &&  “ ((outlen + 1 ) < INT_MAX) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (odd_count_state_113 rows i output_rows0 ) ” 
  &&  “ ((Zlength (output_rows0)) = i) ” 
  &&  “ ((Zlength (output_ptrs0)) = i) ”
  &&  ((( &( "t" ) )) # Int  |-> template_len_113)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  (store_string cur0 (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.undef_full numbuf 32 )
  **  (CharArray.full row_out k out_l0 )
  **  (CharArray.undef_seg row_out k (outlen + 1 ) )
  **  (store_stringLit tpl0 template_literal_113 )
  **  (GlobalStrings LitMap )
) \/
(
forall (lst_size_pre: Z) (rows: (@list (@list Z))) (output_ptrs0_2: (@list Z)) (output_rows0_2: (@list (@list Z))) (out_l0_2: (@list Z)) (k: Z) (t: Z) (outlen: Z) (digits0_2: (@list Z)) (sum: Z) (n: Z) (numlen: Z) (ch: Z) (i: Z) (row_out: Z) (numbuf: Z) (out: Z) (tpl0: Z) (data0: Z) (cur0: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH2 : (0 <= 1)) (PreH3 : (t >= 56)) (PreH4 : (cur0 <> 0)) (PreH5 : (out <> 0)) (PreH6 : (data0 <> 0)) (PreH7 : (numbuf <> 0)) (PreH8 : (row_out <> 0)) (PreH9 : (tpl0 <> 0)) (PreH10 : (tpl0 = (LitMap (template_literal_113)))) (PreH11 : (0 <= i)) (PreH12 : (i < lst_size_pre)) (PreH13 : (0 <= ch)) (PreH14 : (0 <= numlen)) (PreH15 : (1 <= numlen)) (PreH16 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH17 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH18 : (digits0_2 = (decimal_digits_113 (sum)))) (PreH19 : (numlen = (Zlength (digits0_2)))) (PreH20 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH21 : ((Zlength ((replace_i_payload_113 (template_payload_113) (digits0_2)))) = outlen)) (PreH22 : (0 <= t)) (PreH23 : (t <= template_len_113)) (PreH24 : (0 <= k)) (PreH25 : ((k + numlen ) <= (outlen + 1 ))) (PreH26 : ((outlen + 1 ) < INT_MAX)) (PreH27 : (template_fill_state_113 t digits0_2 k out_l0_2 )) (PreH28 : (rows_well_formed_113 rows lst_size_pre )) (PreH29 : (odd_count_state_113 rows i output_rows0_2 )) (PreH30 : ((Zlength (output_rows0_2)) = i)) (PreH31 : ((Zlength (output_ptrs0_2)) = i)) ,
  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
  **  (odd_count_rows_heap_113 output_ptrs0_2 output_rows0_2 )
  **  (CharArray.full numbuf numlen digits0_2 )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (store_stringLit tpl0 template_literal_113 )
|--
  EX (output_rows0: (@list (@list Z))) ,
  “ (out_l0_2 = (replace_i_payload_113 (template_payload_113) ((decimal_digits_113 (sum))))) ” 
  &&  “ (t = template_len_113) ” 
  &&  “ (cur0 <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data0 <> 0) ” 
  &&  “ (numbuf <> 0) ” 
  &&  “ (row_out <> 0) ” 
  &&  “ (tpl0 <> 0) ” 
  &&  “ (tpl0 = (LitMap (template_literal_113))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (numlen = (Zlength ((decimal_digits_113 (sum))))) ” 
  &&  “ (outlen = (56 + (4 * (numlen - 1 ) ) )) ” 
  &&  “ (k = (Zlength ((replace_i_payload_113 (template_payload_113) ((decimal_digits_113 (sum))))))) ” 
  &&  “ (k = outlen) ” 
  &&  “ ((k + 1 ) <= (outlen + 1 )) ” 
  &&  “ ((outlen + 1 ) < INT_MAX) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (odd_count_state_113 rows i output_rows0 ) ” 
  &&  “ ((Zlength (output_rows0)) = i) ” 
  &&  “ ((Zlength (output_ptrs0_2)) = i) ”
  &&  (odd_count_rows_heap_113 output_ptrs0_2 output_rows0 )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
).

Definition odd_count_entail_wit_13 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (cur0: Z) (data0: Z) (output_rows0_2: (@list (@list Z))) (output_ptrs0_2: (@list Z)) (digits0_2: (@list Z)) (out_l0_2: (@list Z)) (tpl0: Z) (out: Z) (numbuf: Z) (row_out: Z) (i: Z) (ch: Z) (n: Z) (sum: Z) (numlen: Z) (outlen: Z) (k: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH2 : (0 <= k)) (PreH3 : (cur0 <> 0)) (PreH4 : (out <> 0)) (PreH5 : (data0 <> 0)) (PreH6 : (numbuf <> 0)) (PreH7 : (row_out <> 0)) (PreH8 : (tpl0 <> 0)) (PreH9 : (tpl0 = (LitMap (template_literal_113)))) (PreH10 : (0 <= i)) (PreH11 : (i < lst_size_pre)) (PreH12 : (0 <= ch)) (PreH13 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH14 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH15 : (digits0_2 = (decimal_digits_113 (sum)))) (PreH16 : (numlen = (Zlength (digits0_2)))) (PreH17 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH18 : (out_l0_2 = (replace_i_payload_113 (template_payload_113) (digits0_2)))) (PreH19 : (k = (Zlength (out_l0_2)))) (PreH20 : (k = outlen)) (PreH21 : ((k + 1 ) <= (outlen + 1 ))) (PreH22 : ((outlen + 1 ) < INT_MAX)) (PreH23 : (rows_well_formed_113 rows lst_size_pre )) (PreH24 : (odd_count_state_113 rows i output_rows0_2 )) (PreH25 : ((Zlength (output_rows0_2)) = i)) (PreH26 : ((Zlength (output_ptrs0_2)) = i)) ,
  (CharArray.full row_out (k + 1 ) (app (out_l0_2) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg row_out (k + 1 ) (outlen + 1 ) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
  **  (CharArray.full cur0 ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0_2 )
  **  (odd_count_rows_heap_113 output_ptrs0_2 output_rows0_2 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.undef_full numbuf 32 )
  **  (store_stringLit tpl0 template_literal_113 )
|--
  EX (output_ptrs0: (@list Z))  (output_rows0: (@list (@list Z)))  (out_l0: (@list Z))  (digits0: (@list Z)) ,
  “ (cur0 <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data0 <> 0) ” 
  &&  “ (numbuf <> 0) ” 
  &&  “ (row_out <> 0) ” 
  &&  “ (tpl0 <> 0) ” 
  &&  “ (tpl0 = (LitMap (template_literal_113))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (digits0 = (decimal_digits_113 (sum))) ” 
  &&  “ (numlen = (Zlength (digits0))) ” 
  &&  “ (outlen = (56 + (4 * (numlen - 1 ) ) )) ” 
  &&  “ (out_l0 = (replace_i_payload_113 (template_payload_113) (digits0))) ” 
  &&  “ (k = outlen) ” 
  &&  “ ((k + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (odd_count_state_113 rows i output_rows0 ) ” 
  &&  “ ((Zlength (output_rows0)) = i) ” 
  &&  “ ((Zlength (output_ptrs0)) = i) ”
  &&  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  (store_string cur0 (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.undef_full numbuf 32 )
  **  (CharArray.full row_out (k + 1 ) (odd_count_row_113 ((row_at_113 (i) (rows)))) )
  **  (GlobalStrings LitMap )
) \/
(
forall (lst_size_pre: Z) (rows: (@list (@list Z))) (cur0: Z) (data0: Z) (output_rows0_2: (@list (@list Z))) (output_ptrs0_2: (@list Z)) (digits0_2: (@list Z)) (out_l0_2: (@list Z)) (tpl0: Z) (out: Z) (numbuf: Z) (row_out: Z) (i: Z) (ch: Z) (n: Z) (sum: Z) (numlen: Z) (outlen: Z) (k: Z) (PreH1 : (n <= INT_MAX)) (PreH2 : (n >= INT_MIN)) (PreH3 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH4 : (0 <= k)) (PreH5 : (cur0 <> 0)) (PreH6 : (out <> 0)) (PreH7 : (data0 <> 0)) (PreH8 : (numbuf <> 0)) (PreH9 : (row_out <> 0)) (PreH10 : (tpl0 <> 0)) (PreH11 : (tpl0 = (LitMap (template_literal_113)))) (PreH12 : (0 <= i)) (PreH13 : (i < lst_size_pre)) (PreH14 : (0 <= ch)) (PreH15 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH16 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH17 : (digits0_2 = (decimal_digits_113 (sum)))) (PreH18 : (numlen = (Zlength (digits0_2)))) (PreH19 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH20 : (out_l0_2 = (replace_i_payload_113 (template_payload_113) (digits0_2)))) (PreH21 : (k = (Zlength (out_l0_2)))) (PreH22 : (k = outlen)) (PreH23 : ((k + 1 ) <= (outlen + 1 ))) (PreH24 : ((outlen + 1 ) < INT_MAX)) (PreH25 : (rows_well_formed_113 rows lst_size_pre )) (PreH26 : (odd_count_state_113 rows i output_rows0_2 )) (PreH27 : ((Zlength (output_rows0_2)) = i)) (PreH28 : ((Zlength (output_ptrs0_2)) = i)) ,
  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (odd_count_rows_heap_113 output_ptrs0_2 output_rows0_2 )
  **  (CharArray.undef_full numbuf 32 )
  **  (store_stringLit tpl0 template_literal_113 )
|--
  EX (output_rows0: (@list (@list Z))) ,
  “ ((app (out_l0_2) ((cons (0) ((@nil Z))))) = (odd_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (cur0 <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data0 <> 0) ” 
  &&  “ (numbuf <> 0) ” 
  &&  “ (row_out <> 0) ” 
  &&  “ (tpl0 <> 0) ” 
  &&  “ (tpl0 = (LitMap (template_literal_113))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (numlen = (Zlength ((decimal_digits_113 (sum))))) ” 
  &&  “ (outlen = (56 + (4 * (numlen - 1 ) ) )) ” 
  &&  “ (k = outlen) ” 
  &&  “ ((k + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (odd_count_state_113 rows i output_rows0 ) ” 
  &&  “ ((Zlength (output_rows0)) = i) ” 
  &&  “ ((Zlength (output_ptrs0_2)) = i) ”
  &&  (odd_count_rows_heap_113 output_ptrs0_2 output_rows0 )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
).

Definition odd_count_entail_wit_14 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (cur0: Z) (data0: Z) (output_rows0_2: (@list (@list Z))) (output_ptrs0_2: (@list Z)) (digits0: (@list Z)) (out_l0: (@list Z)) (tpl0: Z) (out: Z) (numbuf: Z) (row_out: Z) (i: Z) (ch: Z) (sum: Z) (numlen: Z) (outlen: Z) (k: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH2 : (0 <= (k + 1 ))) (PreH3 : (cur0 <> 0)) (PreH4 : (out <> 0)) (PreH5 : (data0 <> 0)) (PreH6 : (numbuf <> 0)) (PreH7 : (row_out <> 0)) (PreH8 : (tpl0 <> 0)) (PreH9 : (tpl0 = (LitMap (template_literal_113)))) (PreH10 : (0 <= i)) (PreH11 : (i < lst_size_pre)) (PreH12 : (0 <= ch)) (PreH13 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH14 : (digits0 = (decimal_digits_113 (sum)))) (PreH15 : (numlen = (Zlength (digits0)))) (PreH16 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH17 : (out_l0 = (replace_i_payload_113 (template_payload_113) (digits0)))) (PreH18 : (k = outlen)) (PreH19 : ((k + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))))) (PreH20 : (rows_well_formed_113 rows lst_size_pre )) (PreH21 : (odd_count_state_113 rows i output_rows0_2 )) (PreH22 : ((Zlength (output_rows0_2)) = i)) (PreH23 : ((Zlength (output_ptrs0_2)) = i)) ,
  (PtrArray.seg data0 0 (i + 1 ) (app (output_ptrs0_2) ((cons (row_out) ((@nil Z))))) )
  **  (PtrArray.undef_seg data0 (i + 1 ) lst_size_pre )
  **  (CharArray.full cur0 ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (odd_count_rows_heap_113 output_ptrs0_2 output_rows0_2 )
  **  (CharArray.undef_full numbuf 32 )
  **  (CharArray.full row_out (k + 1 ) (odd_count_row_113 ((row_at_113 (i) (rows)))) )
  **  (GlobalStrings LitMap )
|--
  EX (output_ptrs0: (@list Z))  (output_rows0: (@list (@list Z)))  (n: Z) ,
  “ (out <> 0) ” 
  &&  “ (data0 <> 0) ” 
  &&  “ (numbuf <> 0) ” 
  &&  “ (tpl0 <> 0) ” 
  &&  “ (tpl0 = (LitMap (template_literal_113))) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= lst_size_pre) ” 
  &&  “ (0 <= n) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (0 <= numlen) ” 
  &&  “ (0 <= outlen) ” 
  &&  “ (0 <= k) ” 
  &&  “ (0 <= template_len_113) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (odd_count_state_113 rows (i + 1 ) output_rows0 ) ” 
  &&  “ ((Zlength (output_rows0)) = (i + 1 )) ” 
  &&  “ ((Zlength (output_ptrs0)) = (i + 1 )) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.full lst_pre lst_size_pre rows )
  **  (PtrArray.seg data0 0 (i + 1 ) output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 (i + 1 ) lst_size_pre )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
) \/
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (cur0: Z) (data0: Z) (output_rows0_2: (@list (@list Z))) (output_ptrs0_2: (@list Z)) (digits0: (@list Z)) (out_l0: (@list Z)) (tpl0: Z) (out: Z) (numbuf: Z) (row_out: Z) (i: Z) (ch: Z) (sum: Z) (numlen: Z) (outlen: Z) (k: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH2 : (0 <= (k + 1 ))) (PreH3 : (cur0 <> 0)) (PreH4 : (out <> 0)) (PreH5 : (data0 <> 0)) (PreH6 : (numbuf <> 0)) (PreH7 : (row_out <> 0)) (PreH8 : (tpl0 <> 0)) (PreH9 : (tpl0 = (LitMap (template_literal_113)))) (PreH10 : (0 <= i)) (PreH11 : (i < lst_size_pre)) (PreH12 : (0 <= ch)) (PreH13 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH14 : (digits0 = (decimal_digits_113 (sum)))) (PreH15 : (numlen = (Zlength (digits0)))) (PreH16 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH17 : (out_l0 = (replace_i_payload_113 (template_payload_113) (digits0)))) (PreH18 : (k = outlen)) (PreH19 : ((k + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))))) (PreH20 : (rows_well_formed_113 rows lst_size_pre )) (PreH21 : (odd_count_state_113 rows i output_rows0_2 )) (PreH22 : ((Zlength (output_rows0_2)) = i)) (PreH23 : ((Zlength (output_ptrs0_2)) = i)) ,
  (CharArray.full cur0 ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  (odd_count_rows_heap_113 output_ptrs0_2 output_rows0_2 )
  **  (CharArray.undef_full numbuf 32 )
  **  (CharArray.full row_out (k + 1 ) (odd_count_row_113 ((row_at_113 (i) (rows)))) )
  **  (GlobalStrings LitMap )
|--
  EX (output_rows0: (@list (@list Z)))  (n: Z) ,
  “ (out <> 0) ” 
  &&  “ (data0 <> 0) ” 
  &&  “ (numbuf <> 0) ” 
  &&  “ (tpl0 <> 0) ” 
  &&  “ (tpl0 = (LitMap (template_literal_113))) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= lst_size_pre) ” 
  &&  “ (0 <= n) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (0 <= numlen) ” 
  &&  “ (0 <= outlen) ” 
  &&  “ (0 <= k) ” 
  &&  “ (0 <= template_len_113) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (odd_count_state_113 rows (i + 1 ) output_rows0 ) ” 
  &&  “ ((Zlength (output_rows0)) = (i + 1 )) ” 
  &&  “ ((Zlength ((app (output_ptrs0_2) ((cons (row_out) ((@nil Z))))))) = (i + 1 )) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  (CharPtrArray2.full lst_pre lst_size_pre rows )
  **  (odd_count_rows_heap_113 (app (output_ptrs0_2) ((cons (row_out) ((@nil Z))))) output_rows0 )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
).

Definition odd_count_return_wit_1 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs0: (@list Z)) (output_rows0: (@list (@list Z))) (t: Z) (k: Z) (outlen: Z) (numlen: Z) (ch: Z) (sum: Z) (n: Z) (i: Z) (numbuf: Z) (out: Z) (tpl0: Z) (data0: Z) (PreH1 : (i >= lst_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (data0 <> 0)) (PreH4 : (numbuf <> 0)) (PreH5 : (tpl0 <> 0)) (PreH6 : (tpl0 = (LitMap (template_literal_113)))) (PreH7 : (0 <= i)) (PreH8 : (i <= lst_size_pre)) (PreH9 : (0 <= n)) (PreH10 : (0 <= sum)) (PreH11 : (0 <= ch)) (PreH12 : (0 <= numlen)) (PreH13 : (0 <= outlen)) (PreH14 : (0 <= k)) (PreH15 : (0 <= t)) (PreH16 : (rows_well_formed_113 rows lst_size_pre )) (PreH17 : (odd_count_state_113 rows i output_rows0 )) (PreH18 : ((Zlength (output_rows0)) = i)) (PreH19 : ((Zlength (output_ptrs0)) = i)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.full lst_pre lst_size_pre rows )
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
|--
  EX (scratch: Z)  (output_ptrs: (@list Z))  (output_rows: (@list (@list Z)))  (data: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ ((Zlength (output_rows)) = lst_size_pre) ” 
  &&  “ ((Zlength (output_ptrs)) = lst_size_pre) ” 
  &&  “ (output_rows = (odd_count_rows_113 (rows))) ” 
  &&  “ (problem_113_spec_z rows output_rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.full lst_pre lst_size_pre rows )
  **  (PtrArray.seg data 0 lst_size_pre output_ptrs )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.undef_full scratch 32 )
  **  (GlobalStrings LitMap )
) \/
(
forall (lst_size_pre: Z) (rows: (@list (@list Z))) (output_ptrs0: (@list Z)) (output_rows0: (@list (@list Z))) (t: Z) (k: Z) (outlen: Z) (numlen: Z) (ch: Z) (sum: Z) (n: Z) (i: Z) (numbuf: Z) (out: Z) (tpl0: Z) (data0: Z) (PreH1 : (i >= lst_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (data0 <> 0)) (PreH4 : (numbuf <> 0)) (PreH5 : (tpl0 <> 0)) (PreH6 : (tpl0 = (LitMap (template_literal_113)))) (PreH7 : (0 <= i)) (PreH8 : (i <= lst_size_pre)) (PreH9 : (0 <= n)) (PreH10 : (0 <= sum)) (PreH11 : (0 <= ch)) (PreH12 : (0 <= numlen)) (PreH13 : (0 <= outlen)) (PreH14 : (0 <= k)) (PreH15 : (0 <= t)) (PreH16 : (rows_well_formed_113 rows lst_size_pre )) (PreH17 : (odd_count_state_113 rows i output_rows0 )) (PreH18 : ((Zlength (output_rows0)) = i)) (PreH19 : ((Zlength (output_ptrs0)) = i)) ,
  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
|--
  EX (scratch: Z)  (output_ptrs: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data0 <> 0) ” 
  &&  “ ((Zlength ((odd_count_rows_113 (rows)))) = lst_size_pre) ” 
  &&  “ ((Zlength (output_ptrs)) = lst_size_pre) ” 
  &&  “ (problem_113_spec_z rows (odd_count_rows_113 (rows)) ) ”
  &&  (PtrArray.seg data0 0 lst_size_pre output_ptrs )
  **  (odd_count_rows_heap_113 output_ptrs (odd_count_rows_113 (rows)) )
  **  (CharArray.undef_full scratch 32 )
  **  (GlobalStrings LitMap )
).

Definition odd_count_partial_solve_wit_1 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (PreH1 : (0 <= lst_size_pre)) (PreH2 : (lst_size_pre <= 100)) (PreH3 : (rows_well_formed_113 rows lst_size_pre )) (PreH4 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH5 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH6 : (problem_113_pre_z rows )) ,
  (CharPtrArray2.full lst_pre lst_size_pre rows )
  **  (GlobalStrings LitMap )
|--
  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre <= 100) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (problem_113_pre_z rows ) ”
  &&  (CharPtrArray2.full lst_pre lst_size_pre rows )
  **  (GlobalStrings LitMap )
.

Definition odd_count_partial_solve_wit_2_pure := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= lst_size_pre)) (PreH3 : (lst_size_pre <= 100)) (PreH4 : (rows_well_formed_113 rows lst_size_pre )) (PreH5 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH6 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH7 : (problem_113_pre_z rows )) ,
  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  (CharPtrArray2.full lst_pre lst_size_pre rows )
  **  (GlobalStrings LitMap )
|--
  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ”
.

Definition odd_count_partial_solve_wit_2_aux := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= lst_size_pre)) (PreH3 : (lst_size_pre <= 100)) (PreH4 : (rows_well_formed_113 rows lst_size_pre )) (PreH5 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH6 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH7 : (problem_113_pre_z rows )) ,
  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.full lst_pre lst_size_pre rows )
  **  (GlobalStrings LitMap )
|--
  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre < INT_MAX) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre <= 100) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (problem_113_pre_z rows ) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.full lst_pre lst_size_pre rows )
  **  (GlobalStrings LitMap )
.

Definition odd_count_partial_solve_wit_2 := odd_count_partial_solve_wit_2_pure -> odd_count_partial_solve_wit_2_aux.

Definition odd_count_partial_solve_wit_3_pure := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (0 <= lst_size_pre)) (PreH4 : (lst_size_pre <= 100)) (PreH5 : (rows_well_formed_113 rows lst_size_pre )) (PreH6 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH7 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH8 : (problem_113_pre_z rows )) ,
  ((( &( "numbuf" ) )) # Ptr  |->_)
  **  (store_stringLit (LitMap (("the number of odd elements in the string i of the input."%string))) ("the number of odd elements in the string i of the input."%string) )
  **  (GlobalStrings_missing LitMap (cons (("the number of odd elements in the string i of the input."%string)) ((@nil string))) )
  **  ((( &( "tpl" ) )) # Ptr  |-> ((LitMap (("the number of odd elements in the string i of the input."%string))) + (0 * sizeof(CHAR) ) ))
  **  ((( &( "t" ) )) # Int  |-> 0)
  **  ((( &( "k" ) )) # Int  |-> 0)
  **  ((( &( "outlen" ) )) # Int  |-> 0)
  **  ((( &( "numlen" ) )) # Int  |-> 0)
  **  ((( &( "ch" ) )) # Int  |-> 0)
  **  ((( &( "sum" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> 0)
  **  ((( &( "cur" ) )) # Ptr  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (PtrArray.undef_full retval_2 lst_size_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  (CharPtrArray2.full lst_pre lst_size_pre rows )
|--
  “ (32 > 0) ” 
  &&  “ (32 < INT_MAX) ”
.

Definition odd_count_partial_solve_wit_3_aux := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (0 <= lst_size_pre)) (PreH4 : (lst_size_pre <= 100)) (PreH5 : (rows_well_formed_113 rows lst_size_pre )) (PreH6 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH7 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH8 : (problem_113_pre_z rows )) ,
  (store_stringLit (LitMap (("the number of odd elements in the string i of the input."%string))) ("the number of odd elements in the string i of the input."%string) )
  **  (GlobalStrings_missing LitMap (cons (("the number of odd elements in the string i of the input."%string)) ((@nil string))) )
  **  (PtrArray.undef_full retval_2 lst_size_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.full lst_pre lst_size_pre rows )
|--
  “ (32 > 0) ” 
  &&  “ (32 < INT_MAX) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre <= 100) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (problem_113_pre_z rows ) ”
  &&  (GlobalStrings LitMap )
  **  (PtrArray.undef_full retval_2 lst_size_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.full lst_pre lst_size_pre rows )
.

Definition odd_count_partial_solve_wit_3 := odd_count_partial_solve_wit_3_pure -> odd_count_partial_solve_wit_3_aux.

Definition odd_count_partial_solve_wit_4 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs0: (@list Z)) (output_rows0: (@list (@list Z))) (t: Z) (k: Z) (outlen: Z) (numlen: Z) (ch: Z) (sum: Z) (n: Z) (i: Z) (numbuf: Z) (out: Z) (tpl0: Z) (data0: Z)  __default__List_Z (PreH1 : (i < lst_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (data0 <> 0)) (PreH4 : (numbuf <> 0)) (PreH5 : (tpl0 <> 0)) (PreH6 : (tpl0 = (LitMap (template_literal_113)))) (PreH7 : (0 <= i)) (PreH8 : (i <= lst_size_pre)) (PreH9 : (0 <= n)) (PreH10 : (0 <= sum)) (PreH11 : (0 <= ch)) (PreH12 : (0 <= numlen)) (PreH13 : (0 <= outlen)) (PreH14 : (0 <= k)) (PreH15 : (0 <= t)) (PreH16 : (rows_well_formed_113 rows lst_size_pre )) (PreH17 : (odd_count_state_113 rows i output_rows0 )) (PreH18 : ((Zlength (output_rows0)) = i)) (PreH19 : ((Zlength (output_ptrs0)) = i)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.full lst_pre lst_size_pre rows )
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
|--
  EX (row_ptr: Z) ,
  “ (0 <= (Zlength ((Znth i rows __default__List_Z)))) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data0 <> 0) ” 
  &&  “ (numbuf <> 0) ” 
  &&  “ (tpl0 <> 0) ” 
  &&  “ (tpl0 = (LitMap (template_literal_113))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (0 <= n) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (0 <= numlen) ” 
  &&  “ (0 <= outlen) ” 
  &&  “ (0 <= k) ” 
  &&  “ (0 <= t) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (odd_count_state_113 rows i output_rows0 ) ” 
  &&  “ ((Zlength (output_rows0)) = i) ” 
  &&  “ ((Zlength (output_ptrs0)) = i) ”
  &&  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
.

Definition odd_count_partial_solve_wit_5_pure := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (cur0: Z) (data0: Z) (output_rows0: (@list (@list Z))) (output_ptrs0: (@list Z)) (tpl0: Z) (out: Z) (numbuf: Z) (n: Z) (sum: Z) (ch: Z) (numlen: Z) (outlen: Z) (k: Z) (t: Z) (i: Z) (PreH1 : (cur0 <> 0)) (PreH2 : (out <> 0)) (PreH3 : (data0 <> 0)) (PreH4 : (numbuf <> 0)) (PreH5 : (tpl0 <> 0)) (PreH6 : (tpl0 = (LitMap (template_literal_113)))) (PreH7 : (n = 0)) (PreH8 : (sum = 0)) (PreH9 : (ch = 0)) (PreH10 : (numlen = 0)) (PreH11 : (outlen = 0)) (PreH12 : (k = 0)) (PreH13 : (t = 0)) (PreH14 : (0 <= i)) (PreH15 : (i < lst_size_pre)) (PreH16 : (rows_well_formed_113 rows lst_size_pre )) (PreH17 : (odd_count_state_113 rows i output_rows0 )) (PreH18 : ((Zlength (output_rows0)) = i)) (PreH19 : ((Zlength (output_ptrs0)) = i)) (PreH20 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH21 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "data" ) )) # Ptr  |-> data0)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  (store_string cur0 (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
|--
  “ (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) ) ” 
  &&  “ ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX) ”
.

Definition odd_count_partial_solve_wit_5_aux := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (cur0: Z) (data0: Z) (output_rows0: (@list (@list Z))) (output_ptrs0: (@list Z)) (tpl0: Z) (out: Z) (numbuf: Z) (n: Z) (sum: Z) (ch: Z) (numlen: Z) (outlen: Z) (k: Z) (t: Z) (i: Z) (PreH1 : (cur0 <> 0)) (PreH2 : (out <> 0)) (PreH3 : (data0 <> 0)) (PreH4 : (numbuf <> 0)) (PreH5 : (tpl0 <> 0)) (PreH6 : (tpl0 = (LitMap (template_literal_113)))) (PreH7 : (n = 0)) (PreH8 : (sum = 0)) (PreH9 : (ch = 0)) (PreH10 : (numlen = 0)) (PreH11 : (outlen = 0)) (PreH12 : (k = 0)) (PreH13 : (t = 0)) (PreH14 : (0 <= i)) (PreH15 : (i < lst_size_pre)) (PreH16 : (rows_well_formed_113 rows lst_size_pre )) (PreH17 : (odd_count_state_113 rows i output_rows0 )) (PreH18 : ((Zlength (output_rows0)) = i)) (PreH19 : ((Zlength (output_ptrs0)) = i)) (PreH20 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH21 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  (store_string cur0 (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
|--
  “ (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) ) ” 
  &&  “ ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 )) ” 
  &&  “ (cur0 <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data0 <> 0) ” 
  &&  “ (numbuf <> 0) ” 
  &&  “ (tpl0 <> 0) ” 
  &&  “ (tpl0 = (LitMap (template_literal_113))) ” 
  &&  “ (n = 0) ” 
  &&  “ (sum = 0) ” 
  &&  “ (ch = 0) ” 
  &&  “ (numlen = 0) ” 
  &&  “ (outlen = 0) ” 
  &&  “ (k = 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (odd_count_state_113 rows i output_rows0 ) ” 
  &&  “ ((Zlength (output_rows0)) = i) ” 
  &&  “ ((Zlength (output_ptrs0)) = i) ” 
  &&  “ (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) ) ” 
  &&  “ ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX) ”
  &&  (store_string cur0 (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
.

Definition odd_count_partial_solve_wit_5 := odd_count_partial_solve_wit_5_pure -> odd_count_partial_solve_wit_5_aux.

Definition odd_count_partial_solve_wit_6_pure := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (cur0: Z) (data0: Z) (output_rows0: (@list (@list Z))) (output_ptrs0: (@list Z)) (tpl0: Z) (out: Z) (numbuf: Z) (i: Z) (ch: Z) (numlen: Z) (outlen: Z) (k: Z) (t: Z) (n: Z) (sum: Z) (PreH1 : (cur0 <> 0)) (PreH2 : (out <> 0)) (PreH3 : (data0 <> 0)) (PreH4 : (numbuf <> 0)) (PreH5 : (tpl0 <> 0)) (PreH6 : (tpl0 = (LitMap (template_literal_113)))) (PreH7 : (0 <= i)) (PreH8 : (i < lst_size_pre)) (PreH9 : (0 <= ch)) (PreH10 : (numlen = 0)) (PreH11 : (outlen = 0)) (PreH12 : (k = 0)) (PreH13 : (t = 0)) (PreH14 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH15 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH16 : (rows_well_formed_113 rows lst_size_pre )) (PreH17 : (odd_count_state_113 rows i output_rows0 )) (PreH18 : ((Zlength (output_rows0)) = i)) (PreH19 : ((Zlength (output_ptrs0)) = i)) (PreH20 : (0 <= sum)) (PreH21 : (((Zlength ((decimal_digits_113 (sum)))) + 1 ) < 32)) ,
  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "data" ) )) # Ptr  |-> data0)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  (store_string cur0 (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
|--
  “ (0 <= sum) ” 
  &&  “ (sum < INT_MAX) ” 
  &&  “ (((Zlength ((decimal_digits_113 (sum)))) + 1 ) < 32) ” 
  &&  “ ((odd_digit_count_row_113 ((row_at_113 ((Zlength (output_rows0))) (rows)))) < INT_MAX) ”
) \/
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (cur0: Z) (data0: Z) (output_rows0: (@list (@list Z))) (output_ptrs0: (@list Z)) (tpl0: Z) (out: Z) (numbuf: Z) (i: Z) (ch: Z) (numlen: Z) (outlen: Z) (k: Z) (t: Z) (n: Z) (sum: Z) (PreH1 : (sum <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : (t <= INT_MAX)) (PreH4 : (k <= INT_MAX)) (PreH5 : (outlen <= INT_MAX)) (PreH6 : (numlen <= INT_MAX)) (PreH7 : (ch <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (lst_size_pre <= INT_MAX)) (PreH10 : (sum >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (t >= INT_MIN)) (PreH13 : (k >= INT_MIN)) (PreH14 : (outlen >= INT_MIN)) (PreH15 : (numlen >= INT_MIN)) (PreH16 : (ch >= INT_MIN)) (PreH17 : (i >= INT_MIN)) (PreH18 : (lst_size_pre >= INT_MIN)) (PreH19 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH20 : (cur0 <> 0)) (PreH21 : (out <> 0)) (PreH22 : (data0 <> 0)) (PreH23 : (numbuf <> 0)) (PreH24 : (tpl0 <> 0)) (PreH25 : (tpl0 = (LitMap (template_literal_113)))) (PreH26 : (0 <= i)) (PreH27 : (i < lst_size_pre)) (PreH28 : (0 <= ch)) (PreH29 : (numlen = 0)) (PreH30 : (outlen = 0)) (PreH31 : (k = 0)) (PreH32 : (t = 0)) (PreH33 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH34 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH35 : (rows_well_formed_113 rows lst_size_pre )) (PreH36 : (odd_count_state_113 rows i output_rows0 )) (PreH37 : ((Zlength (output_rows0)) = i)) (PreH38 : ((Zlength (output_ptrs0)) = i)) (PreH39 : (0 <= sum)) (PreH40 : (((Zlength ((decimal_digits_113 (sum)))) + 1 ) < 32)) ,
  (CharArray.full cur0 ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "data" ) )) # Ptr  |-> data0)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
|--
  “ ((odd_digit_count_row_113 ((row_at_113 ((Zlength (output_rows0))) (rows)))) < INT_MAX) ” 
  &&  “ (sum < INT_MAX) ”
).

Definition odd_count_partial_solve_wit_6_pure_split_goal_1 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (cur0: Z) (data0: Z) (output_rows0: (@list (@list Z))) (output_ptrs0: (@list Z)) (tpl0: Z) (out: Z) (numbuf: Z) (i: Z) (ch: Z) (numlen: Z) (outlen: Z) (k: Z) (t: Z) (n: Z) (sum: Z) (PreH1 : (sum <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : (t <= INT_MAX)) (PreH4 : (k <= INT_MAX)) (PreH5 : (outlen <= INT_MAX)) (PreH6 : (numlen <= INT_MAX)) (PreH7 : (ch <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (lst_size_pre <= INT_MAX)) (PreH10 : (sum >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (t >= INT_MIN)) (PreH13 : (k >= INT_MIN)) (PreH14 : (outlen >= INT_MIN)) (PreH15 : (numlen >= INT_MIN)) (PreH16 : (ch >= INT_MIN)) (PreH17 : (i >= INT_MIN)) (PreH18 : (lst_size_pre >= INT_MIN)) (PreH19 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH20 : (cur0 <> 0)) (PreH21 : (out <> 0)) (PreH22 : (data0 <> 0)) (PreH23 : (numbuf <> 0)) (PreH24 : (tpl0 <> 0)) (PreH25 : (tpl0 = (LitMap (template_literal_113)))) (PreH26 : (0 <= i)) (PreH27 : (i < lst_size_pre)) (PreH28 : (0 <= ch)) (PreH29 : (numlen = 0)) (PreH30 : (outlen = 0)) (PreH31 : (k = 0)) (PreH32 : (t = 0)) (PreH33 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH34 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH35 : (rows_well_formed_113 rows lst_size_pre )) (PreH36 : (odd_count_state_113 rows i output_rows0 )) (PreH37 : ((Zlength (output_rows0)) = i)) (PreH38 : ((Zlength (output_ptrs0)) = i)) (PreH39 : (0 <= sum)) (PreH40 : (((Zlength ((decimal_digits_113 (sum)))) + 1 ) < 32)) ,
  (CharArray.full cur0 ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "data" ) )) # Ptr  |-> data0)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
|--
  “ ((odd_digit_count_row_113 ((row_at_113 ((Zlength (output_rows0))) (rows)))) < INT_MAX) ”
.

Definition odd_count_partial_solve_wit_6_pure_split_goal_2 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (cur0: Z) (data0: Z) (output_rows0: (@list (@list Z))) (output_ptrs0: (@list Z)) (tpl0: Z) (out: Z) (numbuf: Z) (i: Z) (ch: Z) (numlen: Z) (outlen: Z) (k: Z) (t: Z) (n: Z) (sum: Z) (PreH1 : (sum <= INT_MAX)) (PreH2 : (n <= INT_MAX)) (PreH3 : (t <= INT_MAX)) (PreH4 : (k <= INT_MAX)) (PreH5 : (outlen <= INT_MAX)) (PreH6 : (numlen <= INT_MAX)) (PreH7 : (ch <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (lst_size_pre <= INT_MAX)) (PreH10 : (sum >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (t >= INT_MIN)) (PreH13 : (k >= INT_MIN)) (PreH14 : (outlen >= INT_MIN)) (PreH15 : (numlen >= INT_MIN)) (PreH16 : (ch >= INT_MIN)) (PreH17 : (i >= INT_MIN)) (PreH18 : (lst_size_pre >= INT_MIN)) (PreH19 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH20 : (cur0 <> 0)) (PreH21 : (out <> 0)) (PreH22 : (data0 <> 0)) (PreH23 : (numbuf <> 0)) (PreH24 : (tpl0 <> 0)) (PreH25 : (tpl0 = (LitMap (template_literal_113)))) (PreH26 : (0 <= i)) (PreH27 : (i < lst_size_pre)) (PreH28 : (0 <= ch)) (PreH29 : (numlen = 0)) (PreH30 : (outlen = 0)) (PreH31 : (k = 0)) (PreH32 : (t = 0)) (PreH33 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH34 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH35 : (rows_well_formed_113 rows lst_size_pre )) (PreH36 : (odd_count_state_113 rows i output_rows0 )) (PreH37 : ((Zlength (output_rows0)) = i)) (PreH38 : ((Zlength (output_ptrs0)) = i)) (PreH39 : (0 <= sum)) (PreH40 : (((Zlength ((decimal_digits_113 (sum)))) + 1 ) < 32)) ,
  (CharArray.full cur0 ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "data" ) )) # Ptr  |-> data0)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
|--
  “ (sum < INT_MAX) ”
.

Definition odd_count_partial_solve_wit_6_aux := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (cur0: Z) (data0: Z) (output_rows0: (@list (@list Z))) (output_ptrs0: (@list Z)) (tpl0: Z) (out: Z) (numbuf: Z) (i: Z) (ch: Z) (numlen: Z) (outlen: Z) (k: Z) (t: Z) (n: Z) (sum: Z) (PreH1 : (cur0 <> 0)) (PreH2 : (out <> 0)) (PreH3 : (data0 <> 0)) (PreH4 : (numbuf <> 0)) (PreH5 : (tpl0 <> 0)) (PreH6 : (tpl0 = (LitMap (template_literal_113)))) (PreH7 : (0 <= i)) (PreH8 : (i < lst_size_pre)) (PreH9 : (0 <= ch)) (PreH10 : (numlen = 0)) (PreH11 : (outlen = 0)) (PreH12 : (k = 0)) (PreH13 : (t = 0)) (PreH14 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH15 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH16 : (rows_well_formed_113 rows lst_size_pre )) (PreH17 : (odd_count_state_113 rows i output_rows0 )) (PreH18 : ((Zlength (output_rows0)) = i)) (PreH19 : ((Zlength (output_ptrs0)) = i)) (PreH20 : (0 <= sum)) (PreH21 : (((Zlength ((decimal_digits_113 (sum)))) + 1 ) < 32)) ,
  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  (store_string cur0 (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
|--
  “ (0 <= sum) ” 
  &&  “ (sum < INT_MAX) ” 
  &&  “ (((Zlength ((decimal_digits_113 (sum)))) + 1 ) < 32) ” 
  &&  “ ((odd_digit_count_row_113 ((row_at_113 ((Zlength (output_rows0))) (rows)))) < INT_MAX) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 )) ” 
  &&  “ (cur0 <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data0 <> 0) ” 
  &&  “ (numbuf <> 0) ” 
  &&  “ (tpl0 <> 0) ” 
  &&  “ (tpl0 = (LitMap (template_literal_113))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (numlen = 0) ” 
  &&  “ (outlen = 0) ” 
  &&  “ (k = 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (odd_count_state_113 rows i output_rows0 ) ” 
  &&  “ ((Zlength (output_rows0)) = i) ” 
  &&  “ ((Zlength (output_ptrs0)) = i) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (((Zlength ((decimal_digits_113 (sum)))) + 1 ) < 32) ”
  &&  (CharArray.undef_full numbuf 32 )
  **  (CharArray.full cur0 ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (GlobalStrings LitMap )
.

Definition odd_count_partial_solve_wit_6 := odd_count_partial_solve_wit_6_pure -> odd_count_partial_solve_wit_6_aux.

Definition odd_count_partial_solve_wit_7_pure := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (cur0: Z) (data0: Z) (output_rows0: (@list (@list Z))) (output_ptrs0: (@list Z)) (tpl0: Z) (digits0: (@list Z)) (out: Z) (numbuf: Z) (i: Z) (ch: Z) (numlen: Z) (outlen: Z) (k: Z) (t: Z) (n: Z) (sum: Z) (PreH1 : (cur0 <> 0)) (PreH2 : (out <> 0)) (PreH3 : (data0 <> 0)) (PreH4 : (numbuf <> 0)) (PreH5 : (tpl0 <> 0)) (PreH6 : (tpl0 = (LitMap (template_literal_113)))) (PreH7 : (0 <= i)) (PreH8 : (i < lst_size_pre)) (PreH9 : (0 <= ch)) (PreH10 : (0 <= numlen)) (PreH11 : (0 <= outlen)) (PreH12 : (0 <= k)) (PreH13 : (0 <= t)) (PreH14 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH15 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH16 : (digits0 = (decimal_digits_113 (sum)))) (PreH17 : (numlen = (Zlength (digits0)))) (PreH18 : (((Zlength ((decimal_digits_113 (sum)))) + 1 ) < 32)) (PreH19 : (rows_well_formed_113 rows lst_size_pre )) (PreH20 : (odd_count_state_113 rows i output_rows0 )) (PreH21 : ((Zlength (output_rows0)) = i)) (PreH22 : ((Zlength (output_ptrs0)) = i)) ,
  ((( &( "row_out" ) )) # Ptr  |->_)
  **  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "data" ) )) # Ptr  |-> data0)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> (56 + (4 * (numlen - 1 ) ) ))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  (store_string cur0 (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.full numbuf numlen digits0 )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (GlobalStrings LitMap )
|--
  “ (((56 + (4 * (numlen - 1 ) ) ) + 1 ) > 0) ” 
  &&  “ (((56 + (4 * (numlen - 1 ) ) ) + 1 ) < INT_MAX) ”
.

Definition odd_count_partial_solve_wit_7_aux := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (cur0: Z) (data0: Z) (output_rows0: (@list (@list Z))) (output_ptrs0: (@list Z)) (tpl0: Z) (digits0: (@list Z)) (out: Z) (numbuf: Z) (i: Z) (ch: Z) (numlen: Z) (outlen: Z) (k: Z) (t: Z) (n: Z) (sum: Z) (PreH1 : (cur0 <> 0)) (PreH2 : (out <> 0)) (PreH3 : (data0 <> 0)) (PreH4 : (numbuf <> 0)) (PreH5 : (tpl0 <> 0)) (PreH6 : (tpl0 = (LitMap (template_literal_113)))) (PreH7 : (0 <= i)) (PreH8 : (i < lst_size_pre)) (PreH9 : (0 <= ch)) (PreH10 : (0 <= numlen)) (PreH11 : (0 <= outlen)) (PreH12 : (0 <= k)) (PreH13 : (0 <= t)) (PreH14 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH15 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH16 : (digits0 = (decimal_digits_113 (sum)))) (PreH17 : (numlen = (Zlength (digits0)))) (PreH18 : (((Zlength ((decimal_digits_113 (sum)))) + 1 ) < 32)) (PreH19 : (rows_well_formed_113 rows lst_size_pre )) (PreH20 : (odd_count_state_113 rows i output_rows0 )) (PreH21 : ((Zlength (output_rows0)) = i)) (PreH22 : ((Zlength (output_ptrs0)) = i)) ,
  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  (store_string cur0 (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.full numbuf numlen digits0 )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (GlobalStrings LitMap )
|--
  “ (((56 + (4 * (numlen - 1 ) ) ) + 1 ) > 0) ” 
  &&  “ (((56 + (4 * (numlen - 1 ) ) ) + 1 ) < INT_MAX) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 )) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (cur0 <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data0 <> 0) ” 
  &&  “ (numbuf <> 0) ” 
  &&  “ (tpl0 <> 0) ” 
  &&  “ (tpl0 = (LitMap (template_literal_113))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (0 <= numlen) ” 
  &&  “ (0 <= outlen) ” 
  &&  “ (0 <= k) ” 
  &&  “ (0 <= t) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (digits0 = (decimal_digits_113 (sum))) ” 
  &&  “ (numlen = (Zlength (digits0))) ” 
  &&  “ (((Zlength ((decimal_digits_113 (sum)))) + 1 ) < 32) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (odd_count_state_113 rows i output_rows0 ) ” 
  &&  “ ((Zlength (output_rows0)) = i) ” 
  &&  “ ((Zlength (output_ptrs0)) = i) ”
  &&  (CharArray.full cur0 ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.full numbuf numlen digits0 )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (GlobalStrings LitMap )
.

Definition odd_count_partial_solve_wit_7 := odd_count_partial_solve_wit_7_pure -> odd_count_partial_solve_wit_7_aux.

Definition odd_count_partial_solve_wit_8_pure := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (cur0: Z) (data0: Z) (output_rows0: (@list (@list Z))) (output_ptrs0: (@list Z)) (digits0: (@list Z)) (out_l0: (@list Z)) (tpl0: Z) (out: Z) (numbuf: Z) (row_out: Z) (i: Z) (ch: Z) (t: Z) (n: Z) (sum: Z) (numlen: Z) (outlen: Z) (k: Z) (PreH1 : (cur0 <> 0)) (PreH2 : (out <> 0)) (PreH3 : (data0 <> 0)) (PreH4 : (numbuf <> 0)) (PreH5 : (row_out <> 0)) (PreH6 : (tpl0 <> 0)) (PreH7 : (tpl0 = (LitMap (template_literal_113)))) (PreH8 : (0 <= i)) (PreH9 : (i < lst_size_pre)) (PreH10 : (0 <= ch)) (PreH11 : (ch = 105)) (PreH12 : (0 <= t)) (PreH13 : (t < template_len_113)) (PreH14 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH15 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH16 : (digits0 = (decimal_digits_113 (sum)))) (PreH17 : (numlen = (Zlength (digits0)))) (PreH18 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH19 : ((Zlength ((replace_i_payload_113 (template_payload_113) (digits0)))) = outlen)) (PreH20 : ((k + numlen ) <= (outlen + 1 ))) (PreH21 : (0 <= numlen)) (PreH22 : (numlen < INT_MAX)) (PreH23 : (all_ascii digits0 )) (PreH24 : (template_fill_state_113 t digits0 k out_l0 )) (PreH25 : (rows_well_formed_113 rows lst_size_pre )) (PreH26 : (odd_count_state_113 rows i output_rows0 )) (PreH27 : ((Zlength (output_rows0)) = i)) (PreH28 : ((Zlength (output_ptrs0)) = i)) ,
  ((( &( "cur" ) )) # Ptr  |-> cur0)
  **  ((( &( "data" ) )) # Ptr  |-> data0)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl0)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  (store_string cur0 (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.full numbuf numlen digits0 )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full row_out k out_l0 )
  **  (CharArray.undef_full (row_out + (k * sizeof(CHAR) ) ) numlen )
  **  (CharArray.undef_seg row_out (k + numlen ) (outlen + 1 ) )
  **  (store_stringLit tpl0 template_literal_113 )
  **  (GlobalStrings LitMap )
|--
  “ (all_ascii (decimal_digits_113 (sum)) ) ” 
  &&  “ ((Zlength ((decimal_digits_113 (sum)))) = numlen) ” 
  &&  “ (0 <= numlen) ” 
  &&  “ (numlen < INT_MAX) ”
.

Definition odd_count_partial_solve_wit_8_aux := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (cur0: Z) (data0: Z) (output_rows0: (@list (@list Z))) (output_ptrs0: (@list Z)) (digits0: (@list Z)) (out_l0: (@list Z)) (tpl0: Z) (out: Z) (numbuf: Z) (row_out: Z) (i: Z) (ch: Z) (t: Z) (n: Z) (sum: Z) (numlen: Z) (outlen: Z) (k: Z) (PreH1 : (cur0 <> 0)) (PreH2 : (out <> 0)) (PreH3 : (data0 <> 0)) (PreH4 : (numbuf <> 0)) (PreH5 : (row_out <> 0)) (PreH6 : (tpl0 <> 0)) (PreH7 : (tpl0 = (LitMap (template_literal_113)))) (PreH8 : (0 <= i)) (PreH9 : (i < lst_size_pre)) (PreH10 : (0 <= ch)) (PreH11 : (ch = 105)) (PreH12 : (0 <= t)) (PreH13 : (t < template_len_113)) (PreH14 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH15 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH16 : (digits0 = (decimal_digits_113 (sum)))) (PreH17 : (numlen = (Zlength (digits0)))) (PreH18 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH19 : ((Zlength ((replace_i_payload_113 (template_payload_113) (digits0)))) = outlen)) (PreH20 : ((k + numlen ) <= (outlen + 1 ))) (PreH21 : (0 <= numlen)) (PreH22 : (numlen < INT_MAX)) (PreH23 : (all_ascii digits0 )) (PreH24 : (template_fill_state_113 t digits0 k out_l0 )) (PreH25 : (rows_well_formed_113 rows lst_size_pre )) (PreH26 : (odd_count_state_113 rows i output_rows0 )) (PreH27 : ((Zlength (output_rows0)) = i)) (PreH28 : ((Zlength (output_ptrs0)) = i)) ,
  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  (store_string cur0 (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.full numbuf numlen digits0 )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full row_out k out_l0 )
  **  (CharArray.undef_full (row_out + (k * sizeof(CHAR) ) ) numlen )
  **  (CharArray.undef_seg row_out (k + numlen ) (outlen + 1 ) )
  **  (store_stringLit tpl0 template_literal_113 )
  **  (GlobalStrings LitMap )
|--
  “ (all_ascii (decimal_digits_113 (sum)) ) ” 
  &&  “ ((Zlength ((decimal_digits_113 (sum)))) = numlen) ” 
  &&  “ (0 <= numlen) ” 
  &&  “ (numlen < INT_MAX) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 )) ” 
  &&  “ (0 <= k) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (cur0 <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data0 <> 0) ” 
  &&  “ (numbuf <> 0) ” 
  &&  “ (row_out <> 0) ” 
  &&  “ (tpl0 <> 0) ” 
  &&  “ (tpl0 = (LitMap (template_literal_113))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch = 105) ” 
  &&  “ (0 <= t) ” 
  &&  “ (t < template_len_113) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (digits0 = (decimal_digits_113 (sum))) ” 
  &&  “ (numlen = (Zlength (digits0))) ” 
  &&  “ (outlen = (56 + (4 * (numlen - 1 ) ) )) ” 
  &&  “ ((Zlength ((replace_i_payload_113 (template_payload_113) (digits0)))) = outlen) ” 
  &&  “ ((k + numlen ) <= (outlen + 1 )) ” 
  &&  “ (0 <= numlen) ” 
  &&  “ (numlen < INT_MAX) ” 
  &&  “ (all_ascii digits0 ) ” 
  &&  “ (template_fill_state_113 t digits0 k out_l0 ) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (odd_count_state_113 rows i output_rows0 ) ” 
  &&  “ ((Zlength (output_rows0)) = i) ” 
  &&  “ ((Zlength (output_ptrs0)) = i) ”
  &&  (CharArray.undef_full (row_out + (k * sizeof(CHAR) ) ) numlen )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
  **  (CharArray.full cur0 ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full row_out k out_l0 )
  **  (CharArray.undef_seg row_out (k + numlen ) (outlen + 1 ) )
  **  (store_stringLit tpl0 template_literal_113 )
.

Definition odd_count_partial_solve_wit_8 := odd_count_partial_solve_wit_8_pure -> odd_count_partial_solve_wit_8_aux.

Definition odd_count_partial_solve_wit_9 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (cur0: Z) (data0: Z) (output_rows0: (@list (@list Z))) (output_ptrs0: (@list Z)) (digits0: (@list Z)) (out_l0: (@list Z)) (tpl0: Z) (out: Z) (numbuf: Z) (row_out: Z) (i: Z) (ch: Z) (t: Z) (n: Z) (sum: Z) (numlen: Z) (outlen: Z) (k: Z) (PreH1 : (cur0 <> 0)) (PreH2 : (out <> 0)) (PreH3 : (data0 <> 0)) (PreH4 : (numbuf <> 0)) (PreH5 : (row_out <> 0)) (PreH6 : (tpl0 <> 0)) (PreH7 : (tpl0 = (LitMap (template_literal_113)))) (PreH8 : (0 <= i)) (PreH9 : (i < lst_size_pre)) (PreH10 : (0 <= ch)) (PreH11 : (ch <> 105)) (PreH12 : (0 <= t)) (PreH13 : (t < template_len_113)) (PreH14 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH15 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH16 : (digits0 = (decimal_digits_113 (sum)))) (PreH17 : (numlen = (Zlength (digits0)))) (PreH18 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH19 : ((Zlength ((replace_i_payload_113 (template_payload_113) (digits0)))) = outlen)) (PreH20 : ((k + 1 ) <= (outlen + 1 ))) (PreH21 : (template_fill_state_113 t digits0 k out_l0 )) (PreH22 : (rows_well_formed_113 rows lst_size_pre )) (PreH23 : (odd_count_state_113 rows i output_rows0 )) (PreH24 : ((Zlength (output_rows0)) = i)) (PreH25 : ((Zlength (output_ptrs0)) = i)) ,
  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  (store_string cur0 (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.full numbuf numlen digits0 )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full row_out k out_l0 )
  **  (CharArray.undef_seg row_out k (outlen + 1 ) )
  **  (store_stringLit tpl0 template_literal_113 )
  **  (GlobalStrings LitMap )
|--
  “ (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 )) ” 
  &&  “ (0 <= k) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (0 <= numlen) ” 
  &&  “ (cur0 <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data0 <> 0) ” 
  &&  “ (numbuf <> 0) ” 
  &&  “ (row_out <> 0) ” 
  &&  “ (tpl0 <> 0) ” 
  &&  “ (tpl0 = (LitMap (template_literal_113))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <> 105) ” 
  &&  “ (0 <= t) ” 
  &&  “ (t < template_len_113) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (digits0 = (decimal_digits_113 (sum))) ” 
  &&  “ (numlen = (Zlength (digits0))) ” 
  &&  “ (outlen = (56 + (4 * (numlen - 1 ) ) )) ” 
  &&  “ ((Zlength ((replace_i_payload_113 (template_payload_113) (digits0)))) = outlen) ” 
  &&  “ ((k + 1 ) <= (outlen + 1 )) ” 
  &&  “ (template_fill_state_113 t digits0 k out_l0 ) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (odd_count_state_113 rows i output_rows0 ) ” 
  &&  “ ((Zlength (output_rows0)) = i) ” 
  &&  “ ((Zlength (output_ptrs0)) = i) ”
  &&  (((row_out + (k * sizeof(CHAR) ) )) # Char  |->_)
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
  **  (CharArray.full cur0 ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  (CharArray.undef_missing_i row_out k k (outlen + 1 ) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.full numbuf numlen digits0 )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full row_out k out_l0 )
  **  (store_stringLit tpl0 template_literal_113 )
.

Definition odd_count_partial_solve_wit_10 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (cur0: Z) (data0: Z) (output_rows0: (@list (@list Z))) (output_ptrs0: (@list Z)) (digits0: (@list Z)) (out_l0: (@list Z)) (tpl0: Z) (out: Z) (numbuf: Z) (row_out: Z) (i: Z) (ch: Z) (n: Z) (sum: Z) (numlen: Z) (outlen: Z) (k: Z) (PreH1 : (cur0 <> 0)) (PreH2 : (out <> 0)) (PreH3 : (data0 <> 0)) (PreH4 : (numbuf <> 0)) (PreH5 : (row_out <> 0)) (PreH6 : (tpl0 <> 0)) (PreH7 : (tpl0 = (LitMap (template_literal_113)))) (PreH8 : (0 <= i)) (PreH9 : (i < lst_size_pre)) (PreH10 : (0 <= ch)) (PreH11 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH12 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH13 : (digits0 = (decimal_digits_113 (sum)))) (PreH14 : (numlen = (Zlength (digits0)))) (PreH15 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH16 : (out_l0 = (replace_i_payload_113 (template_payload_113) (digits0)))) (PreH17 : (k = (Zlength (out_l0)))) (PreH18 : (k = outlen)) (PreH19 : ((k + 1 ) <= (outlen + 1 ))) (PreH20 : ((outlen + 1 ) < INT_MAX)) (PreH21 : (rows_well_formed_113 rows lst_size_pre )) (PreH22 : (odd_count_state_113 rows i output_rows0 )) (PreH23 : ((Zlength (output_rows0)) = i)) (PreH24 : ((Zlength (output_ptrs0)) = i)) ,
  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  (store_string cur0 (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.undef_full numbuf 32 )
  **  (CharArray.full row_out k out_l0 )
  **  (CharArray.undef_seg row_out k (outlen + 1 ) )
  **  (store_stringLit tpl0 template_literal_113 )
  **  (GlobalStrings LitMap )
|--
  “ (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 )) ” 
  &&  “ (0 <= k) ” 
  &&  “ (cur0 <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data0 <> 0) ” 
  &&  “ (numbuf <> 0) ” 
  &&  “ (row_out <> 0) ” 
  &&  “ (tpl0 <> 0) ” 
  &&  “ (tpl0 = (LitMap (template_literal_113))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (digits0 = (decimal_digits_113 (sum))) ” 
  &&  “ (numlen = (Zlength (digits0))) ” 
  &&  “ (outlen = (56 + (4 * (numlen - 1 ) ) )) ” 
  &&  “ (out_l0 = (replace_i_payload_113 (template_payload_113) (digits0))) ” 
  &&  “ (k = (Zlength (out_l0))) ” 
  &&  “ (k = outlen) ” 
  &&  “ ((k + 1 ) <= (outlen + 1 )) ” 
  &&  “ ((outlen + 1 ) < INT_MAX) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (odd_count_state_113 rows i output_rows0 ) ” 
  &&  “ ((Zlength (output_rows0)) = i) ” 
  &&  “ ((Zlength (output_ptrs0)) = i) ”
  &&  (((row_out + (k * sizeof(CHAR) ) )) # Char  |->_)
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
  **  (CharArray.full cur0 ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  (CharArray.undef_missing_i row_out k k (outlen + 1 ) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.undef_full numbuf 32 )
  **  (CharArray.full row_out k out_l0 )
  **  (store_stringLit tpl0 template_literal_113 )
.

Definition odd_count_partial_solve_wit_11 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (cur0: Z) (data0: Z) (output_rows0: (@list (@list Z))) (output_ptrs0: (@list Z)) (digits0: (@list Z)) (out_l0: (@list Z)) (tpl0: Z) (out: Z) (numbuf: Z) (row_out: Z) (i: Z) (ch: Z) (sum: Z) (numlen: Z) (outlen: Z) (k: Z) (PreH1 : (cur0 <> 0)) (PreH2 : (out <> 0)) (PreH3 : (data0 <> 0)) (PreH4 : (numbuf <> 0)) (PreH5 : (row_out <> 0)) (PreH6 : (tpl0 <> 0)) (PreH7 : (tpl0 = (LitMap (template_literal_113)))) (PreH8 : (0 <= i)) (PreH9 : (i < lst_size_pre)) (PreH10 : (0 <= ch)) (PreH11 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH12 : (digits0 = (decimal_digits_113 (sum)))) (PreH13 : (numlen = (Zlength (digits0)))) (PreH14 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH15 : (out_l0 = (replace_i_payload_113 (template_payload_113) (digits0)))) (PreH16 : (k = outlen)) (PreH17 : ((k + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))))) (PreH18 : (rows_well_formed_113 rows lst_size_pre )) (PreH19 : (odd_count_state_113 rows i output_rows0 )) (PreH20 : ((Zlength (output_rows0)) = i)) (PreH21 : ((Zlength (output_ptrs0)) = i)) ,
  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  (store_string cur0 (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (PtrArray.undef_seg data0 i lst_size_pre )
  **  (CharArray.undef_full numbuf 32 )
  **  (CharArray.full row_out (k + 1 ) (odd_count_row_113 ((row_at_113 (i) (rows)))) )
  **  (GlobalStrings LitMap )
|--
  “ (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 )) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ (cur0 <> 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data0 <> 0) ” 
  &&  “ (numbuf <> 0) ” 
  &&  “ (row_out <> 0) ” 
  &&  “ (tpl0 <> 0) ” 
  &&  “ (tpl0 = (LitMap (template_literal_113))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (digits0 = (decimal_digits_113 (sum))) ” 
  &&  “ (numlen = (Zlength (digits0))) ” 
  &&  “ (outlen = (56 + (4 * (numlen - 1 ) ) )) ” 
  &&  “ (out_l0 = (replace_i_payload_113 (template_payload_113) (digits0))) ” 
  &&  “ (k = outlen) ” 
  &&  “ ((k + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (odd_count_state_113 rows i output_rows0 ) ” 
  &&  “ ((Zlength (output_rows0)) = i) ” 
  &&  “ ((Zlength (output_ptrs0)) = i) ”
  &&  (((data0 + (i * sizeof(PTR) ) )) # Ptr  |->_)
  **  (PtrArray.undef_seg data0 (i + 1 ) lst_size_pre )
  **  (CharArray.full cur0 ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur0 rows )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data0)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data0 0 i output_ptrs0 )
  **  (odd_count_rows_heap_113 output_ptrs0 output_rows0 )
  **  (CharArray.undef_full numbuf 32 )
  **  (CharArray.full row_out (k + 1 ) (odd_count_row_113 ((row_at_113 (i) (rows)))) )
  **  (GlobalStrings LitMap )
.

Module Type VC_Correct.

Include ptr_array2_Strategy_Correct.
Include char_array_Strategy_Correct.
Include string_Strategy_Correct.

Axiom proof_of_odd_count_safety_wit_1 : odd_count_safety_wit_1.
Axiom proof_of_odd_count_safety_wit_2 : odd_count_safety_wit_2.
Axiom proof_of_odd_count_safety_wit_3 : odd_count_safety_wit_3.
Axiom proof_of_odd_count_safety_wit_4 : odd_count_safety_wit_4.
Axiom proof_of_odd_count_safety_wit_5 : odd_count_safety_wit_5.
Axiom proof_of_odd_count_safety_wit_6 : odd_count_safety_wit_6.
Axiom proof_of_odd_count_safety_wit_7 : odd_count_safety_wit_7.
Axiom proof_of_odd_count_safety_wit_8 : odd_count_safety_wit_8.
Axiom proof_of_odd_count_safety_wit_9 : odd_count_safety_wit_9.
Axiom proof_of_odd_count_safety_wit_10 : odd_count_safety_wit_10.
Axiom proof_of_odd_count_safety_wit_11 : odd_count_safety_wit_11.
Axiom proof_of_odd_count_safety_wit_12 : odd_count_safety_wit_12.
Axiom proof_of_odd_count_safety_wit_13 : odd_count_safety_wit_13.
Axiom proof_of_odd_count_safety_wit_14 : odd_count_safety_wit_14.
Axiom proof_of_odd_count_safety_wit_15 : odd_count_safety_wit_15.
Axiom proof_of_odd_count_safety_wit_16 : odd_count_safety_wit_16.
Axiom proof_of_odd_count_safety_wit_17 : odd_count_safety_wit_17.
Axiom proof_of_odd_count_safety_wit_18 : odd_count_safety_wit_18.
Axiom proof_of_odd_count_safety_wit_19 : odd_count_safety_wit_19.
Axiom proof_of_odd_count_safety_wit_20 : odd_count_safety_wit_20.
Axiom proof_of_odd_count_safety_wit_21 : odd_count_safety_wit_21.
Axiom proof_of_odd_count_safety_wit_22 : odd_count_safety_wit_22.
Axiom proof_of_odd_count_safety_wit_23 : odd_count_safety_wit_23.
Axiom proof_of_odd_count_safety_wit_24 : odd_count_safety_wit_24.
Axiom proof_of_odd_count_safety_wit_25 : odd_count_safety_wit_25.
Axiom proof_of_odd_count_safety_wit_26 : odd_count_safety_wit_26.
Axiom proof_of_odd_count_safety_wit_27 : odd_count_safety_wit_27.
Axiom proof_of_odd_count_safety_wit_28 : odd_count_safety_wit_28.
Axiom proof_of_odd_count_safety_wit_29 : odd_count_safety_wit_29.
Axiom proof_of_odd_count_safety_wit_30 : odd_count_safety_wit_30.
Axiom proof_of_odd_count_safety_wit_31 : odd_count_safety_wit_31.
Axiom proof_of_odd_count_safety_wit_32 : odd_count_safety_wit_32.
Axiom proof_of_odd_count_safety_wit_33 : odd_count_safety_wit_33.
Axiom proof_of_odd_count_safety_wit_34 : odd_count_safety_wit_34.
Axiom proof_of_odd_count_safety_wit_35 : odd_count_safety_wit_35.
Axiom proof_of_odd_count_safety_wit_36 : odd_count_safety_wit_36.
Axiom proof_of_odd_count_safety_wit_37 : odd_count_safety_wit_37.
Axiom proof_of_odd_count_safety_wit_38 : odd_count_safety_wit_38.
Axiom proof_of_odd_count_safety_wit_39 : odd_count_safety_wit_39.
Axiom proof_of_odd_count_safety_wit_40 : odd_count_safety_wit_40.
Axiom proof_of_odd_count_safety_wit_41 : odd_count_safety_wit_41.
Axiom proof_of_odd_count_safety_wit_42 : odd_count_safety_wit_42.
Axiom proof_of_odd_count_safety_wit_43 : odd_count_safety_wit_43.
Axiom proof_of_odd_count_safety_wit_44 : odd_count_safety_wit_44.
Axiom proof_of_odd_count_safety_wit_45 : odd_count_safety_wit_45.
Axiom proof_of_odd_count_entail_wit_1 : odd_count_entail_wit_1.
Axiom proof_of_odd_count_entail_wit_2 : odd_count_entail_wit_2.
Axiom proof_of_odd_count_entail_wit_3 : odd_count_entail_wit_3.
Axiom proof_of_odd_count_entail_wit_4_1 : odd_count_entail_wit_4_1.
Axiom proof_of_odd_count_entail_wit_4_2 : odd_count_entail_wit_4_2.
Axiom proof_of_odd_count_entail_wit_4_3 : odd_count_entail_wit_4_3.
Axiom proof_of_odd_count_entail_wit_4_4 : odd_count_entail_wit_4_4.
Axiom proof_of_odd_count_entail_wit_5 : odd_count_entail_wit_5.
Axiom proof_of_odd_count_entail_wit_6 : odd_count_entail_wit_6.
Axiom proof_of_odd_count_entail_wit_7 : odd_count_entail_wit_7.
Axiom proof_of_odd_count_entail_wit_8 : odd_count_entail_wit_8.
Axiom proof_of_odd_count_entail_wit_9 : odd_count_entail_wit_9.
Axiom proof_of_odd_count_entail_wit_10 : odd_count_entail_wit_10.
Axiom proof_of_odd_count_entail_wit_11_1 : odd_count_entail_wit_11_1.
Axiom proof_of_odd_count_entail_wit_11_2 : odd_count_entail_wit_11_2.
Axiom proof_of_odd_count_entail_wit_12 : odd_count_entail_wit_12.
Axiom proof_of_odd_count_entail_wit_13 : odd_count_entail_wit_13.
Axiom proof_of_odd_count_entail_wit_14 : odd_count_entail_wit_14.
Axiom proof_of_odd_count_return_wit_1 : odd_count_return_wit_1.
Axiom proof_of_odd_count_partial_solve_wit_1 : odd_count_partial_solve_wit_1.
Axiom proof_of_odd_count_partial_solve_wit_2_pure : odd_count_partial_solve_wit_2_pure.
Axiom proof_of_odd_count_partial_solve_wit_2 : odd_count_partial_solve_wit_2.
Axiom proof_of_odd_count_partial_solve_wit_3_pure : odd_count_partial_solve_wit_3_pure.
Axiom proof_of_odd_count_partial_solve_wit_3 : odd_count_partial_solve_wit_3.
Axiom proof_of_odd_count_partial_solve_wit_4 : odd_count_partial_solve_wit_4.
Axiom proof_of_odd_count_partial_solve_wit_5_pure : odd_count_partial_solve_wit_5_pure.
Axiom proof_of_odd_count_partial_solve_wit_5 : odd_count_partial_solve_wit_5.
Axiom proof_of_odd_count_partial_solve_wit_6_pure : odd_count_partial_solve_wit_6_pure.
Axiom proof_of_odd_count_partial_solve_wit_6 : odd_count_partial_solve_wit_6.
Axiom proof_of_odd_count_partial_solve_wit_7_pure : odd_count_partial_solve_wit_7_pure.
Axiom proof_of_odd_count_partial_solve_wit_7 : odd_count_partial_solve_wit_7.
Axiom proof_of_odd_count_partial_solve_wit_8_pure : odd_count_partial_solve_wit_8_pure.
Axiom proof_of_odd_count_partial_solve_wit_8 : odd_count_partial_solve_wit_8.
Axiom proof_of_odd_count_partial_solve_wit_9 : odd_count_partial_solve_wit_9.
Axiom proof_of_odd_count_partial_solve_wit_10 : odd_count_partial_solve_wit_10.
Axiom proof_of_odd_count_partial_solve_wit_11 : odd_count_partial_solve_wit_11.

End VC_Correct.
