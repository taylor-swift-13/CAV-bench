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
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (row_ptr: Z) (sum_v: Z) (ch_v: Z) (numlen_v: Z) (outlen_v: Z) (k_v: Z) (t_v: Z) (i: Z) (out: Z) (data: Z) (numbuf: Z) (tpl: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < lst_size_pre)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (numbuf <> 0)) (PreH8 : (tpl = (LitMap (template_literal_113)))) (PreH9 : (rows_well_formed_113 rows lst_size_pre )) (PreH10 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH11 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH12 : (problem_113_pre_z rows )) (PreH13 : ((Zlength (output_rows)) = i)) (PreH14 : ((Zlength (output_ptrs)) = i)) (PreH15 : (odd_count_state_113 rows i output_rows )) (PreH16 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH17 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "sum" ) )) # Int  |-> sum_v)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> numlen_v)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition odd_count_safety_wit_13 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (row_ptr: Z) (ch_v: Z) (numlen_v: Z) (outlen_v: Z) (k_v: Z) (t_v: Z) (i: Z) (out: Z) (data: Z) (numbuf: Z) (tpl: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < lst_size_pre)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (numbuf <> 0)) (PreH8 : (tpl = (LitMap (template_literal_113)))) (PreH9 : (rows_well_formed_113 rows lst_size_pre )) (PreH10 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH11 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH12 : (problem_113_pre_z rows )) (PreH13 : ((Zlength (output_rows)) = i)) (PreH14 : ((Zlength (output_ptrs)) = i)) (PreH15 : (odd_count_state_113 rows i output_rows )) (PreH16 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH17 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  ((( &( "j" ) )) # Int  |->_)
  **  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "sum" ) )) # Int  |-> 0)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> numlen_v)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition odd_count_safety_wit_14 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (tpl: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (numlen_v: Z) (sum: Z) (row_ptr: Z) (numbuf: Z) (data: Z) (out: Z) (n: Z) (j: Z) (i: Z) (PreH1 : (j < n)) (PreH2 : (0 <= i)) (PreH3 : (i < lst_size_pre)) (PreH4 : (0 <= j)) (PreH5 : (j <= n)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (numbuf <> 0)) (PreH9 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH10 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH11 : (tpl = (LitMap (template_literal_113)))) (PreH12 : (rows_well_formed_113 rows lst_size_pre )) (PreH13 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH14 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH15 : (problem_113_pre_z rows )) (PreH16 : ((Zlength (output_rows)) = i)) (PreH17 : ((Zlength (output_ptrs)) = i)) (PreH18 : (odd_count_state_113 rows i output_rows )) (PreH19 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH20 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> (Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0))
  **  ((( &( "numlen" ) )) # Int  |-> numlen_v)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
|--
  “ (48 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 48) ”
.

Definition odd_count_safety_wit_15 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (tpl: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (numlen_v: Z) (sum: Z) (row_ptr: Z) (numbuf: Z) (data: Z) (out: Z) (n: Z) (j: Z) (i: Z) (PreH1 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) >= 48)) (PreH2 : (j < n)) (PreH3 : (0 <= i)) (PreH4 : (i < lst_size_pre)) (PreH5 : (0 <= j)) (PreH6 : (j <= n)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (numbuf <> 0)) (PreH10 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH11 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH12 : (tpl = (LitMap (template_literal_113)))) (PreH13 : (rows_well_formed_113 rows lst_size_pre )) (PreH14 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH15 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH16 : (problem_113_pre_z rows )) (PreH17 : ((Zlength (output_rows)) = i)) (PreH18 : ((Zlength (output_ptrs)) = i)) (PreH19 : (odd_count_state_113 rows i output_rows )) (PreH20 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH21 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> (Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0))
  **  ((( &( "numlen" ) )) # Int  |-> numlen_v)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
|--
  “ (57 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 57) ”
.

Definition odd_count_safety_wit_16 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (tpl: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (numlen_v: Z) (sum: Z) (row_ptr: Z) (numbuf: Z) (data: Z) (out: Z) (n: Z) (j: Z) (i: Z) (PreH1 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) <= 57)) (PreH2 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) >= 48)) (PreH3 : (j < n)) (PreH4 : (0 <= i)) (PreH5 : (i < lst_size_pre)) (PreH6 : (0 <= j)) (PreH7 : (j <= n)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (numbuf <> 0)) (PreH11 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH12 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH13 : (tpl = (LitMap (template_literal_113)))) (PreH14 : (rows_well_formed_113 rows lst_size_pre )) (PreH15 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH16 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH17 : (problem_113_pre_z rows )) (PreH18 : ((Zlength (output_rows)) = i)) (PreH19 : ((Zlength (output_ptrs)) = i)) (PreH20 : (odd_count_state_113 rows i output_rows )) (PreH21 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH22 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> (Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0))
  **  ((( &( "numlen" ) )) # Int  |-> numlen_v)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
|--
  “ (((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) <> (INT_MIN)) \/ (2 <> (-1))) ” 
  &&  “ (2 <> 0) ”
.

Definition odd_count_safety_wit_17 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (tpl: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (numlen_v: Z) (sum: Z) (row_ptr: Z) (numbuf: Z) (data: Z) (out: Z) (n: Z) (j: Z) (i: Z) (PreH1 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) <= 57)) (PreH2 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) >= 48)) (PreH3 : (j < n)) (PreH4 : (0 <= i)) (PreH5 : (i < lst_size_pre)) (PreH6 : (0 <= j)) (PreH7 : (j <= n)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (numbuf <> 0)) (PreH11 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH12 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH13 : (tpl = (LitMap (template_literal_113)))) (PreH14 : (rows_well_formed_113 rows lst_size_pre )) (PreH15 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH16 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH17 : (problem_113_pre_z rows )) (PreH18 : ((Zlength (output_rows)) = i)) (PreH19 : ((Zlength (output_ptrs)) = i)) (PreH20 : (odd_count_state_113 rows i output_rows )) (PreH21 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH22 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> (Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0))
  **  ((( &( "numlen" ) )) # Int  |-> numlen_v)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition odd_count_safety_wit_18 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (tpl: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (numlen_v: Z) (sum: Z) (row_ptr: Z) (numbuf: Z) (data: Z) (out: Z) (n: Z) (j: Z) (i: Z) (PreH1 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) <= 57)) (PreH2 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) >= 48)) (PreH3 : (j < n)) (PreH4 : (0 <= i)) (PreH5 : (i < lst_size_pre)) (PreH6 : (0 <= j)) (PreH7 : (j <= n)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (numbuf <> 0)) (PreH11 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH12 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH13 : (tpl = (LitMap (template_literal_113)))) (PreH14 : (rows_well_formed_113 rows lst_size_pre )) (PreH15 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH16 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH17 : (problem_113_pre_z rows )) (PreH18 : ((Zlength (output_rows)) = i)) (PreH19 : ((Zlength (output_ptrs)) = i)) (PreH20 : (odd_count_state_113 rows i output_rows )) (PreH21 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH22 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> (Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0))
  **  ((( &( "numlen" ) )) # Int  |-> numlen_v)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition odd_count_safety_wit_19 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (tpl: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (numlen_v: Z) (sum: Z) (row_ptr: Z) (numbuf: Z) (data: Z) (out: Z) (n: Z) (j: Z) (i: Z) (PreH1 : (((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) % ( 2 ) ) = 1)) (PreH2 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) <= 57)) (PreH3 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) >= 48)) (PreH4 : (j < n)) (PreH5 : (0 <= i)) (PreH6 : (i < lst_size_pre)) (PreH7 : (0 <= j)) (PreH8 : (j <= n)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (numbuf <> 0)) (PreH12 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH13 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH14 : (tpl = (LitMap (template_literal_113)))) (PreH15 : (rows_well_formed_113 rows lst_size_pre )) (PreH16 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH17 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH18 : (problem_113_pre_z rows )) (PreH19 : ((Zlength (output_rows)) = i)) (PreH20 : ((Zlength (output_ptrs)) = i)) (PreH21 : (odd_count_state_113 rows i output_rows )) (PreH22 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH23 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> (Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0))
  **  ((( &( "numlen" ) )) # Int  |-> numlen_v)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
|--
  “ ((sum + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (sum + 1 )) ”
) \/
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (tpl: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (numlen_v: Z) (sum: Z) (row_ptr: Z) (numbuf: Z) (data: Z) (out: Z) (n: Z) (j: Z) (i: Z) (PreH1 : (((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) % ( 2 ) ) = 1)) (PreH2 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) <= 57)) (PreH3 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) >= 48)) (PreH4 : (j < n)) (PreH5 : (0 <= i)) (PreH6 : (i < lst_size_pre)) (PreH7 : (0 <= j)) (PreH8 : (j <= n)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (numbuf <> 0)) (PreH12 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH13 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH14 : (tpl = (LitMap (template_literal_113)))) (PreH15 : (rows_well_formed_113 rows lst_size_pre )) (PreH16 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH17 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH18 : (problem_113_pre_z rows )) (PreH19 : ((Zlength (output_rows)) = i)) (PreH20 : ((Zlength (output_ptrs)) = i)) (PreH21 : (odd_count_state_113 rows i output_rows )) (PreH22 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH23 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> (Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0))
  **  ((( &( "numlen" ) )) # Int  |-> numlen_v)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
|--
  “ ((sum + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (sum + 1 )) ”
).

Definition odd_count_safety_wit_19_split_goal_1 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (tpl: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (numlen_v: Z) (sum: Z) (row_ptr: Z) (numbuf: Z) (data: Z) (out: Z) (n: Z) (j: Z) (i: Z) (PreH1 : (((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) % ( 2 ) ) = 1)) (PreH2 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) <= 57)) (PreH3 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) >= 48)) (PreH4 : (j < n)) (PreH5 : (0 <= i)) (PreH6 : (i < lst_size_pre)) (PreH7 : (0 <= j)) (PreH8 : (j <= n)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (numbuf <> 0)) (PreH12 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH13 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH14 : (tpl = (LitMap (template_literal_113)))) (PreH15 : (rows_well_formed_113 rows lst_size_pre )) (PreH16 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH17 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH18 : (problem_113_pre_z rows )) (PreH19 : ((Zlength (output_rows)) = i)) (PreH20 : ((Zlength (output_ptrs)) = i)) (PreH21 : (odd_count_state_113 rows i output_rows )) (PreH22 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH23 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> (Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0))
  **  ((( &( "numlen" ) )) # Int  |-> numlen_v)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
|--
  “ ((sum + 1 ) <= INT_MAX) ”
.

Definition odd_count_safety_wit_19_split_goal_2 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (tpl: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (numlen_v: Z) (sum: Z) (row_ptr: Z) (numbuf: Z) (data: Z) (out: Z) (n: Z) (j: Z) (i: Z) (PreH1 : (((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) % ( 2 ) ) = 1)) (PreH2 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) <= 57)) (PreH3 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) >= 48)) (PreH4 : (j < n)) (PreH5 : (0 <= i)) (PreH6 : (i < lst_size_pre)) (PreH7 : (0 <= j)) (PreH8 : (j <= n)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (numbuf <> 0)) (PreH12 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH13 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH14 : (tpl = (LitMap (template_literal_113)))) (PreH15 : (rows_well_formed_113 rows lst_size_pre )) (PreH16 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH17 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH18 : (problem_113_pre_z rows )) (PreH19 : ((Zlength (output_rows)) = i)) (PreH20 : ((Zlength (output_ptrs)) = i)) (PreH21 : (odd_count_state_113 rows i output_rows )) (PreH22 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH23 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> (Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0))
  **  ((( &( "numlen" ) )) # Int  |-> numlen_v)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
|--
  “ ((INT_MIN) <= (sum + 1 )) ”
.

Definition odd_count_safety_wit_20 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (tpl: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (numlen_v: Z) (sum: Z) (row_ptr: Z) (numbuf: Z) (data: Z) (out: Z) (n: Z) (j: Z) (i: Z) (PreH1 : (((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) % ( 2 ) ) = 1)) (PreH2 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) <= 57)) (PreH3 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) >= 48)) (PreH4 : (j < n)) (PreH5 : (0 <= i)) (PreH6 : (i < lst_size_pre)) (PreH7 : (0 <= j)) (PreH8 : (j <= n)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (numbuf <> 0)) (PreH12 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH13 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH14 : (tpl = (LitMap (template_literal_113)))) (PreH15 : (rows_well_formed_113 rows lst_size_pre )) (PreH16 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH17 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH18 : (problem_113_pre_z rows )) (PreH19 : ((Zlength (output_rows)) = i)) (PreH20 : ((Zlength (output_ptrs)) = i)) (PreH21 : (odd_count_state_113 rows i output_rows )) (PreH22 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH23 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> (Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0))
  **  ((( &( "numlen" ) )) # Int  |-> numlen_v)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition odd_count_safety_wit_21 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (tpl: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (numlen_v: Z) (sum: Z) (row_ptr: Z) (numbuf: Z) (data: Z) (out: Z) (n: Z) (j: Z) (i: Z) (PreH1 : (((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) % ( 2 ) ) = 1)) (PreH2 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) <= 57)) (PreH3 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) >= 48)) (PreH4 : (j < n)) (PreH5 : (0 <= i)) (PreH6 : (i < lst_size_pre)) (PreH7 : (0 <= j)) (PreH8 : (j <= n)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (numbuf <> 0)) (PreH12 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH13 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH14 : (tpl = (LitMap (template_literal_113)))) (PreH15 : (rows_well_formed_113 rows lst_size_pre )) (PreH16 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH17 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH18 : (problem_113_pre_z rows )) (PreH19 : ((Zlength (output_rows)) = i)) (PreH20 : ((Zlength (output_ptrs)) = i)) (PreH21 : (odd_count_state_113 rows i output_rows )) (PreH22 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH23 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "sum" ) )) # Int  |-> (sum + 1 ))
  **  ((( &( "ch" ) )) # Int  |-> (Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0))
  **  ((( &( "numlen" ) )) # Int  |-> numlen_v)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition odd_count_safety_wit_22 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (tpl: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (numlen_v: Z) (sum: Z) (row_ptr: Z) (numbuf: Z) (data: Z) (out: Z) (n: Z) (j: Z) (i: Z) (PreH1 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) > 57)) (PreH2 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) >= 48)) (PreH3 : (j < n)) (PreH4 : (0 <= i)) (PreH5 : (i < lst_size_pre)) (PreH6 : (0 <= j)) (PreH7 : (j <= n)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (numbuf <> 0)) (PreH11 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH12 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH13 : (tpl = (LitMap (template_literal_113)))) (PreH14 : (rows_well_formed_113 rows lst_size_pre )) (PreH15 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH16 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH17 : (problem_113_pre_z rows )) (PreH18 : ((Zlength (output_rows)) = i)) (PreH19 : ((Zlength (output_ptrs)) = i)) (PreH20 : (odd_count_state_113 rows i output_rows )) (PreH21 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH22 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> (Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0))
  **  ((( &( "numlen" ) )) # Int  |-> numlen_v)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition odd_count_safety_wit_23 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (tpl: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (numlen_v: Z) (sum: Z) (row_ptr: Z) (numbuf: Z) (data: Z) (out: Z) (n: Z) (j: Z) (i: Z) (PreH1 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) < 48)) (PreH2 : (j < n)) (PreH3 : (0 <= i)) (PreH4 : (i < lst_size_pre)) (PreH5 : (0 <= j)) (PreH6 : (j <= n)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (numbuf <> 0)) (PreH10 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH11 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH12 : (tpl = (LitMap (template_literal_113)))) (PreH13 : (rows_well_formed_113 rows lst_size_pre )) (PreH14 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH15 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH16 : (problem_113_pre_z rows )) (PreH17 : ((Zlength (output_rows)) = i)) (PreH18 : ((Zlength (output_ptrs)) = i)) (PreH19 : (odd_count_state_113 rows i output_rows )) (PreH20 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH21 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> (Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0))
  **  ((( &( "numlen" ) )) # Int  |-> numlen_v)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition odd_count_safety_wit_24 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (tpl: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (numlen_v: Z) (sum: Z) (row_ptr: Z) (numbuf: Z) (data: Z) (out: Z) (n: Z) (j: Z) (i: Z) (PreH1 : (((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) % ( 2 ) ) <> 1)) (PreH2 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) <= 57)) (PreH3 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) >= 48)) (PreH4 : (j < n)) (PreH5 : (0 <= i)) (PreH6 : (i < lst_size_pre)) (PreH7 : (0 <= j)) (PreH8 : (j <= n)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (numbuf <> 0)) (PreH12 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH13 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH14 : (tpl = (LitMap (template_literal_113)))) (PreH15 : (rows_well_formed_113 rows lst_size_pre )) (PreH16 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH17 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH18 : (problem_113_pre_z rows )) (PreH19 : ((Zlength (output_rows)) = i)) (PreH20 : ((Zlength (output_ptrs)) = i)) (PreH21 : (odd_count_state_113 rows i output_rows )) (PreH22 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH23 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> (Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0))
  **  ((( &( "numlen" ) )) # Int  |-> numlen_v)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition odd_count_safety_wit_25 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (tpl: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (ch_v: Z) (sum: Z) (row_ptr: Z) (numbuf: Z) (data: Z) (out: Z) (n: Z) (j: Z) (i: Z) (retval: Z) (PreH1 : (retval = (Zlength ((decimal_digits_113 (sum)))))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (j >= n)) (PreH4 : (0 <= i)) (PreH5 : (i < lst_size_pre)) (PreH6 : (0 <= j)) (PreH7 : (j <= n)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (numbuf <> 0)) (PreH11 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH12 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH13 : (tpl = (LitMap (template_literal_113)))) (PreH14 : (rows_well_formed_113 rows lst_size_pre )) (PreH15 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH16 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH17 : (problem_113_pre_z rows )) (PreH18 : ((Zlength (output_rows)) = i)) (PreH19 : ((Zlength (output_ptrs)) = i)) (PreH20 : (odd_count_state_113 rows i output_rows )) (PreH21 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH22 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  (CharArray.full numbuf retval (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> retval)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (GlobalStrings LitMap )
|--
  “ ((56 + (4 * (retval - 1 ) ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (56 + (4 * (retval - 1 ) ) )) ”
) \/
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (tpl: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (ch_v: Z) (sum: Z) (row_ptr: Z) (numbuf: Z) (data: Z) (out: Z) (n: Z) (j: Z) (i: Z) (retval: Z) (PreH1 : (retval = (Zlength ((decimal_digits_113 (sum)))))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (j >= n)) (PreH4 : (0 <= i)) (PreH5 : (i < lst_size_pre)) (PreH6 : (0 <= j)) (PreH7 : (j <= n)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (numbuf <> 0)) (PreH11 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH12 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH13 : (tpl = (LitMap (template_literal_113)))) (PreH14 : (rows_well_formed_113 rows lst_size_pre )) (PreH15 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH16 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH17 : (problem_113_pre_z rows )) (PreH18 : ((Zlength (output_rows)) = i)) (PreH19 : ((Zlength (output_ptrs)) = i)) (PreH20 : (odd_count_state_113 rows i output_rows )) (PreH21 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH22 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  (CharArray.full numbuf retval (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> retval)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (GlobalStrings LitMap )
|--
  “ ((56 + (4 * (retval - 1 ) ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (56 + (4 * (retval - 1 ) ) )) ”
).

Definition odd_count_safety_wit_25_split_goal_1 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (tpl: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (ch_v: Z) (sum: Z) (row_ptr: Z) (numbuf: Z) (data: Z) (out: Z) (n: Z) (j: Z) (i: Z) (retval: Z) (PreH1 : (retval = (Zlength ((decimal_digits_113 (sum)))))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (j >= n)) (PreH4 : (0 <= i)) (PreH5 : (i < lst_size_pre)) (PreH6 : (0 <= j)) (PreH7 : (j <= n)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (numbuf <> 0)) (PreH11 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH12 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH13 : (tpl = (LitMap (template_literal_113)))) (PreH14 : (rows_well_formed_113 rows lst_size_pre )) (PreH15 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH16 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH17 : (problem_113_pre_z rows )) (PreH18 : ((Zlength (output_rows)) = i)) (PreH19 : ((Zlength (output_ptrs)) = i)) (PreH20 : (odd_count_state_113 rows i output_rows )) (PreH21 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH22 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  (CharArray.full numbuf retval (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> retval)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (GlobalStrings LitMap )
|--
  “ ((56 + (4 * (retval - 1 ) ) ) <= INT_MAX) ”
.

Definition odd_count_safety_wit_25_split_goal_2 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (tpl: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (ch_v: Z) (sum: Z) (row_ptr: Z) (numbuf: Z) (data: Z) (out: Z) (n: Z) (j: Z) (i: Z) (retval: Z) (PreH1 : (retval = (Zlength ((decimal_digits_113 (sum)))))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (j >= n)) (PreH4 : (0 <= i)) (PreH5 : (i < lst_size_pre)) (PreH6 : (0 <= j)) (PreH7 : (j <= n)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (numbuf <> 0)) (PreH11 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH12 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH13 : (tpl = (LitMap (template_literal_113)))) (PreH14 : (rows_well_formed_113 rows lst_size_pre )) (PreH15 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH16 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH17 : (problem_113_pre_z rows )) (PreH18 : ((Zlength (output_rows)) = i)) (PreH19 : ((Zlength (output_ptrs)) = i)) (PreH20 : (odd_count_state_113 rows i output_rows )) (PreH21 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH22 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  (CharArray.full numbuf retval (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> retval)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (GlobalStrings LitMap )
|--
  “ ((INT_MIN) <= (56 + (4 * (retval - 1 ) ) )) ”
.

Definition odd_count_safety_wit_26 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (tpl: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (ch_v: Z) (sum: Z) (row_ptr: Z) (numbuf: Z) (data: Z) (out: Z) (n: Z) (j: Z) (i: Z) (retval: Z) (PreH1 : (retval = (Zlength ((decimal_digits_113 (sum)))))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (j >= n)) (PreH4 : (0 <= i)) (PreH5 : (i < lst_size_pre)) (PreH6 : (0 <= j)) (PreH7 : (j <= n)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (numbuf <> 0)) (PreH11 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH12 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH13 : (tpl = (LitMap (template_literal_113)))) (PreH14 : (rows_well_formed_113 rows lst_size_pre )) (PreH15 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH16 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH17 : (problem_113_pre_z rows )) (PreH18 : ((Zlength (output_rows)) = i)) (PreH19 : ((Zlength (output_ptrs)) = i)) (PreH20 : (odd_count_state_113 rows i output_rows )) (PreH21 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH22 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  (CharArray.full numbuf retval (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> retval)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (GlobalStrings LitMap )
|--
  “ ((4 * (retval - 1 ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (4 * (retval - 1 ) )) ”
) \/
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (tpl: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (ch_v: Z) (sum: Z) (row_ptr: Z) (numbuf: Z) (data: Z) (out: Z) (n: Z) (j: Z) (i: Z) (retval: Z) (PreH1 : (retval = (Zlength ((decimal_digits_113 (sum)))))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (j >= n)) (PreH4 : (0 <= i)) (PreH5 : (i < lst_size_pre)) (PreH6 : (0 <= j)) (PreH7 : (j <= n)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (numbuf <> 0)) (PreH11 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH12 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH13 : (tpl = (LitMap (template_literal_113)))) (PreH14 : (rows_well_formed_113 rows lst_size_pre )) (PreH15 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH16 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH17 : (problem_113_pre_z rows )) (PreH18 : ((Zlength (output_rows)) = i)) (PreH19 : ((Zlength (output_ptrs)) = i)) (PreH20 : (odd_count_state_113 rows i output_rows )) (PreH21 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH22 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  (CharArray.full numbuf retval (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> retval)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (GlobalStrings LitMap )
|--
  “ ((4 * (retval - 1 ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (4 * (retval - 1 ) )) ”
).

Definition odd_count_safety_wit_26_split_goal_1 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (tpl: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (ch_v: Z) (sum: Z) (row_ptr: Z) (numbuf: Z) (data: Z) (out: Z) (n: Z) (j: Z) (i: Z) (retval: Z) (PreH1 : (retval = (Zlength ((decimal_digits_113 (sum)))))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (j >= n)) (PreH4 : (0 <= i)) (PreH5 : (i < lst_size_pre)) (PreH6 : (0 <= j)) (PreH7 : (j <= n)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (numbuf <> 0)) (PreH11 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH12 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH13 : (tpl = (LitMap (template_literal_113)))) (PreH14 : (rows_well_formed_113 rows lst_size_pre )) (PreH15 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH16 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH17 : (problem_113_pre_z rows )) (PreH18 : ((Zlength (output_rows)) = i)) (PreH19 : ((Zlength (output_ptrs)) = i)) (PreH20 : (odd_count_state_113 rows i output_rows )) (PreH21 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH22 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  (CharArray.full numbuf retval (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> retval)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (GlobalStrings LitMap )
|--
  “ ((4 * (retval - 1 ) ) <= INT_MAX) ”
.

Definition odd_count_safety_wit_26_split_goal_2 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (tpl: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (ch_v: Z) (sum: Z) (row_ptr: Z) (numbuf: Z) (data: Z) (out: Z) (n: Z) (j: Z) (i: Z) (retval: Z) (PreH1 : (retval = (Zlength ((decimal_digits_113 (sum)))))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (j >= n)) (PreH4 : (0 <= i)) (PreH5 : (i < lst_size_pre)) (PreH6 : (0 <= j)) (PreH7 : (j <= n)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (numbuf <> 0)) (PreH11 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH12 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH13 : (tpl = (LitMap (template_literal_113)))) (PreH14 : (rows_well_formed_113 rows lst_size_pre )) (PreH15 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH16 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH17 : (problem_113_pre_z rows )) (PreH18 : ((Zlength (output_rows)) = i)) (PreH19 : ((Zlength (output_ptrs)) = i)) (PreH20 : (odd_count_state_113 rows i output_rows )) (PreH21 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH22 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  (CharArray.full numbuf retval (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> retval)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (GlobalStrings LitMap )
|--
  “ ((INT_MIN) <= (4 * (retval - 1 ) )) ”
.

Definition odd_count_safety_wit_27 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (tpl: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (ch_v: Z) (sum: Z) (row_ptr: Z) (numbuf: Z) (data: Z) (out: Z) (n: Z) (j: Z) (i: Z) (retval: Z) (PreH1 : (retval = (Zlength ((decimal_digits_113 (sum)))))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (j >= n)) (PreH4 : (0 <= i)) (PreH5 : (i < lst_size_pre)) (PreH6 : (0 <= j)) (PreH7 : (j <= n)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (numbuf <> 0)) (PreH11 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH12 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH13 : (tpl = (LitMap (template_literal_113)))) (PreH14 : (rows_well_formed_113 rows lst_size_pre )) (PreH15 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH16 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH17 : (problem_113_pre_z rows )) (PreH18 : ((Zlength (output_rows)) = i)) (PreH19 : ((Zlength (output_ptrs)) = i)) (PreH20 : (odd_count_state_113 rows i output_rows )) (PreH21 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH22 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  (CharArray.full numbuf retval (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> retval)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (GlobalStrings LitMap )
|--
  “ ((retval - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (retval - 1 )) ”
) \/
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (tpl: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (ch_v: Z) (sum: Z) (row_ptr: Z) (numbuf: Z) (data: Z) (out: Z) (n: Z) (j: Z) (i: Z) (retval: Z) (PreH1 : (retval = (Zlength ((decimal_digits_113 (sum)))))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (j >= n)) (PreH4 : (0 <= i)) (PreH5 : (i < lst_size_pre)) (PreH6 : (0 <= j)) (PreH7 : (j <= n)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (numbuf <> 0)) (PreH11 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH12 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH13 : (tpl = (LitMap (template_literal_113)))) (PreH14 : (rows_well_formed_113 rows lst_size_pre )) (PreH15 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH16 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH17 : (problem_113_pre_z rows )) (PreH18 : ((Zlength (output_rows)) = i)) (PreH19 : ((Zlength (output_ptrs)) = i)) (PreH20 : (odd_count_state_113 rows i output_rows )) (PreH21 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH22 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  (CharArray.full numbuf retval (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> retval)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (GlobalStrings LitMap )
|--
  “ ((retval - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (retval - 1 )) ”
).

Definition odd_count_safety_wit_27_split_goal_1 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (tpl: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (ch_v: Z) (sum: Z) (row_ptr: Z) (numbuf: Z) (data: Z) (out: Z) (n: Z) (j: Z) (i: Z) (retval: Z) (PreH1 : (retval = (Zlength ((decimal_digits_113 (sum)))))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (j >= n)) (PreH4 : (0 <= i)) (PreH5 : (i < lst_size_pre)) (PreH6 : (0 <= j)) (PreH7 : (j <= n)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (numbuf <> 0)) (PreH11 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH12 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH13 : (tpl = (LitMap (template_literal_113)))) (PreH14 : (rows_well_formed_113 rows lst_size_pre )) (PreH15 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH16 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH17 : (problem_113_pre_z rows )) (PreH18 : ((Zlength (output_rows)) = i)) (PreH19 : ((Zlength (output_ptrs)) = i)) (PreH20 : (odd_count_state_113 rows i output_rows )) (PreH21 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH22 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  (CharArray.full numbuf retval (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> retval)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (GlobalStrings LitMap )
|--
  “ ((retval - 1 ) <= INT_MAX) ”
.

Definition odd_count_safety_wit_27_split_goal_2 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (tpl: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (ch_v: Z) (sum: Z) (row_ptr: Z) (numbuf: Z) (data: Z) (out: Z) (n: Z) (j: Z) (i: Z) (retval: Z) (PreH1 : (retval = (Zlength ((decimal_digits_113 (sum)))))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (j >= n)) (PreH4 : (0 <= i)) (PreH5 : (i < lst_size_pre)) (PreH6 : (0 <= j)) (PreH7 : (j <= n)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (numbuf <> 0)) (PreH11 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH12 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH13 : (tpl = (LitMap (template_literal_113)))) (PreH14 : (rows_well_formed_113 rows lst_size_pre )) (PreH15 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH16 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH17 : (problem_113_pre_z rows )) (PreH18 : ((Zlength (output_rows)) = i)) (PreH19 : ((Zlength (output_ptrs)) = i)) (PreH20 : (odd_count_state_113 rows i output_rows )) (PreH21 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH22 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  (CharArray.full numbuf retval (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> retval)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (GlobalStrings LitMap )
|--
  “ ((INT_MIN) <= (retval - 1 )) ”
.

Definition odd_count_safety_wit_28 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (tpl: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (ch_v: Z) (sum: Z) (row_ptr: Z) (numbuf: Z) (data: Z) (out: Z) (n: Z) (j: Z) (i: Z) (retval: Z) (PreH1 : (retval = (Zlength ((decimal_digits_113 (sum)))))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (j >= n)) (PreH4 : (0 <= i)) (PreH5 : (i < lst_size_pre)) (PreH6 : (0 <= j)) (PreH7 : (j <= n)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (numbuf <> 0)) (PreH11 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH12 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH13 : (tpl = (LitMap (template_literal_113)))) (PreH14 : (rows_well_formed_113 rows lst_size_pre )) (PreH15 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH16 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH17 : (problem_113_pre_z rows )) (PreH18 : ((Zlength (output_rows)) = i)) (PreH19 : ((Zlength (output_ptrs)) = i)) (PreH20 : (odd_count_state_113 rows i output_rows )) (PreH21 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH22 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  (CharArray.full numbuf retval (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> retval)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (GlobalStrings LitMap )
|--
  “ (56 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 56) ”
.

Definition odd_count_safety_wit_29 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (tpl: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (ch_v: Z) (sum: Z) (row_ptr: Z) (numbuf: Z) (data: Z) (out: Z) (n: Z) (j: Z) (i: Z) (retval: Z) (PreH1 : (retval = (Zlength ((decimal_digits_113 (sum)))))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (j >= n)) (PreH4 : (0 <= i)) (PreH5 : (i < lst_size_pre)) (PreH6 : (0 <= j)) (PreH7 : (j <= n)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (numbuf <> 0)) (PreH11 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH12 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH13 : (tpl = (LitMap (template_literal_113)))) (PreH14 : (rows_well_formed_113 rows lst_size_pre )) (PreH15 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH16 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH17 : (problem_113_pre_z rows )) (PreH18 : ((Zlength (output_rows)) = i)) (PreH19 : ((Zlength (output_ptrs)) = i)) (PreH20 : (odd_count_state_113 rows i output_rows )) (PreH21 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH22 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  (CharArray.full numbuf retval (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> retval)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (GlobalStrings LitMap )
|--
  “ (4 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 4) ”
.

Definition odd_count_safety_wit_30 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (tpl: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (ch_v: Z) (sum: Z) (row_ptr: Z) (numbuf: Z) (data: Z) (out: Z) (n: Z) (j: Z) (i: Z) (retval: Z) (PreH1 : (retval = (Zlength ((decimal_digits_113 (sum)))))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (j >= n)) (PreH4 : (0 <= i)) (PreH5 : (i < lst_size_pre)) (PreH6 : (0 <= j)) (PreH7 : (j <= n)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (numbuf <> 0)) (PreH11 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH12 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH13 : (tpl = (LitMap (template_literal_113)))) (PreH14 : (rows_well_formed_113 rows lst_size_pre )) (PreH15 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH16 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH17 : (problem_113_pre_z rows )) (PreH18 : ((Zlength (output_rows)) = i)) (PreH19 : ((Zlength (output_ptrs)) = i)) (PreH20 : (odd_count_state_113 rows i output_rows )) (PreH21 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH22 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  (CharArray.full numbuf retval (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> retval)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (GlobalStrings LitMap )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition odd_count_safety_wit_31 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (tpl: Z) (t_v: Z) (k_v: Z) (ch_v: Z) (sum: Z) (row_ptr: Z) (numbuf: Z) (data: Z) (out: Z) (n: Z) (j: Z) (i: Z) (retval: Z) (PreH1 : (retval = (Zlength ((decimal_digits_113 (sum)))))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (j >= n)) (PreH4 : (0 <= i)) (PreH5 : (i < lst_size_pre)) (PreH6 : (0 <= j)) (PreH7 : (j <= n)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (numbuf <> 0)) (PreH11 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH12 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH13 : (tpl = (LitMap (template_literal_113)))) (PreH14 : (rows_well_formed_113 rows lst_size_pre )) (PreH15 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH16 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH17 : (problem_113_pre_z rows )) (PreH18 : ((Zlength (output_rows)) = i)) (PreH19 : ((Zlength (output_ptrs)) = i)) (PreH20 : (odd_count_state_113 rows i output_rows )) (PreH21 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH22 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  ((( &( "row_out" ) )) # Ptr  |->_)
  **  (CharArray.full numbuf retval (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> retval)
  **  ((( &( "outlen" ) )) # Int  |-> (56 + (4 * (retval - 1 ) ) ))
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (GlobalStrings LitMap )
|--
  “ (((56 + (4 * (retval - 1 ) ) ) + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((56 + (4 * (retval - 1 ) ) ) + 1 )) ”
) \/
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (tpl: Z) (t_v: Z) (k_v: Z) (ch_v: Z) (sum: Z) (row_ptr: Z) (numbuf: Z) (data: Z) (out: Z) (n: Z) (j: Z) (i: Z) (retval: Z) (PreH1 : (retval = (Zlength ((decimal_digits_113 (sum)))))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (j >= n)) (PreH4 : (0 <= i)) (PreH5 : (i < lst_size_pre)) (PreH6 : (0 <= j)) (PreH7 : (j <= n)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (numbuf <> 0)) (PreH11 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH12 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH13 : (tpl = (LitMap (template_literal_113)))) (PreH14 : (rows_well_formed_113 rows lst_size_pre )) (PreH15 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH16 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH17 : (problem_113_pre_z rows )) (PreH18 : ((Zlength (output_rows)) = i)) (PreH19 : ((Zlength (output_ptrs)) = i)) (PreH20 : (odd_count_state_113 rows i output_rows )) (PreH21 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH22 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  ((( &( "row_out" ) )) # Ptr  |->_)
  **  (CharArray.full numbuf retval (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> retval)
  **  ((( &( "outlen" ) )) # Int  |-> (56 + (4 * (retval - 1 ) ) ))
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (GlobalStrings LitMap )
|--
  “ (((56 + (4 * (retval - 1 ) ) ) + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((56 + (4 * (retval - 1 ) ) ) + 1 )) ”
).

Definition odd_count_safety_wit_31_split_goal_1 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (tpl: Z) (t_v: Z) (k_v: Z) (ch_v: Z) (sum: Z) (row_ptr: Z) (numbuf: Z) (data: Z) (out: Z) (n: Z) (j: Z) (i: Z) (retval: Z) (PreH1 : (retval = (Zlength ((decimal_digits_113 (sum)))))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (j >= n)) (PreH4 : (0 <= i)) (PreH5 : (i < lst_size_pre)) (PreH6 : (0 <= j)) (PreH7 : (j <= n)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (numbuf <> 0)) (PreH11 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH12 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH13 : (tpl = (LitMap (template_literal_113)))) (PreH14 : (rows_well_formed_113 rows lst_size_pre )) (PreH15 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH16 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH17 : (problem_113_pre_z rows )) (PreH18 : ((Zlength (output_rows)) = i)) (PreH19 : ((Zlength (output_ptrs)) = i)) (PreH20 : (odd_count_state_113 rows i output_rows )) (PreH21 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH22 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  ((( &( "row_out" ) )) # Ptr  |->_)
  **  (CharArray.full numbuf retval (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> retval)
  **  ((( &( "outlen" ) )) # Int  |-> (56 + (4 * (retval - 1 ) ) ))
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (GlobalStrings LitMap )
|--
  “ (((56 + (4 * (retval - 1 ) ) ) + 1 ) <= INT_MAX) ”
.

Definition odd_count_safety_wit_31_split_goal_2 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (tpl: Z) (t_v: Z) (k_v: Z) (ch_v: Z) (sum: Z) (row_ptr: Z) (numbuf: Z) (data: Z) (out: Z) (n: Z) (j: Z) (i: Z) (retval: Z) (PreH1 : (retval = (Zlength ((decimal_digits_113 (sum)))))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (j >= n)) (PreH4 : (0 <= i)) (PreH5 : (i < lst_size_pre)) (PreH6 : (0 <= j)) (PreH7 : (j <= n)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (numbuf <> 0)) (PreH11 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH12 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH13 : (tpl = (LitMap (template_literal_113)))) (PreH14 : (rows_well_formed_113 rows lst_size_pre )) (PreH15 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH16 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH17 : (problem_113_pre_z rows )) (PreH18 : ((Zlength (output_rows)) = i)) (PreH19 : ((Zlength (output_ptrs)) = i)) (PreH20 : (odd_count_state_113 rows i output_rows )) (PreH21 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH22 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  ((( &( "row_out" ) )) # Ptr  |->_)
  **  (CharArray.full numbuf retval (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> retval)
  **  ((( &( "outlen" ) )) # Int  |-> (56 + (4 * (retval - 1 ) ) ))
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (GlobalStrings LitMap )
|--
  “ ((INT_MIN) <= ((56 + (4 * (retval - 1 ) ) ) + 1 )) ”
.

Definition odd_count_safety_wit_32 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (tpl: Z) (t_v: Z) (k_v: Z) (ch_v: Z) (sum: Z) (row_ptr: Z) (numbuf: Z) (data: Z) (out: Z) (n: Z) (j: Z) (i: Z) (retval: Z) (PreH1 : (retval = (Zlength ((decimal_digits_113 (sum)))))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (j >= n)) (PreH4 : (0 <= i)) (PreH5 : (i < lst_size_pre)) (PreH6 : (0 <= j)) (PreH7 : (j <= n)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (numbuf <> 0)) (PreH11 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH12 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH13 : (tpl = (LitMap (template_literal_113)))) (PreH14 : (rows_well_formed_113 rows lst_size_pre )) (PreH15 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH16 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH17 : (problem_113_pre_z rows )) (PreH18 : ((Zlength (output_rows)) = i)) (PreH19 : ((Zlength (output_ptrs)) = i)) (PreH20 : (odd_count_state_113 rows i output_rows )) (PreH21 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH22 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  ((( &( "row_out" ) )) # Ptr  |->_)
  **  (CharArray.full numbuf retval (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> retval)
  **  ((( &( "outlen" ) )) # Int  |-> (56 + (4 * (retval - 1 ) ) ))
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (GlobalStrings LitMap )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition odd_count_safety_wit_33 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (tpl: Z) (t_v: Z) (k_v: Z) (ch_v: Z) (sum: Z) (row_ptr: Z) (numbuf: Z) (data: Z) (out: Z) (n: Z) (j: Z) (i: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (0 <= 1)) (PreH3 : (0 <= retval)) (PreH4 : (retval = (Zlength ((decimal_digits_113 (sum)))))) (PreH5 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH6 : (j >= n)) (PreH7 : (0 <= i)) (PreH8 : (i < lst_size_pre)) (PreH9 : (0 <= j)) (PreH10 : (j <= n)) (PreH11 : (out <> 0)) (PreH12 : (data <> 0)) (PreH13 : (numbuf <> 0)) (PreH14 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH15 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH16 : (tpl = (LitMap (template_literal_113)))) (PreH17 : (rows_well_formed_113 rows lst_size_pre )) (PreH18 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH19 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH20 : (problem_113_pre_z rows )) (PreH21 : ((Zlength (output_rows)) = i)) (PreH22 : ((Zlength (output_ptrs)) = i)) (PreH23 : (odd_count_state_113 rows i output_rows )) (PreH24 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH25 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  (CharArray.undef_full retval_2 ((56 + (4 * (retval - 1 ) ) ) + 1 ) )
  **  ((( &( "row_out" ) )) # Ptr  |-> retval_2)
  **  (CharArray.full numbuf retval (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> retval)
  **  ((( &( "outlen" ) )) # Int  |-> (56 + (4 * (retval - 1 ) ) ))
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (GlobalStrings LitMap )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition odd_count_safety_wit_34 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (tpl: Z) (t_v: Z) (ch_v: Z) (sum: Z) (row_ptr: Z) (numbuf: Z) (data: Z) (out: Z) (n: Z) (j: Z) (i: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (0 <= 1)) (PreH3 : (0 <= retval)) (PreH4 : (retval = (Zlength ((decimal_digits_113 (sum)))))) (PreH5 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH6 : (j >= n)) (PreH7 : (0 <= i)) (PreH8 : (i < lst_size_pre)) (PreH9 : (0 <= j)) (PreH10 : (j <= n)) (PreH11 : (out <> 0)) (PreH12 : (data <> 0)) (PreH13 : (numbuf <> 0)) (PreH14 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH15 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH16 : (tpl = (LitMap (template_literal_113)))) (PreH17 : (rows_well_formed_113 rows lst_size_pre )) (PreH18 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH19 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH20 : (problem_113_pre_z rows )) (PreH21 : ((Zlength (output_rows)) = i)) (PreH22 : ((Zlength (output_ptrs)) = i)) (PreH23 : (odd_count_state_113 rows i output_rows )) (PreH24 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH25 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  (CharArray.undef_full retval_2 ((56 + (4 * (retval - 1 ) ) ) + 1 ) )
  **  ((( &( "row_out" ) )) # Ptr  |-> retval_2)
  **  (CharArray.full numbuf retval (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> retval)
  **  ((( &( "outlen" ) )) # Int  |-> (56 + (4 * (retval - 1 ) ) ))
  **  ((( &( "k" ) )) # Int  |-> 0)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (GlobalStrings LitMap )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition odd_count_safety_wit_35 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (k: Z) (out_prefix: (@list Z)) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (ch_v: Z) (tpl: Z) (outlen: Z) (numlen: Z) (sum: Z) (n: Z) (row_ptr: Z) (row_out: Z) (numbuf: Z) (data: Z) (out: Z) (t: Z) (i: Z) (PreH1 : (0 <= i)) (PreH2 : (i < lst_size_pre)) (PreH3 : (0 <= t)) (PreH4 : (t <= 56)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (numbuf <> 0)) (PreH8 : (row_out <> 0)) (PreH9 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH10 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH11 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH12 : (outlen = ((Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))) - 1 ))) (PreH13 : (tpl = (LitMap (template_literal_113)))) (PreH14 : ((StringLength (template_literal_113)) = 56)) (PreH15 : (rows_well_formed_113 rows lst_size_pre )) (PreH16 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH17 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH18 : (problem_113_pre_z rows )) (PreH19 : ((Zlength (output_rows)) = i)) (PreH20 : ((Zlength (output_ptrs)) = i)) (PreH21 : (odd_count_state_113 rows i output_rows )) (PreH22 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH23 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) (PreH24 : (template_fill_state_113 t (decimal_digits_113 (sum)) k out_prefix )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.seg row_out 0 k out_prefix )
  **  (CharArray.undef_seg row_out k (outlen + 1 ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (56 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 56) ”
.

Definition odd_count_safety_wit_36 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (k: Z) (out_prefix: (@list Z)) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (tpl: Z) (outlen: Z) (numlen: Z) (sum: Z) (n: Z) (row_ptr: Z) (row_out: Z) (numbuf: Z) (data: Z) (out: Z) (t: Z) (i: Z) (PreH1 : (t < 56)) (PreH2 : (0 <= i)) (PreH3 : (i < lst_size_pre)) (PreH4 : (0 <= t)) (PreH5 : (t <= 56)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (numbuf <> 0)) (PreH9 : (row_out <> 0)) (PreH10 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH11 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH12 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH13 : (outlen = ((Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))) - 1 ))) (PreH14 : (tpl = (LitMap (template_literal_113)))) (PreH15 : ((StringLength (template_literal_113)) = 56)) (PreH16 : (rows_well_formed_113 rows lst_size_pre )) (PreH17 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH18 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH19 : (problem_113_pre_z rows )) (PreH20 : ((Zlength (output_rows)) = i)) (PreH21 : ((Zlength (output_ptrs)) = i)) (PreH22 : (odd_count_state_113 rows i output_rows )) (PreH23 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH24 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) (PreH25 : (template_fill_state_113 t (decimal_digits_113 (sum)) k out_prefix )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "ch" ) )) # Int  |-> (Znth t (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0))
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.seg row_out 0 k out_prefix )
  **  (CharArray.undef_seg row_out k (outlen + 1 ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (105 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 105) ”
.

Definition odd_count_safety_wit_37 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (row_ptr: Z) (out_prefix: (@list Z)) (ch_v: Z) (i: Z) (t: Z) (out: Z) (data: Z) (numbuf: Z) (row_out: Z) (n: Z) (sum: Z) (numlen: Z) (outlen: Z) (tpl: Z) (k: Z) (retval: Z) (PreH1 : (retval = (row_out + (k * sizeof(CHAR) ) ))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (0 <= 1)) (PreH4 : (0 <= i)) (PreH5 : (i < lst_size_pre)) (PreH6 : (0 <= t)) (PreH7 : (t < 56)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (numbuf <> 0)) (PreH11 : (row_out <> 0)) (PreH12 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH13 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH14 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH15 : (0 <= numlen)) (PreH16 : (numlen < INT_MAX)) (PreH17 : (all_ascii (decimal_digits_113 (sum)) )) (PreH18 : (outlen = ((Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))) - 1 ))) (PreH19 : (ch_v = 105)) (PreH20 : (tpl = (LitMap (template_literal_113)))) (PreH21 : ((StringLength (template_literal_113)) = 56)) (PreH22 : ((k + numlen ) <= (outlen + 1 ))) (PreH23 : (rows_well_formed_113 rows lst_size_pre )) (PreH24 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH25 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH26 : (problem_113_pre_z rows )) (PreH27 : ((Zlength (output_rows)) = i)) (PreH28 : ((Zlength (output_ptrs)) = i)) (PreH29 : (odd_count_state_113 rows i output_rows )) (PreH30 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH31 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) (PreH32 : (template_fill_state_113 t (decimal_digits_113 (sum)) k out_prefix )) ,
  (CharArray.full (row_out + (k * sizeof(CHAR) ) ) numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.seg row_out 0 k out_prefix )
  **  (CharArray.undef_seg row_out (k + numlen ) (outlen + 1 ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((k + numlen ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + numlen )) ”
) \/
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (row_ptr: Z) (out_prefix: (@list Z)) (ch_v: Z) (i: Z) (t: Z) (out: Z) (data: Z) (numbuf: Z) (row_out: Z) (n: Z) (sum: Z) (numlen: Z) (outlen: Z) (tpl: Z) (k: Z) (retval: Z) (PreH1 : (retval = (row_out + (k * sizeof(CHAR) ) ))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (0 <= 1)) (PreH4 : (0 <= i)) (PreH5 : (i < lst_size_pre)) (PreH6 : (0 <= t)) (PreH7 : (t < 56)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (numbuf <> 0)) (PreH11 : (row_out <> 0)) (PreH12 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH13 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH14 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH15 : (0 <= numlen)) (PreH16 : (numlen < INT_MAX)) (PreH17 : (all_ascii (decimal_digits_113 (sum)) )) (PreH18 : (outlen = ((Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))) - 1 ))) (PreH19 : (ch_v = 105)) (PreH20 : (tpl = (LitMap (template_literal_113)))) (PreH21 : ((StringLength (template_literal_113)) = 56)) (PreH22 : ((k + numlen ) <= (outlen + 1 ))) (PreH23 : (rows_well_formed_113 rows lst_size_pre )) (PreH24 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH25 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH26 : (problem_113_pre_z rows )) (PreH27 : ((Zlength (output_rows)) = i)) (PreH28 : ((Zlength (output_ptrs)) = i)) (PreH29 : (odd_count_state_113 rows i output_rows )) (PreH30 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH31 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) (PreH32 : (template_fill_state_113 t (decimal_digits_113 (sum)) k out_prefix )) ,
  (CharArray.full (row_out + (k * sizeof(CHAR) ) ) numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.seg row_out 0 k out_prefix )
  **  (CharArray.undef_seg row_out (k + numlen ) (outlen + 1 ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((k + numlen ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + numlen )) ”
).

Definition odd_count_safety_wit_37_split_goal_1 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (row_ptr: Z) (out_prefix: (@list Z)) (ch_v: Z) (i: Z) (t: Z) (out: Z) (data: Z) (numbuf: Z) (row_out: Z) (n: Z) (sum: Z) (numlen: Z) (outlen: Z) (tpl: Z) (k: Z) (retval: Z) (PreH1 : (retval = (row_out + (k * sizeof(CHAR) ) ))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (0 <= 1)) (PreH4 : (0 <= i)) (PreH5 : (i < lst_size_pre)) (PreH6 : (0 <= t)) (PreH7 : (t < 56)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (numbuf <> 0)) (PreH11 : (row_out <> 0)) (PreH12 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH13 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH14 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH15 : (0 <= numlen)) (PreH16 : (numlen < INT_MAX)) (PreH17 : (all_ascii (decimal_digits_113 (sum)) )) (PreH18 : (outlen = ((Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))) - 1 ))) (PreH19 : (ch_v = 105)) (PreH20 : (tpl = (LitMap (template_literal_113)))) (PreH21 : ((StringLength (template_literal_113)) = 56)) (PreH22 : ((k + numlen ) <= (outlen + 1 ))) (PreH23 : (rows_well_formed_113 rows lst_size_pre )) (PreH24 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH25 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH26 : (problem_113_pre_z rows )) (PreH27 : ((Zlength (output_rows)) = i)) (PreH28 : ((Zlength (output_ptrs)) = i)) (PreH29 : (odd_count_state_113 rows i output_rows )) (PreH30 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH31 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) (PreH32 : (template_fill_state_113 t (decimal_digits_113 (sum)) k out_prefix )) ,
  (CharArray.full (row_out + (k * sizeof(CHAR) ) ) numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.seg row_out 0 k out_prefix )
  **  (CharArray.undef_seg row_out (k + numlen ) (outlen + 1 ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((k + numlen ) <= INT_MAX) ”
.

Definition odd_count_safety_wit_37_split_goal_2 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (row_ptr: Z) (out_prefix: (@list Z)) (ch_v: Z) (i: Z) (t: Z) (out: Z) (data: Z) (numbuf: Z) (row_out: Z) (n: Z) (sum: Z) (numlen: Z) (outlen: Z) (tpl: Z) (k: Z) (retval: Z) (PreH1 : (retval = (row_out + (k * sizeof(CHAR) ) ))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (0 <= 1)) (PreH4 : (0 <= i)) (PreH5 : (i < lst_size_pre)) (PreH6 : (0 <= t)) (PreH7 : (t < 56)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (numbuf <> 0)) (PreH11 : (row_out <> 0)) (PreH12 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH13 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH14 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH15 : (0 <= numlen)) (PreH16 : (numlen < INT_MAX)) (PreH17 : (all_ascii (decimal_digits_113 (sum)) )) (PreH18 : (outlen = ((Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))) - 1 ))) (PreH19 : (ch_v = 105)) (PreH20 : (tpl = (LitMap (template_literal_113)))) (PreH21 : ((StringLength (template_literal_113)) = 56)) (PreH22 : ((k + numlen ) <= (outlen + 1 ))) (PreH23 : (rows_well_formed_113 rows lst_size_pre )) (PreH24 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH25 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH26 : (problem_113_pre_z rows )) (PreH27 : ((Zlength (output_rows)) = i)) (PreH28 : ((Zlength (output_ptrs)) = i)) (PreH29 : (odd_count_state_113 rows i output_rows )) (PreH30 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH31 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) (PreH32 : (template_fill_state_113 t (decimal_digits_113 (sum)) k out_prefix )) ,
  (CharArray.full (row_out + (k * sizeof(CHAR) ) ) numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.seg row_out 0 k out_prefix )
  **  (CharArray.undef_seg row_out (k + numlen ) (outlen + 1 ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((INT_MIN) <= (k + numlen )) ”
.

Definition odd_count_safety_wit_38 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (row_ptr: Z) (out_prefix: (@list Z)) (ch_v: Z) (i: Z) (t: Z) (out: Z) (data: Z) (numbuf: Z) (row_out: Z) (n: Z) (sum: Z) (numlen: Z) (outlen: Z) (tpl: Z) (k: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH2 : (0 <= 1)) (PreH3 : (0 <= numlen)) (PreH4 : (0 <= i)) (PreH5 : (i < lst_size_pre)) (PreH6 : (0 <= t)) (PreH7 : (t < 56)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (numbuf <> 0)) (PreH11 : (row_out <> 0)) (PreH12 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH13 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH14 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH15 : (outlen = ((Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))) - 1 ))) (PreH16 : (ch_v <> 105)) (PreH17 : (0 <= ch_v)) (PreH18 : (ch_v <= 127)) (PreH19 : (tpl = (LitMap (template_literal_113)))) (PreH20 : ((StringLength (template_literal_113)) = 56)) (PreH21 : ((k + 1 ) <= (outlen + 1 ))) (PreH22 : (rows_well_formed_113 rows lst_size_pre )) (PreH23 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH24 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH25 : (problem_113_pre_z rows )) (PreH26 : ((Zlength (output_rows)) = i)) (PreH27 : ((Zlength (output_ptrs)) = i)) (PreH28 : (odd_count_state_113 rows i output_rows )) (PreH29 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH30 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) (PreH31 : (template_fill_state_113 t (decimal_digits_113 (sum)) k out_prefix )) ,
  (CharArray.seg row_out 0 (k + 1 ) (app (out_prefix) ((cons (ch_v) ((@nil Z))))) )
  **  (CharArray.undef_seg row_out (k + 1 ) (k + 1 ) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.undef_seg row_out (k + 1 ) (outlen + 1 ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
) \/
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (row_ptr: Z) (out_prefix: (@list Z)) (ch_v: Z) (i: Z) (t: Z) (out: Z) (data: Z) (numbuf: Z) (row_out: Z) (n: Z) (sum: Z) (numlen: Z) (outlen: Z) (tpl: Z) (k: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH2 : (0 <= 1)) (PreH3 : (0 <= numlen)) (PreH4 : (0 <= i)) (PreH5 : (i < lst_size_pre)) (PreH6 : (0 <= t)) (PreH7 : (t < 56)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (numbuf <> 0)) (PreH11 : (row_out <> 0)) (PreH12 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH13 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH14 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH15 : (outlen = ((Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))) - 1 ))) (PreH16 : (ch_v <> 105)) (PreH17 : (0 <= ch_v)) (PreH18 : (ch_v <= 127)) (PreH19 : (tpl = (LitMap (template_literal_113)))) (PreH20 : ((StringLength (template_literal_113)) = 56)) (PreH21 : ((k + 1 ) <= (outlen + 1 ))) (PreH22 : (rows_well_formed_113 rows lst_size_pre )) (PreH23 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH24 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH25 : (problem_113_pre_z rows )) (PreH26 : ((Zlength (output_rows)) = i)) (PreH27 : ((Zlength (output_ptrs)) = i)) (PreH28 : (odd_count_state_113 rows i output_rows )) (PreH29 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH30 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) (PreH31 : (template_fill_state_113 t (decimal_digits_113 (sum)) k out_prefix )) ,
  (CharArray.seg row_out 0 (k + 1 ) (app (out_prefix) ((cons (ch_v) ((@nil Z))))) )
  **  (CharArray.undef_seg row_out (k + 1 ) (k + 1 ) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.undef_seg row_out (k + 1 ) (outlen + 1 ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
).

Definition odd_count_safety_wit_38_split_goal_1 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (row_ptr: Z) (out_prefix: (@list Z)) (ch_v: Z) (i: Z) (t: Z) (out: Z) (data: Z) (numbuf: Z) (row_out: Z) (n: Z) (sum: Z) (numlen: Z) (outlen: Z) (tpl: Z) (k: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH2 : (0 <= 1)) (PreH3 : (0 <= numlen)) (PreH4 : (0 <= i)) (PreH5 : (i < lst_size_pre)) (PreH6 : (0 <= t)) (PreH7 : (t < 56)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (numbuf <> 0)) (PreH11 : (row_out <> 0)) (PreH12 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH13 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH14 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH15 : (outlen = ((Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))) - 1 ))) (PreH16 : (ch_v <> 105)) (PreH17 : (0 <= ch_v)) (PreH18 : (ch_v <= 127)) (PreH19 : (tpl = (LitMap (template_literal_113)))) (PreH20 : ((StringLength (template_literal_113)) = 56)) (PreH21 : ((k + 1 ) <= (outlen + 1 ))) (PreH22 : (rows_well_formed_113 rows lst_size_pre )) (PreH23 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH24 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH25 : (problem_113_pre_z rows )) (PreH26 : ((Zlength (output_rows)) = i)) (PreH27 : ((Zlength (output_ptrs)) = i)) (PreH28 : (odd_count_state_113 rows i output_rows )) (PreH29 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH30 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) (PreH31 : (template_fill_state_113 t (decimal_digits_113 (sum)) k out_prefix )) ,
  (CharArray.seg row_out 0 (k + 1 ) (app (out_prefix) ((cons (ch_v) ((@nil Z))))) )
  **  (CharArray.undef_seg row_out (k + 1 ) (k + 1 ) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.undef_seg row_out (k + 1 ) (outlen + 1 ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((k + 1 ) <= INT_MAX) ”
.

Definition odd_count_safety_wit_38_split_goal_2 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (row_ptr: Z) (out_prefix: (@list Z)) (ch_v: Z) (i: Z) (t: Z) (out: Z) (data: Z) (numbuf: Z) (row_out: Z) (n: Z) (sum: Z) (numlen: Z) (outlen: Z) (tpl: Z) (k: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH2 : (0 <= 1)) (PreH3 : (0 <= numlen)) (PreH4 : (0 <= i)) (PreH5 : (i < lst_size_pre)) (PreH6 : (0 <= t)) (PreH7 : (t < 56)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (numbuf <> 0)) (PreH11 : (row_out <> 0)) (PreH12 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH13 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH14 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH15 : (outlen = ((Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))) - 1 ))) (PreH16 : (ch_v <> 105)) (PreH17 : (0 <= ch_v)) (PreH18 : (ch_v <= 127)) (PreH19 : (tpl = (LitMap (template_literal_113)))) (PreH20 : ((StringLength (template_literal_113)) = 56)) (PreH21 : ((k + 1 ) <= (outlen + 1 ))) (PreH22 : (rows_well_formed_113 rows lst_size_pre )) (PreH23 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH24 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH25 : (problem_113_pre_z rows )) (PreH26 : ((Zlength (output_rows)) = i)) (PreH27 : ((Zlength (output_ptrs)) = i)) (PreH28 : (odd_count_state_113 rows i output_rows )) (PreH29 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH30 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) (PreH31 : (template_fill_state_113 t (decimal_digits_113 (sum)) k out_prefix )) ,
  (CharArray.seg row_out 0 (k + 1 ) (app (out_prefix) ((cons (ch_v) ((@nil Z))))) )
  **  (CharArray.undef_seg row_out (k + 1 ) (k + 1 ) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.undef_seg row_out (k + 1 ) (outlen + 1 ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition odd_count_safety_wit_39 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (row_ptr: Z) (out_prefix: (@list Z)) (ch_v: Z) (i: Z) (t: Z) (out: Z) (data: Z) (numbuf: Z) (row_out: Z) (n: Z) (sum: Z) (numlen: Z) (outlen: Z) (tpl: Z) (k: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH2 : (0 <= 1)) (PreH3 : (0 <= numlen)) (PreH4 : (0 <= i)) (PreH5 : (i < lst_size_pre)) (PreH6 : (0 <= t)) (PreH7 : (t < 56)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (numbuf <> 0)) (PreH11 : (row_out <> 0)) (PreH12 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH13 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH14 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH15 : (outlen = ((Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))) - 1 ))) (PreH16 : (ch_v <> 105)) (PreH17 : (0 <= ch_v)) (PreH18 : (ch_v <= 127)) (PreH19 : (tpl = (LitMap (template_literal_113)))) (PreH20 : ((StringLength (template_literal_113)) = 56)) (PreH21 : ((k + 1 ) <= (outlen + 1 ))) (PreH22 : (rows_well_formed_113 rows lst_size_pre )) (PreH23 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH24 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH25 : (problem_113_pre_z rows )) (PreH26 : ((Zlength (output_rows)) = i)) (PreH27 : ((Zlength (output_ptrs)) = i)) (PreH28 : (odd_count_state_113 rows i output_rows )) (PreH29 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH30 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) (PreH31 : (template_fill_state_113 t (decimal_digits_113 (sum)) k out_prefix )) ,
  (CharArray.seg row_out 0 (k + 1 ) (app (out_prefix) ((cons (ch_v) ((@nil Z))))) )
  **  (CharArray.undef_seg row_out (k + 1 ) (k + 1 ) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.undef_seg row_out (k + 1 ) (outlen + 1 ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition odd_count_safety_wit_40 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (row_ptr: Z) (out_prefix: (@list Z)) (ch_v: Z) (i: Z) (t: Z) (out: Z) (data: Z) (numbuf: Z) (row_out: Z) (n: Z) (sum: Z) (numlen: Z) (outlen: Z) (tpl: Z) (k: Z) (retval: Z) (PreH1 : (retval = (row_out + (k * sizeof(CHAR) ) ))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (0 <= 1)) (PreH4 : (0 <= i)) (PreH5 : (i < lst_size_pre)) (PreH6 : (0 <= t)) (PreH7 : (t < 56)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (numbuf <> 0)) (PreH11 : (row_out <> 0)) (PreH12 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH13 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH14 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH15 : (0 <= numlen)) (PreH16 : (numlen < INT_MAX)) (PreH17 : (all_ascii (decimal_digits_113 (sum)) )) (PreH18 : (outlen = ((Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))) - 1 ))) (PreH19 : (ch_v = 105)) (PreH20 : (tpl = (LitMap (template_literal_113)))) (PreH21 : ((StringLength (template_literal_113)) = 56)) (PreH22 : ((k + numlen ) <= (outlen + 1 ))) (PreH23 : (rows_well_formed_113 rows lst_size_pre )) (PreH24 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH25 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH26 : (problem_113_pre_z rows )) (PreH27 : ((Zlength (output_rows)) = i)) (PreH28 : ((Zlength (output_ptrs)) = i)) (PreH29 : (odd_count_state_113 rows i output_rows )) (PreH30 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH31 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) (PreH32 : (template_fill_state_113 t (decimal_digits_113 (sum)) k out_prefix )) ,
  (CharArray.full (row_out + (k * sizeof(CHAR) ) ) numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "k" ) )) # Int  |-> (k + numlen ))
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.seg row_out 0 k out_prefix )
  **  (CharArray.undef_seg row_out (k + numlen ) (outlen + 1 ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((t + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (t + 1 )) ”
.

Definition odd_count_safety_wit_41 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (row_ptr: Z) (out_prefix: (@list Z)) (ch_v: Z) (i: Z) (t: Z) (out: Z) (data: Z) (numbuf: Z) (row_out: Z) (n: Z) (sum: Z) (numlen: Z) (outlen: Z) (tpl: Z) (k: Z) (retval: Z) (PreH1 : (retval = (row_out + (k * sizeof(CHAR) ) ))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (0 <= 1)) (PreH4 : (0 <= i)) (PreH5 : (i < lst_size_pre)) (PreH6 : (0 <= t)) (PreH7 : (t < 56)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (numbuf <> 0)) (PreH11 : (row_out <> 0)) (PreH12 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH13 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH14 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH15 : (0 <= numlen)) (PreH16 : (numlen < INT_MAX)) (PreH17 : (all_ascii (decimal_digits_113 (sum)) )) (PreH18 : (outlen = ((Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))) - 1 ))) (PreH19 : (ch_v = 105)) (PreH20 : (tpl = (LitMap (template_literal_113)))) (PreH21 : ((StringLength (template_literal_113)) = 56)) (PreH22 : ((k + numlen ) <= (outlen + 1 ))) (PreH23 : (rows_well_formed_113 rows lst_size_pre )) (PreH24 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH25 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH26 : (problem_113_pre_z rows )) (PreH27 : ((Zlength (output_rows)) = i)) (PreH28 : ((Zlength (output_ptrs)) = i)) (PreH29 : (odd_count_state_113 rows i output_rows )) (PreH30 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH31 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) (PreH32 : (template_fill_state_113 t (decimal_digits_113 (sum)) k out_prefix )) ,
  (CharArray.full (row_out + (k * sizeof(CHAR) ) ) numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "k" ) )) # Int  |-> (k + numlen ))
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.seg row_out 0 k out_prefix )
  **  (CharArray.undef_seg row_out (k + numlen ) (outlen + 1 ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition odd_count_safety_wit_42 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (row_ptr: Z) (out_prefix: (@list Z)) (ch_v: Z) (i: Z) (t: Z) (out: Z) (data: Z) (numbuf: Z) (row_out: Z) (n: Z) (sum: Z) (numlen: Z) (outlen: Z) (tpl: Z) (k: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH2 : (0 <= 1)) (PreH3 : (0 <= numlen)) (PreH4 : (0 <= i)) (PreH5 : (i < lst_size_pre)) (PreH6 : (0 <= t)) (PreH7 : (t < 56)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (numbuf <> 0)) (PreH11 : (row_out <> 0)) (PreH12 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH13 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH14 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH15 : (outlen = ((Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))) - 1 ))) (PreH16 : (ch_v <> 105)) (PreH17 : (0 <= ch_v)) (PreH18 : (ch_v <= 127)) (PreH19 : (tpl = (LitMap (template_literal_113)))) (PreH20 : ((StringLength (template_literal_113)) = 56)) (PreH21 : ((k + 1 ) <= (outlen + 1 ))) (PreH22 : (rows_well_formed_113 rows lst_size_pre )) (PreH23 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH24 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH25 : (problem_113_pre_z rows )) (PreH26 : ((Zlength (output_rows)) = i)) (PreH27 : ((Zlength (output_ptrs)) = i)) (PreH28 : (odd_count_state_113 rows i output_rows )) (PreH29 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH30 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) (PreH31 : (template_fill_state_113 t (decimal_digits_113 (sum)) k out_prefix )) ,
  (CharArray.seg row_out 0 (k + 1 ) (app (out_prefix) ((cons (ch_v) ((@nil Z))))) )
  **  (CharArray.undef_seg row_out (k + 1 ) (k + 1 ) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.undef_seg row_out (k + 1 ) (outlen + 1 ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((t + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (t + 1 )) ”
.

Definition odd_count_safety_wit_43 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (row_ptr: Z) (out_prefix: (@list Z)) (ch_v: Z) (i: Z) (t: Z) (out: Z) (data: Z) (numbuf: Z) (row_out: Z) (n: Z) (sum: Z) (numlen: Z) (outlen: Z) (tpl: Z) (k: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH2 : (0 <= 1)) (PreH3 : (0 <= numlen)) (PreH4 : (0 <= i)) (PreH5 : (i < lst_size_pre)) (PreH6 : (0 <= t)) (PreH7 : (t < 56)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (numbuf <> 0)) (PreH11 : (row_out <> 0)) (PreH12 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH13 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH14 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH15 : (outlen = ((Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))) - 1 ))) (PreH16 : (ch_v <> 105)) (PreH17 : (0 <= ch_v)) (PreH18 : (ch_v <= 127)) (PreH19 : (tpl = (LitMap (template_literal_113)))) (PreH20 : ((StringLength (template_literal_113)) = 56)) (PreH21 : ((k + 1 ) <= (outlen + 1 ))) (PreH22 : (rows_well_formed_113 rows lst_size_pre )) (PreH23 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH24 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH25 : (problem_113_pre_z rows )) (PreH26 : ((Zlength (output_rows)) = i)) (PreH27 : ((Zlength (output_ptrs)) = i)) (PreH28 : (odd_count_state_113 rows i output_rows )) (PreH29 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH30 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) (PreH31 : (template_fill_state_113 t (decimal_digits_113 (sum)) k out_prefix )) ,
  (CharArray.seg row_out 0 (k + 1 ) (app (out_prefix) ((cons (ch_v) ((@nil Z))))) )
  **  (CharArray.undef_seg row_out (k + 1 ) (k + 1 ) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.undef_seg row_out (k + 1 ) (outlen + 1 ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition odd_count_safety_wit_44 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (row_ptr: Z) (out_prefix: (@list Z)) (ch_v: Z) (i: Z) (out: Z) (data: Z) (numbuf: Z) (row_out: Z) (n: Z) (sum: Z) (numlen: Z) (outlen: Z) (k: Z) (t: Z) (tpl: Z) (PreH1 : (0 <= i)) (PreH2 : (i < lst_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (numbuf <> 0)) (PreH6 : (row_out <> 0)) (PreH7 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH8 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH9 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH10 : (outlen = ((Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))) - 1 ))) (PreH11 : (k = outlen)) (PreH12 : (t = 56)) (PreH13 : (0 <= ch_v)) (PreH14 : (ch_v <= 127)) (PreH15 : (tpl = (LitMap (template_literal_113)))) (PreH16 : ((StringLength (template_literal_113)) = 56)) (PreH17 : (rows_well_formed_113 rows lst_size_pre )) (PreH18 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH19 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH20 : (problem_113_pre_z rows )) (PreH21 : ((Zlength (output_rows)) = i)) (PreH22 : ((Zlength (output_ptrs)) = i)) (PreH23 : (odd_count_state_113 rows i output_rows )) (PreH24 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH25 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.seg row_out 0 k out_prefix )
  **  (CharArray.undef_seg row_out k (k + 1 ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition odd_count_safety_wit_45 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (row_ptr: Z) (out_prefix: (@list Z)) (ch_v: Z) (i: Z) (out: Z) (data: Z) (numbuf: Z) (row_out: Z) (n: Z) (sum: Z) (numlen: Z) (outlen: Z) (k: Z) (t: Z) (tpl: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH2 : (0 <= 1)) (PreH3 : (0 <= numlen)) (PreH4 : (0 <= i)) (PreH5 : (i < lst_size_pre)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (numbuf <> 0)) (PreH9 : (row_out <> 0)) (PreH10 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH11 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH12 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH13 : (outlen = ((Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))) - 1 ))) (PreH14 : (k = outlen)) (PreH15 : (t = 56)) (PreH16 : (0 <= ch_v)) (PreH17 : (ch_v <= 127)) (PreH18 : (tpl = (LitMap (template_literal_113)))) (PreH19 : ((StringLength (template_literal_113)) = 56)) (PreH20 : (rows_well_formed_113 rows lst_size_pre )) (PreH21 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH22 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH23 : (problem_113_pre_z rows )) (PreH24 : ((Zlength (output_rows)) = i)) (PreH25 : ((Zlength (output_ptrs)) = i)) (PreH26 : (odd_count_state_113 rows i output_rows )) (PreH27 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH28 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  (PtrArray.seg data 0 (i + 1 ) (app (output_ptrs) ((cons (row_out) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (i + 1 ) lst_size_pre )
  **  (CharArray.seg row_out 0 (k + 1 ) (app (out_prefix) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition odd_count_entail_wit_1 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (0 <= lst_size_pre)) (PreH5 : (lst_size_pre <= 100)) (PreH6 : (rows_well_formed_113 rows lst_size_pre )) (PreH7 : forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p_3) (rows)))))))) + 1 ) < 32))) (PreH8 : forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_4) (rows)))))) < INT_MAX))) (PreH9 : (problem_113_pre_z rows )) ,
  (CharArray.undef_full retval_3 32 )
  **  (GlobalStrings LitMap )
  **  (PtrArray.undef_full retval_2 lst_size_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.full lst_pre lst_size_pre rows )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval_3 <> 0) ” 
  &&  “ (((LitMap (("the number of odd elements in the string i of the input."%string))) + (0 * sizeof(CHAR) ) ) = (LitMap (template_literal_113))) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ ((Zlength (output_rows)) = 0) ” 
  &&  “ ((Zlength (output_ptrs)) = 0) ” 
  &&  “ (odd_count_state_113 rows 0 output_rows ) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.full lst_pre lst_size_pre rows )
  **  (PtrArray.seg retval_2 0 0 output_ptrs )
  **  (PtrArray.undef_seg retval_2 0 lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.undef_full retval_3 32 )
  **  (GlobalStrings LitMap )
) \/
(
forall (lst_size_pre: Z) (rows: (@list (@list Z))) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (0 <= lst_size_pre)) (PreH5 : (lst_size_pre <= 100)) (PreH6 : (rows_well_formed_113 rows lst_size_pre )) (PreH7 : forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p_3) (rows)))))))) + 1 ) < 32))) (PreH8 : forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_4) (rows)))))) < INT_MAX))) (PreH9 : (problem_113_pre_z rows )) ,
  (CharArray.undef_full retval_3 32 )
  **  (GlobalStrings LitMap )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval_3 <> 0) ” 
  &&  “ (((LitMap (("the number of odd elements in the string i of the input."%string))) + (0 * sizeof(CHAR) ) ) = (LitMap (template_literal_113))) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ ((Zlength (output_rows)) = 0) ” 
  &&  “ ((Zlength ((@nil Z))) = 0) ” 
  &&  “ (odd_count_state_113 rows 0 output_rows ) ”
  &&  (odd_count_rows_heap_113 (@nil Z) output_rows )
  **  (CharArray.undef_full retval_3 32 )
  **  (GlobalStrings LitMap )
).

Definition odd_count_entail_wit_2 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (tpl: Z) (numbuf: Z) (data: Z) (out: Z) (i: Z) (PreH1 : (i < lst_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= lst_size_pre)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (numbuf <> 0)) (PreH7 : (tpl = (LitMap (template_literal_113)))) (PreH8 : (rows_well_formed_113 rows lst_size_pre )) (PreH9 : forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p_3) (rows)))))))) + 1 ) < 32))) (PreH10 : forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_4) (rows)))))) < INT_MAX))) (PreH11 : (problem_113_pre_z rows )) (PreH12 : ((Zlength (output_rows_2)) = i)) (PreH13 : ((Zlength (output_ptrs_2)) = i)) (PreH14 : (odd_count_state_113 rows i output_rows_2 )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.full lst_pre lst_size_pre rows )
  **  (PtrArray.seg data 0 i output_ptrs_2 )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
|--
  EX (row_ptr: Z)  (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (numbuf <> 0) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ ((Zlength (output_rows)) = i) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ ((row_at_113 (i) (rows)) = (c_string ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) ) ” 
  &&  “ ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX) ”
  &&  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((row_at_113 (i) (rows)))) (row_at_113 (i) (rows)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
) \/
(
forall (lst_size_pre: Z) (rows: (@list (@list Z))) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (tpl: Z) (numbuf: Z) (data: Z) (out: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < lst_size_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= lst_size_pre)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (numbuf <> 0)) (PreH8 : (tpl = (LitMap (template_literal_113)))) (PreH9 : (rows_well_formed_113 rows lst_size_pre )) (PreH10 : forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p_3) (rows)))))))) + 1 ) < 32))) (PreH11 : forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_4) (rows)))))) < INT_MAX))) (PreH12 : (problem_113_pre_z rows )) (PreH13 : ((Zlength (output_rows_2)) = i)) (PreH14 : ((Zlength (output_ptrs_2)) = i)) (PreH15 : (odd_count_state_113 rows i output_rows_2 )) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (numbuf <> 0) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ ((Zlength (output_rows)) = i) ” 
  &&  “ ((Zlength (output_ptrs_2)) = i) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ ((row_at_113 (i) (rows)) = (c_string ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) ) ” 
  &&  “ ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX) ”
  &&  (CharArray.full row_ptr_2 (Zlength ((row_at_113 (i) (rows)))) (row_at_113 (i) (rows)) )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
).

Definition odd_count_entail_wit_3 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (row_ptr: Z) (i: Z) (out: Z) (data: Z) (numbuf: Z) (tpl: Z) (PreH1 : (0 <= i)) (PreH2 : (i < lst_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (numbuf <> 0)) (PreH6 : (tpl = (LitMap (template_literal_113)))) (PreH7 : (rows_well_formed_113 rows lst_size_pre )) (PreH8 : forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p_3) (rows)))))))) + 1 ) < 32))) (PreH9 : forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_4) (rows)))))) < INT_MAX))) (PreH10 : (problem_113_pre_z rows )) (PreH11 : ((Zlength (output_rows_2)) = i)) (PreH12 : ((Zlength (output_ptrs_2)) = i)) (PreH13 : (odd_count_state_113 rows i output_rows_2 )) (PreH14 : ((row_at_113 (i) (rows)) = (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH15 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH16 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((row_at_113 (i) (rows)))) (row_at_113 (i) (rows)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs_2 )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (numbuf <> 0) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ ((Zlength (output_rows)) = i) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) ) ” 
  &&  “ ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX) ”
  &&  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
) \/
(
forall (lst_size_pre: Z) (rows: (@list (@list Z))) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (row_ptr: Z) (i: Z) (out: Z) (data: Z) (numbuf: Z) (tpl: Z) (PreH1 : (0 <= (Zlength ((row_at_113 (i) (rows)))))) (PreH2 : (0 <= i)) (PreH3 : (i < lst_size_pre)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (numbuf <> 0)) (PreH7 : (tpl = (LitMap (template_literal_113)))) (PreH8 : (rows_well_formed_113 rows lst_size_pre )) (PreH9 : forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p_3) (rows)))))))) + 1 ) < 32))) (PreH10 : forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_4) (rows)))))) < INT_MAX))) (PreH11 : (problem_113_pre_z rows )) (PreH12 : ((Zlength (output_rows_2)) = i)) (PreH13 : ((Zlength (output_ptrs_2)) = i)) (PreH14 : (odd_count_state_113 rows i output_rows_2 )) (PreH15 : ((row_at_113 (i) (rows)) = (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH16 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH17 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  (CharArray.full row_ptr (Zlength ((row_at_113 (i) (rows)))) (row_at_113 (i) (rows)) )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (numbuf <> 0) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ ((Zlength (output_rows)) = i) ” 
  &&  “ ((Zlength (output_ptrs_2)) = i) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) ) ” 
  &&  “ ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX) ”
  &&  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
).

Definition odd_count_entail_wit_4 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (row_ptr: Z) (i: Z) (out: Z) (data: Z) (numbuf: Z) (tpl: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < lst_size_pre)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (numbuf <> 0)) (PreH8 : (tpl = (LitMap (template_literal_113)))) (PreH9 : (rows_well_formed_113 rows lst_size_pre )) (PreH10 : forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p_3) (rows)))))))) + 1 ) < 32))) (PreH11 : forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_4) (rows)))))) < INT_MAX))) (PreH12 : (problem_113_pre_z rows )) (PreH13 : ((Zlength (output_rows_2)) = i)) (PreH14 : ((Zlength (output_ptrs_2)) = i)) (PreH15 : (odd_count_state_113 rows i output_rows_2 )) (PreH16 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH17 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs_2 )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (numbuf <> 0) ” 
  &&  “ (retval = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (0 = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (0))) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ ((Zlength (output_rows)) = i) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) ) ” 
  &&  “ ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX) ”
  &&  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
) \/
(
forall (lst_size_pre: Z) (rows: (@list (@list Z))) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (i: Z) (out: Z) (data: Z) (numbuf: Z) (tpl: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < lst_size_pre)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (numbuf <> 0)) (PreH8 : (tpl = (LitMap (template_literal_113)))) (PreH9 : (rows_well_formed_113 rows lst_size_pre )) (PreH10 : forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p_3) (rows)))))))) + 1 ) < 32))) (PreH11 : forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_4) (rows)))))) < INT_MAX))) (PreH12 : (problem_113_pre_z rows )) (PreH13 : ((Zlength (output_rows_2)) = i)) (PreH14 : ((Zlength (output_ptrs_2)) = i)) (PreH15 : (odd_count_state_113 rows i output_rows_2 )) (PreH16 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH17 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (numbuf <> 0) ” 
  &&  “ (retval = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (0 = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (0))) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ ((Zlength (output_rows)) = i) ” 
  &&  “ ((Zlength (output_ptrs_2)) = i) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) ) ” 
  &&  “ ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX) ”
  &&  (odd_count_rows_heap_113 output_ptrs_2 output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
).

Definition odd_count_entail_wit_5_1 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (tpl: Z) (sum: Z) (row_ptr: Z) (numbuf: Z) (data: Z) (out: Z) (n: Z) (j: Z) (i: Z) (PreH1 : (((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) % ( 2 ) ) = 1)) (PreH2 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) <= 57)) (PreH3 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) >= 48)) (PreH4 : (j < n)) (PreH5 : (0 <= i)) (PreH6 : (i < lst_size_pre)) (PreH7 : (0 <= j)) (PreH8 : (j <= n)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (numbuf <> 0)) (PreH12 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH13 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH14 : (tpl = (LitMap (template_literal_113)))) (PreH15 : (rows_well_formed_113 rows lst_size_pre )) (PreH16 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH17 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH18 : (problem_113_pre_z rows )) (PreH19 : ((Zlength (output_rows_2)) = i)) (PreH20 : ((Zlength (output_ptrs_2)) = i)) (PreH21 : (odd_count_state_113 rows i output_rows_2 )) (PreH22 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH23 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs_2 )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= n) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (numbuf <> 0) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ ((sum + 1 ) = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) ((j + 1 )))) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ ((Zlength (output_rows)) = i) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) ) ” 
  &&  “ ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX) ”
  &&  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
) \/
(
forall (lst_size_pre: Z) (rows: (@list (@list Z))) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (tpl: Z) (sum: Z) (numbuf: Z) (data: Z) (out: Z) (n: Z) (j: Z) (i: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH2 : (((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) % ( 2 ) ) = 1)) (PreH3 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) <= 57)) (PreH4 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) >= 48)) (PreH5 : (j < n)) (PreH6 : (0 <= i)) (PreH7 : (i < lst_size_pre)) (PreH8 : (0 <= j)) (PreH9 : (j <= n)) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : (numbuf <> 0)) (PreH13 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH14 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH15 : (tpl = (LitMap (template_literal_113)))) (PreH16 : (rows_well_formed_113 rows lst_size_pre )) (PreH17 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH18 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH19 : (problem_113_pre_z rows )) (PreH20 : ((Zlength (output_rows_2)) = i)) (PreH21 : ((Zlength (output_ptrs_2)) = i)) (PreH22 : (odd_count_state_113 rows i output_rows_2 )) (PreH23 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH24 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= n) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (numbuf <> 0) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ ((sum + 1 ) = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) ((j + 1 )))) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ ((Zlength (output_rows)) = i) ” 
  &&  “ ((Zlength (output_ptrs_2)) = i) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) ) ” 
  &&  “ ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX) ”
  &&  (odd_count_rows_heap_113 output_ptrs_2 output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
).

Definition odd_count_entail_wit_5_2 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (tpl: Z) (sum: Z) (row_ptr: Z) (numbuf: Z) (data: Z) (out: Z) (n: Z) (j: Z) (i: Z) (PreH1 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) > 57)) (PreH2 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) >= 48)) (PreH3 : (j < n)) (PreH4 : (0 <= i)) (PreH5 : (i < lst_size_pre)) (PreH6 : (0 <= j)) (PreH7 : (j <= n)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (numbuf <> 0)) (PreH11 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH12 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH13 : (tpl = (LitMap (template_literal_113)))) (PreH14 : (rows_well_formed_113 rows lst_size_pre )) (PreH15 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH16 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH17 : (problem_113_pre_z rows )) (PreH18 : ((Zlength (output_rows_2)) = i)) (PreH19 : ((Zlength (output_ptrs_2)) = i)) (PreH20 : (odd_count_state_113 rows i output_rows_2 )) (PreH21 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH22 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs_2 )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= n) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (numbuf <> 0) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) ((j + 1 )))) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ ((Zlength (output_rows)) = i) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) ) ” 
  &&  “ ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX) ”
  &&  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
) \/
(
forall (lst_size_pre: Z) (rows: (@list (@list Z))) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (tpl: Z) (sum: Z) (numbuf: Z) (data: Z) (out: Z) (n: Z) (j: Z) (i: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH2 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) > 57)) (PreH3 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) >= 48)) (PreH4 : (j < n)) (PreH5 : (0 <= i)) (PreH6 : (i < lst_size_pre)) (PreH7 : (0 <= j)) (PreH8 : (j <= n)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (numbuf <> 0)) (PreH12 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH13 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH14 : (tpl = (LitMap (template_literal_113)))) (PreH15 : (rows_well_formed_113 rows lst_size_pre )) (PreH16 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH17 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH18 : (problem_113_pre_z rows )) (PreH19 : ((Zlength (output_rows_2)) = i)) (PreH20 : ((Zlength (output_ptrs_2)) = i)) (PreH21 : (odd_count_state_113 rows i output_rows_2 )) (PreH22 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH23 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= n) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (numbuf <> 0) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) ((j + 1 )))) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ ((Zlength (output_rows)) = i) ” 
  &&  “ ((Zlength (output_ptrs_2)) = i) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) ) ” 
  &&  “ ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX) ”
  &&  (odd_count_rows_heap_113 output_ptrs_2 output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
).

Definition odd_count_entail_wit_5_3 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (tpl: Z) (sum: Z) (row_ptr: Z) (numbuf: Z) (data: Z) (out: Z) (n: Z) (j: Z) (i: Z) (PreH1 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) < 48)) (PreH2 : (j < n)) (PreH3 : (0 <= i)) (PreH4 : (i < lst_size_pre)) (PreH5 : (0 <= j)) (PreH6 : (j <= n)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (numbuf <> 0)) (PreH10 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH11 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH12 : (tpl = (LitMap (template_literal_113)))) (PreH13 : (rows_well_formed_113 rows lst_size_pre )) (PreH14 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH15 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH16 : (problem_113_pre_z rows )) (PreH17 : ((Zlength (output_rows_2)) = i)) (PreH18 : ((Zlength (output_ptrs_2)) = i)) (PreH19 : (odd_count_state_113 rows i output_rows_2 )) (PreH20 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH21 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs_2 )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= n) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (numbuf <> 0) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) ((j + 1 )))) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ ((Zlength (output_rows)) = i) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) ) ” 
  &&  “ ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX) ”
  &&  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
) \/
(
forall (lst_size_pre: Z) (rows: (@list (@list Z))) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (tpl: Z) (sum: Z) (numbuf: Z) (data: Z) (out: Z) (n: Z) (j: Z) (i: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH2 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) < 48)) (PreH3 : (j < n)) (PreH4 : (0 <= i)) (PreH5 : (i < lst_size_pre)) (PreH6 : (0 <= j)) (PreH7 : (j <= n)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (numbuf <> 0)) (PreH11 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH12 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH13 : (tpl = (LitMap (template_literal_113)))) (PreH14 : (rows_well_formed_113 rows lst_size_pre )) (PreH15 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH16 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH17 : (problem_113_pre_z rows )) (PreH18 : ((Zlength (output_rows_2)) = i)) (PreH19 : ((Zlength (output_ptrs_2)) = i)) (PreH20 : (odd_count_state_113 rows i output_rows_2 )) (PreH21 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH22 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= n) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (numbuf <> 0) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) ((j + 1 )))) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ ((Zlength (output_rows)) = i) ” 
  &&  “ ((Zlength (output_ptrs_2)) = i) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) ) ” 
  &&  “ ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX) ”
  &&  (odd_count_rows_heap_113 output_ptrs_2 output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
).

Definition odd_count_entail_wit_5_4 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (tpl: Z) (sum: Z) (row_ptr: Z) (numbuf: Z) (data: Z) (out: Z) (n: Z) (j: Z) (i: Z) (PreH1 : (((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) % ( 2 ) ) <> 1)) (PreH2 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) <= 57)) (PreH3 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) >= 48)) (PreH4 : (j < n)) (PreH5 : (0 <= i)) (PreH6 : (i < lst_size_pre)) (PreH7 : (0 <= j)) (PreH8 : (j <= n)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (numbuf <> 0)) (PreH12 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH13 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH14 : (tpl = (LitMap (template_literal_113)))) (PreH15 : (rows_well_formed_113 rows lst_size_pre )) (PreH16 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH17 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH18 : (problem_113_pre_z rows )) (PreH19 : ((Zlength (output_rows_2)) = i)) (PreH20 : ((Zlength (output_ptrs_2)) = i)) (PreH21 : (odd_count_state_113 rows i output_rows_2 )) (PreH22 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH23 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs_2 )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= n) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (numbuf <> 0) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) ((j + 1 )))) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ ((Zlength (output_rows)) = i) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) ) ” 
  &&  “ ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX) ”
  &&  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
) \/
(
forall (lst_size_pre: Z) (rows: (@list (@list Z))) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (tpl: Z) (sum: Z) (numbuf: Z) (data: Z) (out: Z) (n: Z) (j: Z) (i: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH2 : (((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) % ( 2 ) ) <> 1)) (PreH3 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) <= 57)) (PreH4 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) >= 48)) (PreH5 : (j < n)) (PreH6 : (0 <= i)) (PreH7 : (i < lst_size_pre)) (PreH8 : (0 <= j)) (PreH9 : (j <= n)) (PreH10 : (out <> 0)) (PreH11 : (data <> 0)) (PreH12 : (numbuf <> 0)) (PreH13 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH14 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH15 : (tpl = (LitMap (template_literal_113)))) (PreH16 : (rows_well_formed_113 rows lst_size_pre )) (PreH17 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH18 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH19 : (problem_113_pre_z rows )) (PreH20 : ((Zlength (output_rows_2)) = i)) (PreH21 : ((Zlength (output_ptrs_2)) = i)) (PreH22 : (odd_count_state_113 rows i output_rows_2 )) (PreH23 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH24 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= n) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (numbuf <> 0) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) ((j + 1 )))) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ ((Zlength (output_rows)) = i) ” 
  &&  “ ((Zlength (output_ptrs_2)) = i) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) ) ” 
  &&  “ ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX) ”
  &&  (odd_count_rows_heap_113 output_ptrs_2 output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
).

Definition odd_count_entail_wit_6 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (tpl: Z) (sum: Z) (row_ptr: Z) (numbuf: Z) (data: Z) (out: Z) (n: Z) (j: Z) (i: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (0 <= 1)) (PreH3 : (0 <= retval)) (PreH4 : (retval = (Zlength ((decimal_digits_113 (sum)))))) (PreH5 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH6 : (j >= n)) (PreH7 : (0 <= i)) (PreH8 : (i < lst_size_pre)) (PreH9 : (0 <= j)) (PreH10 : (j <= n)) (PreH11 : (out <> 0)) (PreH12 : (data <> 0)) (PreH13 : (numbuf <> 0)) (PreH14 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH15 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH16 : (tpl = (LitMap (template_literal_113)))) (PreH17 : (rows_well_formed_113 rows lst_size_pre )) (PreH18 : forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p_3) (rows)))))))) + 1 ) < 32))) (PreH19 : forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_4) (rows)))))) < INT_MAX))) (PreH20 : (problem_113_pre_z rows )) (PreH21 : ((Zlength (output_rows_2)) = i)) (PreH22 : ((Zlength (output_ptrs_2)) = i)) (PreH23 : (odd_count_state_113 rows i output_rows_2 )) (PreH24 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH25 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  (CharArray.undef_full retval_2 ((56 + (4 * (retval - 1 ) ) ) + 1 ) )
  **  (CharArray.full numbuf retval (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs_2 )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (GlobalStrings LitMap )
|--
  EX (out_prefix: (@list Z))  (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (numbuf <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (retval = (Zlength ((decimal_digits_113 (sum))))) ” 
  &&  “ ((56 + (4 * (retval - 1 ) ) ) = ((Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))) - 1 )) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ ((StringLength (template_literal_113)) = 56) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ ((Zlength (output_rows)) = i) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) ) ” 
  &&  “ ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX) ” 
  &&  “ (template_fill_state_113 0 (decimal_digits_113 (sum)) 0 out_prefix ) ”
  &&  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.full numbuf retval (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.seg retval_2 0 0 out_prefix )
  **  (CharArray.undef_seg retval_2 0 ((56 + (4 * (retval - 1 ) ) ) + 1 ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
) \/
(
forall (lst_size_pre: Z) (rows: (@list (@list Z))) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (tpl: Z) (sum: Z) (numbuf: Z) (data: Z) (out: Z) (n: Z) (j: Z) (i: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (0 <= 1)) (PreH3 : (0 <= retval)) (PreH4 : (retval = (Zlength ((decimal_digits_113 (sum)))))) (PreH5 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH6 : (j >= n)) (PreH7 : (0 <= i)) (PreH8 : (i < lst_size_pre)) (PreH9 : (0 <= j)) (PreH10 : (j <= n)) (PreH11 : (out <> 0)) (PreH12 : (data <> 0)) (PreH13 : (numbuf <> 0)) (PreH14 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH15 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH16 : (tpl = (LitMap (template_literal_113)))) (PreH17 : (rows_well_formed_113 rows lst_size_pre )) (PreH18 : forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p_3) (rows)))))))) + 1 ) < 32))) (PreH19 : forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_4) (rows)))))) < INT_MAX))) (PreH20 : (problem_113_pre_z rows )) (PreH21 : ((Zlength (output_rows_2)) = i)) (PreH22 : ((Zlength (output_ptrs_2)) = i)) (PreH23 : (odd_count_state_113 rows i output_rows_2 )) (PreH24 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH25 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
  **  (CharArray.undef_full retval_2 ((56 + (4 * (retval - 1 ) ) ) + 1 ) )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (numbuf <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (retval = (Zlength ((decimal_digits_113 (sum))))) ” 
  &&  “ ((56 + (4 * (retval - 1 ) ) ) = ((Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))) - 1 )) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ ((StringLength (template_literal_113)) = 56) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ ((Zlength (output_rows)) = i) ” 
  &&  “ ((Zlength (output_ptrs_2)) = i) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) ) ” 
  &&  “ ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX) ” 
  &&  “ (template_fill_state_113 0 (decimal_digits_113 (sum)) 0 (@nil Z) ) ”
  &&  (CharArray.undef_full retval_2 ((56 + (4 * (retval - 1 ) ) ) + 1 ) )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
).

Definition odd_count_entail_wit_7 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (row_ptr: Z) (out_prefix_2: (@list Z)) (i: Z) (out: Z) (data: Z) (numbuf: Z) (row_out: Z) (n: Z) (sum: Z) (numlen: Z) (outlen: Z) (k: Z) (t: Z) (tpl: Z) (PreH1 : (0 <= i)) (PreH2 : (i < lst_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (numbuf <> 0)) (PreH6 : (row_out <> 0)) (PreH7 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH8 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH9 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH10 : (outlen = ((Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))) - 1 ))) (PreH11 : (k = 0)) (PreH12 : (t = 0)) (PreH13 : (tpl = (LitMap (template_literal_113)))) (PreH14 : ((StringLength (template_literal_113)) = 56)) (PreH15 : (rows_well_formed_113 rows lst_size_pre )) (PreH16 : forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p_3) (rows)))))))) + 1 ) < 32))) (PreH17 : forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_4) (rows)))))) < INT_MAX))) (PreH18 : (problem_113_pre_z rows )) (PreH19 : ((Zlength (output_rows_2)) = i)) (PreH20 : ((Zlength (output_ptrs_2)) = i)) (PreH21 : (odd_count_state_113 rows i output_rows_2 )) (PreH22 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH23 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) (PreH24 : (template_fill_state_113 t (decimal_digits_113 (sum)) k out_prefix_2 )) ,
  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs_2 )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.seg row_out 0 k out_prefix_2 )
  **  (CharArray.undef_seg row_out k (outlen + 1 ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  EX (out_prefix: (@list Z))  (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= t) ” 
  &&  “ (t <= 56) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (numbuf <> 0) ” 
  &&  “ (row_out <> 0) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (numlen = (Zlength ((decimal_digits_113 (sum))))) ” 
  &&  “ (outlen = ((Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))) - 1 )) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ ((StringLength (template_literal_113)) = 56) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ ((Zlength (output_rows)) = i) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) ) ” 
  &&  “ ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX) ” 
  &&  “ (template_fill_state_113 t (decimal_digits_113 (sum)) k out_prefix ) ”
  &&  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.seg row_out 0 k out_prefix )
  **  (CharArray.undef_seg row_out k (outlen + 1 ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
) \/
(
forall (lst_size_pre: Z) (rows: (@list (@list Z))) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (out_prefix_2: (@list Z)) (i: Z) (out: Z) (data: Z) (numbuf: Z) (row_out: Z) (n: Z) (sum: Z) (numlen: Z) (outlen: Z) (k: Z) (t: Z) (tpl: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH2 : (0 <= i)) (PreH3 : (i < lst_size_pre)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (numbuf <> 0)) (PreH7 : (row_out <> 0)) (PreH8 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH9 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH10 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH11 : (outlen = ((Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))) - 1 ))) (PreH12 : (k = 0)) (PreH13 : (t = 0)) (PreH14 : (tpl = (LitMap (template_literal_113)))) (PreH15 : ((StringLength (template_literal_113)) = 56)) (PreH16 : (rows_well_formed_113 rows lst_size_pre )) (PreH17 : forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p_3) (rows)))))))) + 1 ) < 32))) (PreH18 : forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_4) (rows)))))) < INT_MAX))) (PreH19 : (problem_113_pre_z rows )) (PreH20 : ((Zlength (output_rows_2)) = i)) (PreH21 : ((Zlength (output_ptrs_2)) = i)) (PreH22 : (odd_count_state_113 rows i output_rows_2 )) (PreH23 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH24 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) (PreH25 : (template_fill_state_113 t (decimal_digits_113 (sum)) k out_prefix_2 )) ,
  (GlobalStrings_missing LitMap (cons (template_literal_113) ((cons (template_literal_113) ((@nil string))))) )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.undef_seg row_out k (outlen + 1 ) )
  **  (store_stringLit tpl template_literal_113 )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= t) ” 
  &&  “ (t <= 56) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (numbuf <> 0) ” 
  &&  “ (row_out <> 0) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (numlen = (Zlength ((decimal_digits_113 (sum))))) ” 
  &&  “ (outlen = ((Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))) - 1 )) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ ((StringLength (template_literal_113)) = 56) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ ((Zlength (output_rows)) = i) ” 
  &&  “ ((Zlength (output_ptrs_2)) = i) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) ) ” 
  &&  “ ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX) ” 
  &&  “ (template_fill_state_113 t (decimal_digits_113 (sum)) k out_prefix_2 ) ”
  &&  (CharArray.undef_full row_out (outlen + 1 ) )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
).

Definition odd_count_entail_wit_8 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (k: Z) (out_prefix_2: (@list Z)) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (tpl: Z) (outlen: Z) (numlen: Z) (sum: Z) (n: Z) (row_ptr: Z) (row_out: Z) (numbuf: Z) (data: Z) (out: Z) (t: Z) (i: Z) (PreH1 : ((Znth t (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0) = 105)) (PreH2 : (t < 56)) (PreH3 : (0 <= i)) (PreH4 : (i < lst_size_pre)) (PreH5 : (0 <= t)) (PreH6 : (t <= 56)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (numbuf <> 0)) (PreH10 : (row_out <> 0)) (PreH11 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH12 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH13 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH14 : (outlen = ((Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))) - 1 ))) (PreH15 : (tpl = (LitMap (template_literal_113)))) (PreH16 : ((StringLength (template_literal_113)) = 56)) (PreH17 : (rows_well_formed_113 rows lst_size_pre )) (PreH18 : forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p_3) (rows)))))))) + 1 ) < 32))) (PreH19 : forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_4) (rows)))))) < INT_MAX))) (PreH20 : (problem_113_pre_z rows )) (PreH21 : ((Zlength (output_rows_2)) = i)) (PreH22 : ((Zlength (output_ptrs_2)) = i)) (PreH23 : (odd_count_state_113 rows i output_rows_2 )) (PreH24 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH25 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) (PreH26 : (template_fill_state_113 t (decimal_digits_113 (sum)) k out_prefix_2 )) ,
  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs_2 )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.seg row_out 0 k out_prefix_2 )
  **  (CharArray.undef_seg row_out k (outlen + 1 ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  EX (out_prefix: (@list Z))  (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= t) ” 
  &&  “ (t < 56) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (numbuf <> 0) ” 
  &&  “ (row_out <> 0) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (numlen = (Zlength ((decimal_digits_113 (sum))))) ” 
  &&  “ (0 <= numlen) ” 
  &&  “ (numlen < INT_MAX) ” 
  &&  “ (all_ascii (decimal_digits_113 (sum)) ) ” 
  &&  “ (outlen = ((Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))) - 1 )) ” 
  &&  “ ((Znth t (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0) = 105) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ ((StringLength (template_literal_113)) = 56) ” 
  &&  “ ((k + numlen ) <= (outlen + 1 )) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ ((Zlength (output_rows)) = i) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) ) ” 
  &&  “ ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX) ” 
  &&  “ (template_fill_state_113 t (decimal_digits_113 (sum)) k out_prefix ) ”
  &&  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.seg row_out 0 k out_prefix )
  **  (CharArray.undef_full (row_out + (k * sizeof(CHAR) ) ) numlen )
  **  (CharArray.undef_seg row_out (k + numlen ) (outlen + 1 ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
) \/
(
forall (lst_size_pre: Z) (rows: (@list (@list Z))) (k: Z) (out_prefix_2: (@list Z)) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (tpl: Z) (outlen: Z) (numlen: Z) (sum: Z) (n: Z) (row_out: Z) (numbuf: Z) (data: Z) (out: Z) (t: Z) (i: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH2 : ((Znth t (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0) = 105)) (PreH3 : (t < 56)) (PreH4 : (0 <= i)) (PreH5 : (i < lst_size_pre)) (PreH6 : (0 <= t)) (PreH7 : (t <= 56)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (numbuf <> 0)) (PreH11 : (row_out <> 0)) (PreH12 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH13 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH14 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH15 : (outlen = ((Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))) - 1 ))) (PreH16 : (tpl = (LitMap (template_literal_113)))) (PreH17 : ((StringLength (template_literal_113)) = 56)) (PreH18 : (rows_well_formed_113 rows lst_size_pre )) (PreH19 : forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p_3) (rows)))))))) + 1 ) < 32))) (PreH20 : forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_4) (rows)))))) < INT_MAX))) (PreH21 : (problem_113_pre_z rows )) (PreH22 : ((Zlength (output_rows_2)) = i)) (PreH23 : ((Zlength (output_ptrs_2)) = i)) (PreH24 : (odd_count_state_113 rows i output_rows_2 )) (PreH25 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH26 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) (PreH27 : (template_fill_state_113 t (decimal_digits_113 (sum)) k out_prefix_2 )) ,
  (GlobalStrings_missing LitMap (cons (template_literal_113) ((cons (template_literal_113) ((@nil string))))) )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.undef_seg row_out k (outlen + 1 ) )
  **  (store_stringLit tpl template_literal_113 )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= t) ” 
  &&  “ (t < 56) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (numbuf <> 0) ” 
  &&  “ (row_out <> 0) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (numlen = (Zlength ((decimal_digits_113 (sum))))) ” 
  &&  “ (0 <= numlen) ” 
  &&  “ (numlen < INT_MAX) ” 
  &&  “ (all_ascii (decimal_digits_113 (sum)) ) ” 
  &&  “ (outlen = ((Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))) - 1 )) ” 
  &&  “ ((Znth t (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0) = 105) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ ((StringLength (template_literal_113)) = 56) ” 
  &&  “ ((k + numlen ) <= (outlen + 1 )) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ ((Zlength (output_rows)) = i) ” 
  &&  “ ((Zlength (output_ptrs_2)) = i) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) ) ” 
  &&  “ ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX) ” 
  &&  “ (template_fill_state_113 t (decimal_digits_113 (sum)) k out_prefix_2 ) ”
  &&  (odd_count_rows_heap_113 output_ptrs_2 output_rows )
  **  (CharArray.undef_full (row_out + (k * sizeof(CHAR) ) ) numlen )
  **  (CharArray.undef_seg row_out (k + numlen ) (outlen + 1 ) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
).

Definition odd_count_entail_wit_9 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (k: Z) (out_prefix_2: (@list Z)) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (tpl: Z) (outlen: Z) (numlen: Z) (sum: Z) (n: Z) (row_ptr: Z) (row_out: Z) (numbuf: Z) (data: Z) (out: Z) (t: Z) (i: Z) (PreH1 : ((Znth t (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0) <> 105)) (PreH2 : (t < 56)) (PreH3 : (0 <= i)) (PreH4 : (i < lst_size_pre)) (PreH5 : (0 <= t)) (PreH6 : (t <= 56)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (numbuf <> 0)) (PreH10 : (row_out <> 0)) (PreH11 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH12 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH13 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH14 : (outlen = ((Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))) - 1 ))) (PreH15 : (tpl = (LitMap (template_literal_113)))) (PreH16 : ((StringLength (template_literal_113)) = 56)) (PreH17 : (rows_well_formed_113 rows lst_size_pre )) (PreH18 : forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p_3) (rows)))))))) + 1 ) < 32))) (PreH19 : forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_4) (rows)))))) < INT_MAX))) (PreH20 : (problem_113_pre_z rows )) (PreH21 : ((Zlength (output_rows_2)) = i)) (PreH22 : ((Zlength (output_ptrs_2)) = i)) (PreH23 : (odd_count_state_113 rows i output_rows_2 )) (PreH24 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH25 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) (PreH26 : (template_fill_state_113 t (decimal_digits_113 (sum)) k out_prefix_2 )) ,
  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs_2 )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.seg row_out 0 k out_prefix_2 )
  **  (CharArray.undef_seg row_out k (outlen + 1 ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  EX (out_prefix: (@list Z))  (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= t) ” 
  &&  “ (t < 56) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (numbuf <> 0) ” 
  &&  “ (row_out <> 0) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (numlen = (Zlength ((decimal_digits_113 (sum))))) ” 
  &&  “ (outlen = ((Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))) - 1 )) ” 
  &&  “ ((Znth t (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0) <> 105) ” 
  &&  “ (0 <= (Znth t (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0)) ” 
  &&  “ ((Znth t (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0) <= 127) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ ((StringLength (template_literal_113)) = 56) ” 
  &&  “ ((k + 1 ) <= (outlen + 1 )) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ ((Zlength (output_rows)) = i) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) ) ” 
  &&  “ ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX) ” 
  &&  “ (template_fill_state_113 t (decimal_digits_113 (sum)) k out_prefix ) ”
  &&  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.seg row_out 0 k out_prefix )
  **  (CharArray.undef_seg row_out k (k + 1 ) )
  **  (CharArray.undef_seg row_out (k + 1 ) (outlen + 1 ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
) \/
(
forall (lst_size_pre: Z) (rows: (@list (@list Z))) (k: Z) (out_prefix_2: (@list Z)) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (tpl: Z) (outlen: Z) (numlen: Z) (sum: Z) (n: Z) (row_out: Z) (numbuf: Z) (data: Z) (out: Z) (t: Z) (i: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH2 : ((Znth t (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0) <> 105)) (PreH3 : (t < 56)) (PreH4 : (0 <= i)) (PreH5 : (i < lst_size_pre)) (PreH6 : (0 <= t)) (PreH7 : (t <= 56)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (numbuf <> 0)) (PreH11 : (row_out <> 0)) (PreH12 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH13 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH14 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH15 : (outlen = ((Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))) - 1 ))) (PreH16 : (tpl = (LitMap (template_literal_113)))) (PreH17 : ((StringLength (template_literal_113)) = 56)) (PreH18 : (rows_well_formed_113 rows lst_size_pre )) (PreH19 : forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p_3) (rows)))))))) + 1 ) < 32))) (PreH20 : forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_4) (rows)))))) < INT_MAX))) (PreH21 : (problem_113_pre_z rows )) (PreH22 : ((Zlength (output_rows_2)) = i)) (PreH23 : ((Zlength (output_ptrs_2)) = i)) (PreH24 : (odd_count_state_113 rows i output_rows_2 )) (PreH25 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH26 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) (PreH27 : (template_fill_state_113 t (decimal_digits_113 (sum)) k out_prefix_2 )) ,
  (GlobalStrings_missing LitMap (cons (template_literal_113) ((cons (template_literal_113) ((@nil string))))) )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.undef_seg row_out k (outlen + 1 ) )
  **  (store_stringLit tpl template_literal_113 )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= t) ” 
  &&  “ (t < 56) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (numbuf <> 0) ” 
  &&  “ (row_out <> 0) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (numlen = (Zlength ((decimal_digits_113 (sum))))) ” 
  &&  “ (outlen = ((Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))) - 1 )) ” 
  &&  “ ((Znth t (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0) <> 105) ” 
  &&  “ (0 <= (Znth t (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0)) ” 
  &&  “ ((Znth t (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0) <= 127) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ ((StringLength (template_literal_113)) = 56) ” 
  &&  “ ((k + 1 ) <= (outlen + 1 )) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ ((Zlength (output_rows)) = i) ” 
  &&  “ ((Zlength (output_ptrs_2)) = i) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) ) ” 
  &&  “ ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX) ” 
  &&  “ (template_fill_state_113 t (decimal_digits_113 (sum)) k out_prefix_2 ) ”
  &&  (odd_count_rows_heap_113 output_ptrs_2 output_rows )
  **  (CharArray.undef_seg row_out k (k + 1 ) )
  **  (CharArray.undef_seg row_out (k + 1 ) (outlen + 1 ) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
).

Definition odd_count_entail_wit_10_1 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (row_ptr: Z) (out_prefix_2: (@list Z)) (ch_v: Z) (i: Z) (t: Z) (out: Z) (data: Z) (numbuf: Z) (row_out: Z) (n: Z) (sum: Z) (numlen: Z) (outlen: Z) (tpl: Z) (k: Z) (retval: Z) (PreH1 : (retval = (row_out + (k * sizeof(CHAR) ) ))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (0 <= 1)) (PreH4 : (0 <= i)) (PreH5 : (i < lst_size_pre)) (PreH6 : (0 <= t)) (PreH7 : (t < 56)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (numbuf <> 0)) (PreH11 : (row_out <> 0)) (PreH12 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH13 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH14 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH15 : (0 <= numlen)) (PreH16 : (numlen < INT_MAX)) (PreH17 : (all_ascii (decimal_digits_113 (sum)) )) (PreH18 : (outlen = ((Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))) - 1 ))) (PreH19 : (ch_v = 105)) (PreH20 : (tpl = (LitMap (template_literal_113)))) (PreH21 : ((StringLength (template_literal_113)) = 56)) (PreH22 : ((k + numlen ) <= (outlen + 1 ))) (PreH23 : (rows_well_formed_113 rows lst_size_pre )) (PreH24 : forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p_3) (rows)))))))) + 1 ) < 32))) (PreH25 : forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_4) (rows)))))) < INT_MAX))) (PreH26 : (problem_113_pre_z rows )) (PreH27 : ((Zlength (output_rows_2)) = i)) (PreH28 : ((Zlength (output_ptrs_2)) = i)) (PreH29 : (odd_count_state_113 rows i output_rows_2 )) (PreH30 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH31 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) (PreH32 : (template_fill_state_113 t (decimal_digits_113 (sum)) k out_prefix_2 )) ,
  (CharArray.full (row_out + (k * sizeof(CHAR) ) ) numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs_2 )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.seg row_out 0 k out_prefix_2 )
  **  (CharArray.undef_seg row_out (k + numlen ) (outlen + 1 ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  EX (out_prefix: (@list Z))  (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= (t + 1 )) ” 
  &&  “ ((t + 1 ) <= 56) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (numbuf <> 0) ” 
  &&  “ (row_out <> 0) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (numlen = (Zlength ((decimal_digits_113 (sum))))) ” 
  &&  “ (outlen = ((Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))) - 1 )) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ ((StringLength (template_literal_113)) = 56) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ ((Zlength (output_rows)) = i) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) ) ” 
  &&  “ ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX) ” 
  &&  “ (template_fill_state_113 (t + 1 ) (decimal_digits_113 (sum)) (k + numlen ) out_prefix ) ”
  &&  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.seg row_out 0 (k + numlen ) out_prefix )
  **  (CharArray.undef_seg row_out (k + numlen ) (outlen + 1 ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
) \/
(
forall (lst_size_pre: Z) (rows: (@list (@list Z))) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (out_prefix_2: (@list Z)) (ch_v: Z) (i: Z) (t: Z) (out: Z) (data: Z) (numbuf: Z) (row_out: Z) (n: Z) (sum: Z) (numlen: Z) (outlen: Z) (tpl: Z) (k: Z) (retval: Z) (PreH1 : (retval = (row_out + (k * sizeof(CHAR) ) ))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (0 <= 1)) (PreH4 : (0 <= i)) (PreH5 : (i < lst_size_pre)) (PreH6 : (0 <= t)) (PreH7 : (t < 56)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (numbuf <> 0)) (PreH11 : (row_out <> 0)) (PreH12 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH13 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH14 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH15 : (0 <= numlen)) (PreH16 : (numlen < INT_MAX)) (PreH17 : (all_ascii (decimal_digits_113 (sum)) )) (PreH18 : (outlen = ((Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))) - 1 ))) (PreH19 : (ch_v = 105)) (PreH20 : (tpl = (LitMap (template_literal_113)))) (PreH21 : ((StringLength (template_literal_113)) = 56)) (PreH22 : ((k + numlen ) <= (outlen + 1 ))) (PreH23 : (rows_well_formed_113 rows lst_size_pre )) (PreH24 : forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p_3) (rows)))))))) + 1 ) < 32))) (PreH25 : forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_4) (rows)))))) < INT_MAX))) (PreH26 : (problem_113_pre_z rows )) (PreH27 : ((Zlength (output_rows_2)) = i)) (PreH28 : ((Zlength (output_ptrs_2)) = i)) (PreH29 : (odd_count_state_113 rows i output_rows_2 )) (PreH30 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH31 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) (PreH32 : (template_fill_state_113 t (decimal_digits_113 (sum)) k out_prefix_2 )) ,
  (GlobalStrings_missing LitMap (cons (template_literal_113) ((cons (template_literal_113) ((@nil string))))) )
  **  (CharArray.full (row_out + (k * sizeof(CHAR) ) ) numlen (decimal_digits_113 (sum)) )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.seg row_out 0 k out_prefix_2 )
  **  (store_stringLit tpl template_literal_113 )
|--
  EX (out_prefix: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= (t + 1 )) ” 
  &&  “ ((t + 1 ) <= 56) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (numbuf <> 0) ” 
  &&  “ (row_out <> 0) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (numlen = (Zlength ((decimal_digits_113 (sum))))) ” 
  &&  “ (outlen = ((Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))) - 1 )) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ ((StringLength (template_literal_113)) = 56) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ ((Zlength (output_rows)) = i) ” 
  &&  “ ((Zlength (output_ptrs_2)) = i) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) ) ” 
  &&  “ ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX) ” 
  &&  “ (template_fill_state_113 (t + 1 ) (decimal_digits_113 (sum)) (k + numlen ) out_prefix ) ”
  &&  (odd_count_rows_heap_113 output_ptrs_2 output_rows )
  **  (CharArray.seg row_out 0 (k + numlen ) out_prefix )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
).

Definition odd_count_entail_wit_10_2 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (row_ptr: Z) (out_prefix_2: (@list Z)) (ch_v: Z) (i: Z) (t: Z) (out: Z) (data: Z) (numbuf: Z) (row_out: Z) (n: Z) (sum: Z) (numlen: Z) (outlen: Z) (tpl: Z) (k: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH2 : (0 <= 1)) (PreH3 : (0 <= numlen)) (PreH4 : (0 <= i)) (PreH5 : (i < lst_size_pre)) (PreH6 : (0 <= t)) (PreH7 : (t < 56)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (numbuf <> 0)) (PreH11 : (row_out <> 0)) (PreH12 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH13 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH14 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH15 : (outlen = ((Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))) - 1 ))) (PreH16 : (ch_v <> 105)) (PreH17 : (0 <= ch_v)) (PreH18 : (ch_v <= 127)) (PreH19 : (tpl = (LitMap (template_literal_113)))) (PreH20 : ((StringLength (template_literal_113)) = 56)) (PreH21 : ((k + 1 ) <= (outlen + 1 ))) (PreH22 : (rows_well_formed_113 rows lst_size_pre )) (PreH23 : forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p_3) (rows)))))))) + 1 ) < 32))) (PreH24 : forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_4) (rows)))))) < INT_MAX))) (PreH25 : (problem_113_pre_z rows )) (PreH26 : ((Zlength (output_rows_2)) = i)) (PreH27 : ((Zlength (output_ptrs_2)) = i)) (PreH28 : (odd_count_state_113 rows i output_rows_2 )) (PreH29 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH30 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) (PreH31 : (template_fill_state_113 t (decimal_digits_113 (sum)) k out_prefix_2 )) ,
  (CharArray.seg row_out 0 (k + 1 ) (app (out_prefix_2) ((cons (ch_v) ((@nil Z))))) )
  **  (CharArray.undef_seg row_out (k + 1 ) (k + 1 ) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs_2 )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.undef_seg row_out (k + 1 ) (outlen + 1 ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  EX (out_prefix: (@list Z))  (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= (t + 1 )) ” 
  &&  “ ((t + 1 ) <= 56) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (numbuf <> 0) ” 
  &&  “ (row_out <> 0) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (numlen = (Zlength ((decimal_digits_113 (sum))))) ” 
  &&  “ (outlen = ((Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))) - 1 )) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ ((StringLength (template_literal_113)) = 56) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ ((Zlength (output_rows)) = i) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) ) ” 
  &&  “ ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX) ” 
  &&  “ (template_fill_state_113 (t + 1 ) (decimal_digits_113 (sum)) (k + 1 ) out_prefix ) ”
  &&  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.seg row_out 0 (k + 1 ) out_prefix )
  **  (CharArray.undef_seg row_out (k + 1 ) (outlen + 1 ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
) \/
(
forall (lst_size_pre: Z) (rows: (@list (@list Z))) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (out_prefix_2: (@list Z)) (ch_v: Z) (i: Z) (t: Z) (out: Z) (data: Z) (numbuf: Z) (row_out: Z) (n: Z) (sum: Z) (numlen: Z) (outlen: Z) (tpl: Z) (k: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH2 : (0 <= 1)) (PreH3 : (0 <= numlen)) (PreH4 : (0 <= i)) (PreH5 : (i < lst_size_pre)) (PreH6 : (0 <= t)) (PreH7 : (t < 56)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (numbuf <> 0)) (PreH11 : (row_out <> 0)) (PreH12 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH13 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH14 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH15 : (outlen = ((Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))) - 1 ))) (PreH16 : (ch_v <> 105)) (PreH17 : (0 <= ch_v)) (PreH18 : (ch_v <= 127)) (PreH19 : (tpl = (LitMap (template_literal_113)))) (PreH20 : ((StringLength (template_literal_113)) = 56)) (PreH21 : ((k + 1 ) <= (outlen + 1 ))) (PreH22 : (rows_well_formed_113 rows lst_size_pre )) (PreH23 : forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p_3) (rows)))))))) + 1 ) < 32))) (PreH24 : forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_4) (rows)))))) < INT_MAX))) (PreH25 : (problem_113_pre_z rows )) (PreH26 : ((Zlength (output_rows_2)) = i)) (PreH27 : ((Zlength (output_ptrs_2)) = i)) (PreH28 : (odd_count_state_113 rows i output_rows_2 )) (PreH29 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH30 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) (PreH31 : (template_fill_state_113 t (decimal_digits_113 (sum)) k out_prefix_2 )) ,
  (GlobalStrings_missing LitMap (cons (template_literal_113) ((cons (template_literal_113) ((@nil string))))) )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (store_stringLit tpl template_literal_113 )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= (t + 1 )) ” 
  &&  “ ((t + 1 ) <= 56) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (numbuf <> 0) ” 
  &&  “ (row_out <> 0) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (numlen = (Zlength ((decimal_digits_113 (sum))))) ” 
  &&  “ (outlen = ((Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))) - 1 )) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ ((StringLength (template_literal_113)) = 56) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ ((Zlength (output_rows)) = i) ” 
  &&  “ ((Zlength (output_ptrs_2)) = i) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) ) ” 
  &&  “ ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX) ” 
  &&  “ (template_fill_state_113 (t + 1 ) (decimal_digits_113 (sum)) (k + 1 ) (app (out_prefix_2) ((cons (ch_v) ((@nil Z))))) ) ”
  &&  (odd_count_rows_heap_113 output_ptrs_2 output_rows )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
).

Definition odd_count_entail_wit_11 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (k: Z) (out_prefix_2: (@list Z)) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (ch_v: Z) (tpl: Z) (outlen: Z) (numlen: Z) (sum: Z) (n: Z) (row_ptr: Z) (row_out: Z) (numbuf: Z) (data: Z) (out: Z) (t: Z) (i: Z) (PreH1 : (t >= 56)) (PreH2 : (0 <= i)) (PreH3 : (i < lst_size_pre)) (PreH4 : (0 <= t)) (PreH5 : (t <= 56)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (numbuf <> 0)) (PreH9 : (row_out <> 0)) (PreH10 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH11 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH12 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH13 : (outlen = ((Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))) - 1 ))) (PreH14 : (tpl = (LitMap (template_literal_113)))) (PreH15 : ((StringLength (template_literal_113)) = 56)) (PreH16 : (rows_well_formed_113 rows lst_size_pre )) (PreH17 : forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p_3) (rows)))))))) + 1 ) < 32))) (PreH18 : forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_4) (rows)))))) < INT_MAX))) (PreH19 : (problem_113_pre_z rows )) (PreH20 : ((Zlength (output_rows_2)) = i)) (PreH21 : ((Zlength (output_ptrs_2)) = i)) (PreH22 : (odd_count_state_113 rows i output_rows_2 )) (PreH23 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH24 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) (PreH25 : (template_fill_state_113 t (decimal_digits_113 (sum)) k out_prefix_2 )) ,
  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs_2 )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.seg row_out 0 k out_prefix_2 )
  **  (CharArray.undef_seg row_out k (outlen + 1 ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  EX (out_prefix: (@list Z))  (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (numbuf <> 0) ” 
  &&  “ (row_out <> 0) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (numlen = (Zlength ((decimal_digits_113 (sum))))) ” 
  &&  “ (outlen = ((Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))) - 1 )) ” 
  &&  “ (k = outlen) ” 
  &&  “ (t = 56) ” 
  &&  “ (0 <= ch_v) ” 
  &&  “ (ch_v <= 127) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ ((StringLength (template_literal_113)) = 56) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ ((Zlength (output_rows)) = i) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) ) ” 
  &&  “ ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX) ”
  &&  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.seg row_out 0 k out_prefix )
  **  (CharArray.undef_seg row_out k (k + 1 ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
) \/
(
forall (lst_size_pre: Z) (rows: (@list (@list Z))) (k: Z) (out_prefix_2: (@list Z)) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (ch_v: Z) (tpl: Z) (outlen: Z) (numlen: Z) (sum: Z) (n: Z) (row_out: Z) (numbuf: Z) (data: Z) (out: Z) (t: Z) (i: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH2 : (t >= 56)) (PreH3 : (0 <= i)) (PreH4 : (i < lst_size_pre)) (PreH5 : (0 <= t)) (PreH6 : (t <= 56)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (numbuf <> 0)) (PreH10 : (row_out <> 0)) (PreH11 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH12 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH13 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH14 : (outlen = ((Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))) - 1 ))) (PreH15 : (tpl = (LitMap (template_literal_113)))) (PreH16 : ((StringLength (template_literal_113)) = 56)) (PreH17 : (rows_well_formed_113 rows lst_size_pre )) (PreH18 : forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p_3) (rows)))))))) + 1 ) < 32))) (PreH19 : forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_4) (rows)))))) < INT_MAX))) (PreH20 : (problem_113_pre_z rows )) (PreH21 : ((Zlength (output_rows_2)) = i)) (PreH22 : ((Zlength (output_ptrs_2)) = i)) (PreH23 : (odd_count_state_113 rows i output_rows_2 )) (PreH24 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH25 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) (PreH26 : (template_fill_state_113 t (decimal_digits_113 (sum)) k out_prefix_2 )) ,
  (GlobalStrings_missing LitMap (cons (template_literal_113) ((cons (template_literal_113) ((@nil string))))) )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.undef_seg row_out k (outlen + 1 ) )
  **  (store_stringLit tpl template_literal_113 )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (numbuf <> 0) ” 
  &&  “ (row_out <> 0) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (numlen = (Zlength ((decimal_digits_113 (sum))))) ” 
  &&  “ (outlen = ((Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))) - 1 )) ” 
  &&  “ (k = outlen) ” 
  &&  “ (t = 56) ” 
  &&  “ (0 <= ch_v) ” 
  &&  “ (ch_v <= 127) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ ((StringLength (template_literal_113)) = 56) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ ((Zlength (output_rows)) = i) ” 
  &&  “ ((Zlength (output_ptrs_2)) = i) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) ) ” 
  &&  “ ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX) ”
  &&  (odd_count_rows_heap_113 output_ptrs_2 output_rows )
  **  (CharArray.undef_seg row_out k (k + 1 ) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
).

Definition odd_count_entail_wit_12 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (row_ptr: Z) (out_prefix: (@list Z)) (ch_v: Z) (i: Z) (out: Z) (data: Z) (numbuf: Z) (row_out: Z) (n: Z) (sum: Z) (numlen: Z) (outlen: Z) (k: Z) (t: Z) (tpl: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH2 : (0 <= 1)) (PreH3 : (0 <= numlen)) (PreH4 : (0 <= i)) (PreH5 : (i < lst_size_pre)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (numbuf <> 0)) (PreH9 : (row_out <> 0)) (PreH10 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH11 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH12 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH13 : (outlen = ((Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))) - 1 ))) (PreH14 : (k = outlen)) (PreH15 : (t = 56)) (PreH16 : (0 <= ch_v)) (PreH17 : (ch_v <= 127)) (PreH18 : (tpl = (LitMap (template_literal_113)))) (PreH19 : ((StringLength (template_literal_113)) = 56)) (PreH20 : (rows_well_formed_113 rows lst_size_pre )) (PreH21 : forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p_3) (rows)))))))) + 1 ) < 32))) (PreH22 : forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_4) (rows)))))) < INT_MAX))) (PreH23 : (problem_113_pre_z rows )) (PreH24 : ((Zlength (output_rows_2)) = i)) (PreH25 : ((Zlength (output_ptrs_2)) = i)) (PreH26 : (odd_count_state_113 rows i output_rows_2 )) (PreH27 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH28 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  (PtrArray.seg data 0 (i + 1 ) (app (output_ptrs_2) ((cons (row_out) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (i + 1 ) lst_size_pre )
  **  (CharArray.seg row_out 0 (k + 1 ) (app (out_prefix) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= lst_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (numbuf <> 0) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ ((Zlength (output_rows)) = (i + 1 )) ” 
  &&  “ ((Zlength (output_ptrs)) = (i + 1 )) ” 
  &&  “ (odd_count_state_113 rows (i + 1 ) output_rows ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.full lst_pre lst_size_pre rows )
  **  (PtrArray.seg data 0 (i + 1 ) output_ptrs )
  **  (PtrArray.undef_seg data (i + 1 ) lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
) \/
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (row_ptr: Z) (out_prefix: (@list Z)) (ch_v: Z) (i: Z) (out: Z) (data: Z) (numbuf: Z) (row_out: Z) (n: Z) (sum: Z) (numlen: Z) (outlen: Z) (k: Z) (t: Z) (tpl: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH2 : (0 <= 1)) (PreH3 : (0 <= numlen)) (PreH4 : (0 <= i)) (PreH5 : (i < lst_size_pre)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (numbuf <> 0)) (PreH9 : (row_out <> 0)) (PreH10 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH11 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH12 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH13 : (outlen = ((Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))) - 1 ))) (PreH14 : (k = outlen)) (PreH15 : (t = 56)) (PreH16 : (0 <= ch_v)) (PreH17 : (ch_v <= 127)) (PreH18 : (tpl = (LitMap (template_literal_113)))) (PreH19 : ((StringLength (template_literal_113)) = 56)) (PreH20 : (rows_well_formed_113 rows lst_size_pre )) (PreH21 : forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p_3) (rows)))))))) + 1 ) < 32))) (PreH22 : forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_4) (rows)))))) < INT_MAX))) (PreH23 : (problem_113_pre_z rows )) (PreH24 : ((Zlength (output_rows_2)) = i)) (PreH25 : ((Zlength (output_ptrs_2)) = i)) (PreH26 : (odd_count_state_113 rows i output_rows_2 )) (PreH27 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH28 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  (CharArray.seg row_out 0 (k + 1 ) (app (out_prefix) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= lst_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (numbuf <> 0) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ ((Zlength (output_rows)) = (i + 1 )) ” 
  &&  “ ((Zlength ((app (output_ptrs_2) ((cons (row_out) ((@nil Z))))))) = (i + 1 )) ” 
  &&  “ (odd_count_state_113 rows (i + 1 ) output_rows ) ”
  &&  (CharPtrArray2.full lst_pre lst_size_pre rows )
  **  (odd_count_rows_heap_113 (app (output_ptrs_2) ((cons (row_out) ((@nil Z))))) output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
).

Definition odd_count_return_wit_1 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (tpl: Z) (numbuf: Z) (data_2: Z) (out: Z) (i: Z) (PreH1 : (i >= lst_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= lst_size_pre)) (PreH4 : (out <> 0)) (PreH5 : (data_2 <> 0)) (PreH6 : (numbuf <> 0)) (PreH7 : (tpl = (LitMap (template_literal_113)))) (PreH8 : (rows_well_formed_113 rows lst_size_pre )) (PreH9 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH10 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH11 : (problem_113_pre_z rows )) (PreH12 : ((Zlength (output_rows_2)) = i)) (PreH13 : ((Zlength (output_ptrs_2)) = i)) (PreH14 : (odd_count_state_113 rows i output_rows_2 )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.full lst_pre lst_size_pre rows )
  **  (PtrArray.seg data_2 0 i output_ptrs_2 )
  **  (PtrArray.undef_seg data_2 i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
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
forall (lst_size_pre: Z) (rows: (@list (@list Z))) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (tpl: Z) (numbuf: Z) (data_2: Z) (out: Z) (i: Z) (PreH1 : (i >= lst_size_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= lst_size_pre)) (PreH4 : (out <> 0)) (PreH5 : (data_2 <> 0)) (PreH6 : (numbuf <> 0)) (PreH7 : (tpl = (LitMap (template_literal_113)))) (PreH8 : (rows_well_formed_113 rows lst_size_pre )) (PreH9 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH10 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH11 : (problem_113_pre_z rows )) (PreH12 : ((Zlength (output_rows_2)) = i)) (PreH13 : ((Zlength (output_ptrs_2)) = i)) (PreH14 : (odd_count_state_113 rows i output_rows_2 )) ,
  (PtrArray.seg data_2 0 i output_ptrs_2 )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
|--
  EX (scratch: Z)  (output_ptrs: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data_2 <> 0) ” 
  &&  “ ((Zlength ((odd_count_rows_113 (rows)))) = lst_size_pre) ” 
  &&  “ ((Zlength (output_ptrs)) = lst_size_pre) ” 
  &&  “ (problem_113_spec_z rows (odd_count_rows_113 (rows)) ) ”
  &&  (PtrArray.seg data_2 0 lst_size_pre output_ptrs )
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

Definition odd_count_partial_solve_wit_4_pure := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (row_ptr: Z) (n_v: Z) (sum_v: Z) (ch_v: Z) (numlen_v: Z) (outlen_v: Z) (k_v: Z) (t_v: Z) (i: Z) (out: Z) (data: Z) (numbuf: Z) (tpl: Z) (PreH1 : (0 <= i)) (PreH2 : (i < lst_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (numbuf <> 0)) (PreH6 : (tpl = (LitMap (template_literal_113)))) (PreH7 : (rows_well_formed_113 rows lst_size_pre )) (PreH8 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH9 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH10 : (problem_113_pre_z rows )) (PreH11 : ((Zlength (output_rows)) = i)) (PreH12 : ((Zlength (output_ptrs)) = i)) (PreH13 : (odd_count_state_113 rows i output_rows )) (PreH14 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH15 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "sum" ) )) # Int  |-> sum_v)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> numlen_v)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
|--
  “ (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) ) ” 
  &&  “ ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX) ”
.

Definition odd_count_partial_solve_wit_4_aux := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (row_ptr: Z) (i: Z) (out: Z) (data: Z) (numbuf: Z) (tpl: Z) (PreH1 : (0 <= i)) (PreH2 : (i < lst_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (numbuf <> 0)) (PreH6 : (tpl = (LitMap (template_literal_113)))) (PreH7 : (rows_well_formed_113 rows lst_size_pre )) (PreH8 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH9 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH10 : (problem_113_pre_z rows )) (PreH11 : ((Zlength (output_rows)) = i)) (PreH12 : ((Zlength (output_ptrs)) = i)) (PreH13 : (odd_count_state_113 rows i output_rows )) (PreH14 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH15 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
|--
  “ (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) ) ” 
  &&  “ ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (numbuf <> 0) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ ((Zlength (output_rows)) = i) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) ) ” 
  &&  “ ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX) ”
  &&  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
.

Definition odd_count_partial_solve_wit_4 := odd_count_partial_solve_wit_4_pure -> odd_count_partial_solve_wit_4_aux.

Definition odd_count_partial_solve_wit_5_pure := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (tpl: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (numlen_v: Z) (ch_v: Z) (sum: Z) (row_ptr: Z) (numbuf: Z) (data: Z) (out: Z) (n: Z) (j: Z) (i: Z) (PreH1 : (j >= n)) (PreH2 : (0 <= i)) (PreH3 : (i < lst_size_pre)) (PreH4 : (0 <= j)) (PreH5 : (j <= n)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (numbuf <> 0)) (PreH9 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH10 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH11 : (tpl = (LitMap (template_literal_113)))) (PreH12 : (rows_well_formed_113 rows lst_size_pre )) (PreH13 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH14 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH15 : (problem_113_pre_z rows )) (PreH16 : ((Zlength (output_rows)) = i)) (PreH17 : ((Zlength (output_ptrs)) = i)) (PreH18 : (odd_count_state_113 rows i output_rows )) (PreH19 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH20 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> numlen_v)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
|--
  “ (0 <= sum) ” 
  &&  “ (sum < INT_MAX) ” 
  &&  “ (((Zlength ((decimal_digits_113 (sum)))) + 1 ) < 32) ” 
  &&  “ (((Zlength ((decimal_digits_113 ((odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 ((Zlength (output_rows))) (rows))))) (j)))))) + 1 ) < 32) ” 
  &&  “ ((odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 ((Zlength (output_rows))) (rows))))) (j)) < INT_MAX) ” 
  &&  “ (0 <= (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 ((Zlength (output_rows))) (rows))))) (j))) ”
) \/
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (tpl: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (numlen_v: Z) (ch_v: Z) (sum: Z) (row_ptr: Z) (numbuf: Z) (data: Z) (out: Z) (n: Z) (j: Z) (i: Z) (PreH1 : (t_v <= INT_MAX)) (PreH2 : (k_v <= INT_MAX)) (PreH3 : (outlen_v <= INT_MAX)) (PreH4 : (numlen_v <= INT_MAX)) (PreH5 : (ch_v <= INT_MAX)) (PreH6 : (sum <= INT_MAX)) (PreH7 : (lst_size_pre <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (t_v >= INT_MIN)) (PreH11 : (k_v >= INT_MIN)) (PreH12 : (outlen_v >= INT_MIN)) (PreH13 : (numlen_v >= INT_MIN)) (PreH14 : (ch_v >= INT_MIN)) (PreH15 : (sum >= INT_MIN)) (PreH16 : (lst_size_pre >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : (i >= INT_MIN)) (PreH19 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH20 : (j >= n)) (PreH21 : (0 <= i)) (PreH22 : (i < lst_size_pre)) (PreH23 : (0 <= j)) (PreH24 : (j <= n)) (PreH25 : (out <> 0)) (PreH26 : (data <> 0)) (PreH27 : (numbuf <> 0)) (PreH28 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH29 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH30 : (tpl = (LitMap (template_literal_113)))) (PreH31 : (rows_well_formed_113 rows lst_size_pre )) (PreH32 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH33 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH34 : (problem_113_pre_z rows )) (PreH35 : ((Zlength (output_rows)) = i)) (PreH36 : ((Zlength (output_ptrs)) = i)) (PreH37 : (odd_count_state_113 rows i output_rows )) (PreH38 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH39 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> numlen_v)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
|--
  “ (0 <= (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 ((Zlength (output_rows))) (rows))))) (j))) ” 
  &&  “ ((odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 ((Zlength (output_rows))) (rows))))) (j)) < INT_MAX) ” 
  &&  “ (((Zlength ((decimal_digits_113 ((odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 ((Zlength (output_rows))) (rows))))) (j)))))) + 1 ) < 32) ” 
  &&  “ (((Zlength ((decimal_digits_113 (sum)))) + 1 ) < 32) ” 
  &&  “ (sum < INT_MAX) ” 
  &&  “ (0 <= sum) ”
).

Definition odd_count_partial_solve_wit_5_pure_split_goal_1 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (tpl: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (numlen_v: Z) (ch_v: Z) (sum: Z) (row_ptr: Z) (numbuf: Z) (data: Z) (out: Z) (n: Z) (j: Z) (i: Z) (PreH1 : (t_v <= INT_MAX)) (PreH2 : (k_v <= INT_MAX)) (PreH3 : (outlen_v <= INT_MAX)) (PreH4 : (numlen_v <= INT_MAX)) (PreH5 : (ch_v <= INT_MAX)) (PreH6 : (sum <= INT_MAX)) (PreH7 : (lst_size_pre <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (t_v >= INT_MIN)) (PreH11 : (k_v >= INT_MIN)) (PreH12 : (outlen_v >= INT_MIN)) (PreH13 : (numlen_v >= INT_MIN)) (PreH14 : (ch_v >= INT_MIN)) (PreH15 : (sum >= INT_MIN)) (PreH16 : (lst_size_pre >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : (i >= INT_MIN)) (PreH19 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH20 : (j >= n)) (PreH21 : (0 <= i)) (PreH22 : (i < lst_size_pre)) (PreH23 : (0 <= j)) (PreH24 : (j <= n)) (PreH25 : (out <> 0)) (PreH26 : (data <> 0)) (PreH27 : (numbuf <> 0)) (PreH28 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH29 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH30 : (tpl = (LitMap (template_literal_113)))) (PreH31 : (rows_well_formed_113 rows lst_size_pre )) (PreH32 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH33 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH34 : (problem_113_pre_z rows )) (PreH35 : ((Zlength (output_rows)) = i)) (PreH36 : ((Zlength (output_ptrs)) = i)) (PreH37 : (odd_count_state_113 rows i output_rows )) (PreH38 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH39 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> numlen_v)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
|--
  “ (0 <= (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 ((Zlength (output_rows))) (rows))))) (j))) ”
.

Definition odd_count_partial_solve_wit_5_pure_split_goal_2 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (tpl: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (numlen_v: Z) (ch_v: Z) (sum: Z) (row_ptr: Z) (numbuf: Z) (data: Z) (out: Z) (n: Z) (j: Z) (i: Z) (PreH1 : (t_v <= INT_MAX)) (PreH2 : (k_v <= INT_MAX)) (PreH3 : (outlen_v <= INT_MAX)) (PreH4 : (numlen_v <= INT_MAX)) (PreH5 : (ch_v <= INT_MAX)) (PreH6 : (sum <= INT_MAX)) (PreH7 : (lst_size_pre <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (t_v >= INT_MIN)) (PreH11 : (k_v >= INT_MIN)) (PreH12 : (outlen_v >= INT_MIN)) (PreH13 : (numlen_v >= INT_MIN)) (PreH14 : (ch_v >= INT_MIN)) (PreH15 : (sum >= INT_MIN)) (PreH16 : (lst_size_pre >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : (i >= INT_MIN)) (PreH19 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH20 : (j >= n)) (PreH21 : (0 <= i)) (PreH22 : (i < lst_size_pre)) (PreH23 : (0 <= j)) (PreH24 : (j <= n)) (PreH25 : (out <> 0)) (PreH26 : (data <> 0)) (PreH27 : (numbuf <> 0)) (PreH28 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH29 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH30 : (tpl = (LitMap (template_literal_113)))) (PreH31 : (rows_well_formed_113 rows lst_size_pre )) (PreH32 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH33 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH34 : (problem_113_pre_z rows )) (PreH35 : ((Zlength (output_rows)) = i)) (PreH36 : ((Zlength (output_ptrs)) = i)) (PreH37 : (odd_count_state_113 rows i output_rows )) (PreH38 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH39 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> numlen_v)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
|--
  “ ((odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 ((Zlength (output_rows))) (rows))))) (j)) < INT_MAX) ”
.

Definition odd_count_partial_solve_wit_5_pure_split_goal_3 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (tpl: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (numlen_v: Z) (ch_v: Z) (sum: Z) (row_ptr: Z) (numbuf: Z) (data: Z) (out: Z) (n: Z) (j: Z) (i: Z) (PreH1 : (t_v <= INT_MAX)) (PreH2 : (k_v <= INT_MAX)) (PreH3 : (outlen_v <= INT_MAX)) (PreH4 : (numlen_v <= INT_MAX)) (PreH5 : (ch_v <= INT_MAX)) (PreH6 : (sum <= INT_MAX)) (PreH7 : (lst_size_pre <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (t_v >= INT_MIN)) (PreH11 : (k_v >= INT_MIN)) (PreH12 : (outlen_v >= INT_MIN)) (PreH13 : (numlen_v >= INT_MIN)) (PreH14 : (ch_v >= INT_MIN)) (PreH15 : (sum >= INT_MIN)) (PreH16 : (lst_size_pre >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : (i >= INT_MIN)) (PreH19 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH20 : (j >= n)) (PreH21 : (0 <= i)) (PreH22 : (i < lst_size_pre)) (PreH23 : (0 <= j)) (PreH24 : (j <= n)) (PreH25 : (out <> 0)) (PreH26 : (data <> 0)) (PreH27 : (numbuf <> 0)) (PreH28 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH29 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH30 : (tpl = (LitMap (template_literal_113)))) (PreH31 : (rows_well_formed_113 rows lst_size_pre )) (PreH32 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH33 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH34 : (problem_113_pre_z rows )) (PreH35 : ((Zlength (output_rows)) = i)) (PreH36 : ((Zlength (output_ptrs)) = i)) (PreH37 : (odd_count_state_113 rows i output_rows )) (PreH38 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH39 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> numlen_v)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
|--
  “ (((Zlength ((decimal_digits_113 ((odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 ((Zlength (output_rows))) (rows))))) (j)))))) + 1 ) < 32) ”
.

Definition odd_count_partial_solve_wit_5_pure_split_goal_4 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (tpl: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (numlen_v: Z) (ch_v: Z) (sum: Z) (row_ptr: Z) (numbuf: Z) (data: Z) (out: Z) (n: Z) (j: Z) (i: Z) (PreH1 : (t_v <= INT_MAX)) (PreH2 : (k_v <= INT_MAX)) (PreH3 : (outlen_v <= INT_MAX)) (PreH4 : (numlen_v <= INT_MAX)) (PreH5 : (ch_v <= INT_MAX)) (PreH6 : (sum <= INT_MAX)) (PreH7 : (lst_size_pre <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (t_v >= INT_MIN)) (PreH11 : (k_v >= INT_MIN)) (PreH12 : (outlen_v >= INT_MIN)) (PreH13 : (numlen_v >= INT_MIN)) (PreH14 : (ch_v >= INT_MIN)) (PreH15 : (sum >= INT_MIN)) (PreH16 : (lst_size_pre >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : (i >= INT_MIN)) (PreH19 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH20 : (j >= n)) (PreH21 : (0 <= i)) (PreH22 : (i < lst_size_pre)) (PreH23 : (0 <= j)) (PreH24 : (j <= n)) (PreH25 : (out <> 0)) (PreH26 : (data <> 0)) (PreH27 : (numbuf <> 0)) (PreH28 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH29 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH30 : (tpl = (LitMap (template_literal_113)))) (PreH31 : (rows_well_formed_113 rows lst_size_pre )) (PreH32 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH33 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH34 : (problem_113_pre_z rows )) (PreH35 : ((Zlength (output_rows)) = i)) (PreH36 : ((Zlength (output_ptrs)) = i)) (PreH37 : (odd_count_state_113 rows i output_rows )) (PreH38 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH39 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> numlen_v)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
|--
  “ (((Zlength ((decimal_digits_113 (sum)))) + 1 ) < 32) ”
.

Definition odd_count_partial_solve_wit_5_pure_split_goal_5 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (tpl: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (numlen_v: Z) (ch_v: Z) (sum: Z) (row_ptr: Z) (numbuf: Z) (data: Z) (out: Z) (n: Z) (j: Z) (i: Z) (PreH1 : (t_v <= INT_MAX)) (PreH2 : (k_v <= INT_MAX)) (PreH3 : (outlen_v <= INT_MAX)) (PreH4 : (numlen_v <= INT_MAX)) (PreH5 : (ch_v <= INT_MAX)) (PreH6 : (sum <= INT_MAX)) (PreH7 : (lst_size_pre <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (t_v >= INT_MIN)) (PreH11 : (k_v >= INT_MIN)) (PreH12 : (outlen_v >= INT_MIN)) (PreH13 : (numlen_v >= INT_MIN)) (PreH14 : (ch_v >= INT_MIN)) (PreH15 : (sum >= INT_MIN)) (PreH16 : (lst_size_pre >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : (i >= INT_MIN)) (PreH19 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH20 : (j >= n)) (PreH21 : (0 <= i)) (PreH22 : (i < lst_size_pre)) (PreH23 : (0 <= j)) (PreH24 : (j <= n)) (PreH25 : (out <> 0)) (PreH26 : (data <> 0)) (PreH27 : (numbuf <> 0)) (PreH28 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH29 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH30 : (tpl = (LitMap (template_literal_113)))) (PreH31 : (rows_well_formed_113 rows lst_size_pre )) (PreH32 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH33 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH34 : (problem_113_pre_z rows )) (PreH35 : ((Zlength (output_rows)) = i)) (PreH36 : ((Zlength (output_ptrs)) = i)) (PreH37 : (odd_count_state_113 rows i output_rows )) (PreH38 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH39 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> numlen_v)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
|--
  “ (sum < INT_MAX) ”
.

Definition odd_count_partial_solve_wit_5_pure_split_goal_6 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (tpl: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (numlen_v: Z) (ch_v: Z) (sum: Z) (row_ptr: Z) (numbuf: Z) (data: Z) (out: Z) (n: Z) (j: Z) (i: Z) (PreH1 : (t_v <= INT_MAX)) (PreH2 : (k_v <= INT_MAX)) (PreH3 : (outlen_v <= INT_MAX)) (PreH4 : (numlen_v <= INT_MAX)) (PreH5 : (ch_v <= INT_MAX)) (PreH6 : (sum <= INT_MAX)) (PreH7 : (lst_size_pre <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (t_v >= INT_MIN)) (PreH11 : (k_v >= INT_MIN)) (PreH12 : (outlen_v >= INT_MIN)) (PreH13 : (numlen_v >= INT_MIN)) (PreH14 : (ch_v >= INT_MIN)) (PreH15 : (sum >= INT_MIN)) (PreH16 : (lst_size_pre >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : (i >= INT_MIN)) (PreH19 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH20 : (j >= n)) (PreH21 : (0 <= i)) (PreH22 : (i < lst_size_pre)) (PreH23 : (0 <= j)) (PreH24 : (j <= n)) (PreH25 : (out <> 0)) (PreH26 : (data <> 0)) (PreH27 : (numbuf <> 0)) (PreH28 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH29 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH30 : (tpl = (LitMap (template_literal_113)))) (PreH31 : (rows_well_formed_113 rows lst_size_pre )) (PreH32 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH33 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH34 : (problem_113_pre_z rows )) (PreH35 : ((Zlength (output_rows)) = i)) (PreH36 : ((Zlength (output_ptrs)) = i)) (PreH37 : (odd_count_state_113 rows i output_rows )) (PreH38 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH39 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> numlen_v)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
|--
  “ (0 <= sum) ”
.

Definition odd_count_partial_solve_wit_5_aux := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (tpl: Z) (sum: Z) (row_ptr: Z) (numbuf: Z) (data: Z) (out: Z) (n: Z) (j: Z) (i: Z) (PreH1 : (j >= n)) (PreH2 : (0 <= i)) (PreH3 : (i < lst_size_pre)) (PreH4 : (0 <= j)) (PreH5 : (j <= n)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (numbuf <> 0)) (PreH9 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH10 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH11 : (tpl = (LitMap (template_literal_113)))) (PreH12 : (rows_well_formed_113 rows lst_size_pre )) (PreH13 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH14 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH15 : (problem_113_pre_z rows )) (PreH16 : ((Zlength (output_rows)) = i)) (PreH17 : ((Zlength (output_ptrs)) = i)) (PreH18 : (odd_count_state_113 rows i output_rows )) (PreH19 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH20 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
|--
  “ (0 <= sum) ” 
  &&  “ (sum < INT_MAX) ” 
  &&  “ (((Zlength ((decimal_digits_113 (sum)))) + 1 ) < 32) ” 
  &&  “ (((Zlength ((decimal_digits_113 ((odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 ((Zlength (output_rows))) (rows))))) (j)))))) + 1 ) < 32) ” 
  &&  “ ((odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 ((Zlength (output_rows))) (rows))))) (j)) < INT_MAX) ” 
  &&  “ (0 <= (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 ((Zlength (output_rows))) (rows))))) (j))) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 )) ” 
  &&  “ (j >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= n) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (numbuf <> 0) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j))) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ ((Zlength (output_rows)) = i) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) ) ” 
  &&  “ ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX) ”
  &&  (CharArray.undef_full numbuf 32 )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (GlobalStrings LitMap )
.

Definition odd_count_partial_solve_wit_5 := odd_count_partial_solve_wit_5_pure -> odd_count_partial_solve_wit_5_aux.

Definition odd_count_partial_solve_wit_6_pure := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (tpl: Z) (t_v: Z) (k_v: Z) (ch_v: Z) (sum: Z) (row_ptr: Z) (numbuf: Z) (data: Z) (out: Z) (n: Z) (j: Z) (i: Z) (retval: Z) (PreH1 : (retval = (Zlength ((decimal_digits_113 (sum)))))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (j >= n)) (PreH4 : (0 <= i)) (PreH5 : (i < lst_size_pre)) (PreH6 : (0 <= j)) (PreH7 : (j <= n)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (numbuf <> 0)) (PreH11 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH12 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH13 : (tpl = (LitMap (template_literal_113)))) (PreH14 : (rows_well_formed_113 rows lst_size_pre )) (PreH15 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH16 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH17 : (problem_113_pre_z rows )) (PreH18 : ((Zlength (output_rows)) = i)) (PreH19 : ((Zlength (output_ptrs)) = i)) (PreH20 : (odd_count_state_113 rows i output_rows )) (PreH21 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH22 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  ((( &( "row_out" ) )) # Ptr  |->_)
  **  (CharArray.full numbuf retval (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> retval)
  **  ((( &( "outlen" ) )) # Int  |-> (56 + (4 * (retval - 1 ) ) ))
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (GlobalStrings LitMap )
|--
  “ (((56 + (4 * (retval - 1 ) ) ) + 1 ) > 0) ” 
  &&  “ (((56 + (4 * (retval - 1 ) ) ) + 1 ) < INT_MAX) ”
) \/
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (tpl: Z) (t_v: Z) (k_v: Z) (ch_v: Z) (sum: Z) (row_ptr: Z) (numbuf: Z) (data: Z) (out: Z) (n: Z) (j: Z) (i: Z) (retval: Z) (PreH1 : (t_v <= INT_MAX)) (PreH2 : (k_v <= INT_MAX)) (PreH3 : ((56 + (4 * (retval - 1 ) ) ) <= INT_MAX)) (PreH4 : (retval <= INT_MAX)) (PreH5 : (ch_v <= INT_MAX)) (PreH6 : (sum <= INT_MAX)) (PreH7 : (lst_size_pre <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (t_v >= INT_MIN)) (PreH11 : (k_v >= INT_MIN)) (PreH12 : ((56 + (4 * (retval - 1 ) ) ) >= INT_MIN)) (PreH13 : (retval >= INT_MIN)) (PreH14 : (ch_v >= INT_MIN)) (PreH15 : (sum >= INT_MIN)) (PreH16 : (lst_size_pre >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : (i >= INT_MIN)) (PreH19 : (0 <= 1)) (PreH20 : (0 <= retval)) (PreH21 : (retval = (Zlength ((decimal_digits_113 (sum)))))) (PreH22 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH23 : (j >= n)) (PreH24 : (0 <= i)) (PreH25 : (i < lst_size_pre)) (PreH26 : (0 <= j)) (PreH27 : (j <= n)) (PreH28 : (out <> 0)) (PreH29 : (data <> 0)) (PreH30 : (numbuf <> 0)) (PreH31 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH32 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH33 : (tpl = (LitMap (template_literal_113)))) (PreH34 : (rows_well_formed_113 rows lst_size_pre )) (PreH35 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH36 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH37 : (problem_113_pre_z rows )) (PreH38 : ((Zlength (output_rows)) = i)) (PreH39 : ((Zlength (output_ptrs)) = i)) (PreH40 : (odd_count_state_113 rows i output_rows )) (PreH41 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH42 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  ((( &( "row_out" ) )) # Ptr  |->_)
  **  (CharArray.full numbuf retval (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> retval)
  **  ((( &( "outlen" ) )) # Int  |-> (56 + (4 * (retval - 1 ) ) ))
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (GlobalStrings LitMap )
|--
  “ (((56 + (4 * (retval - 1 ) ) ) + 1 ) < INT_MAX) ”
).

Definition odd_count_partial_solve_wit_6_pure_split_goal_1 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (tpl: Z) (t_v: Z) (k_v: Z) (ch_v: Z) (sum: Z) (row_ptr: Z) (numbuf: Z) (data: Z) (out: Z) (n: Z) (j: Z) (i: Z) (retval: Z) (PreH1 : (t_v <= INT_MAX)) (PreH2 : (k_v <= INT_MAX)) (PreH3 : ((56 + (4 * (retval - 1 ) ) ) <= INT_MAX)) (PreH4 : (retval <= INT_MAX)) (PreH5 : (ch_v <= INT_MAX)) (PreH6 : (sum <= INT_MAX)) (PreH7 : (lst_size_pre <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (t_v >= INT_MIN)) (PreH11 : (k_v >= INT_MIN)) (PreH12 : ((56 + (4 * (retval - 1 ) ) ) >= INT_MIN)) (PreH13 : (retval >= INT_MIN)) (PreH14 : (ch_v >= INT_MIN)) (PreH15 : (sum >= INT_MIN)) (PreH16 : (lst_size_pre >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : (i >= INT_MIN)) (PreH19 : (0 <= 1)) (PreH20 : (0 <= retval)) (PreH21 : (retval = (Zlength ((decimal_digits_113 (sum)))))) (PreH22 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH23 : (j >= n)) (PreH24 : (0 <= i)) (PreH25 : (i < lst_size_pre)) (PreH26 : (0 <= j)) (PreH27 : (j <= n)) (PreH28 : (out <> 0)) (PreH29 : (data <> 0)) (PreH30 : (numbuf <> 0)) (PreH31 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH32 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH33 : (tpl = (LitMap (template_literal_113)))) (PreH34 : (rows_well_formed_113 rows lst_size_pre )) (PreH35 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH36 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH37 : (problem_113_pre_z rows )) (PreH38 : ((Zlength (output_rows)) = i)) (PreH39 : ((Zlength (output_ptrs)) = i)) (PreH40 : (odd_count_state_113 rows i output_rows )) (PreH41 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH42 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  ((( &( "row_out" ) )) # Ptr  |->_)
  **  (CharArray.full numbuf retval (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> retval)
  **  ((( &( "outlen" ) )) # Int  |-> (56 + (4 * (retval - 1 ) ) ))
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (GlobalStrings LitMap )
|--
  “ (((56 + (4 * (retval - 1 ) ) ) + 1 ) < INT_MAX) ”
.

Definition odd_count_partial_solve_wit_6_aux := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (tpl: Z) (sum: Z) (row_ptr: Z) (numbuf: Z) (data: Z) (out: Z) (n: Z) (j: Z) (i: Z) (retval: Z) (PreH1 : (retval = (Zlength ((decimal_digits_113 (sum)))))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (j >= n)) (PreH4 : (0 <= i)) (PreH5 : (i < lst_size_pre)) (PreH6 : (0 <= j)) (PreH7 : (j <= n)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (numbuf <> 0)) (PreH11 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH12 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH13 : (tpl = (LitMap (template_literal_113)))) (PreH14 : (rows_well_formed_113 rows lst_size_pre )) (PreH15 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH16 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH17 : (problem_113_pre_z rows )) (PreH18 : ((Zlength (output_rows)) = i)) (PreH19 : ((Zlength (output_ptrs)) = i)) (PreH20 : (odd_count_state_113 rows i output_rows )) (PreH21 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH22 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  (CharArray.full numbuf retval (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (GlobalStrings LitMap )
|--
  “ (((56 + (4 * (retval - 1 ) ) ) + 1 ) > 0) ” 
  &&  “ (((56 + (4 * (retval - 1 ) ) ) + 1 ) < INT_MAX) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval = (Zlength ((decimal_digits_113 (sum))))) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 )) ” 
  &&  “ (j >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= n) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (numbuf <> 0) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j))) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ ((Zlength (output_rows)) = i) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) ) ” 
  &&  “ ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX) ”
  &&  (CharArray.full numbuf retval (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (GlobalStrings LitMap )
.

Definition odd_count_partial_solve_wit_6 := odd_count_partial_solve_wit_6_pure -> odd_count_partial_solve_wit_6_aux.

Definition odd_count_partial_solve_wit_7_pure := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (row_ptr: Z) (out_prefix: (@list Z)) (ch_v: Z) (i: Z) (t: Z) (out: Z) (data: Z) (numbuf: Z) (row_out: Z) (n: Z) (sum: Z) (numlen: Z) (outlen: Z) (tpl: Z) (k: Z) (PreH1 : (0 <= i)) (PreH2 : (i < lst_size_pre)) (PreH3 : (0 <= t)) (PreH4 : (t < 56)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (numbuf <> 0)) (PreH8 : (row_out <> 0)) (PreH9 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH10 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH11 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH12 : (0 <= numlen)) (PreH13 : (numlen < INT_MAX)) (PreH14 : (all_ascii (decimal_digits_113 (sum)) )) (PreH15 : (outlen = ((Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))) - 1 ))) (PreH16 : (ch_v = 105)) (PreH17 : (tpl = (LitMap (template_literal_113)))) (PreH18 : ((StringLength (template_literal_113)) = 56)) (PreH19 : ((k + numlen ) <= (outlen + 1 ))) (PreH20 : (rows_well_formed_113 rows lst_size_pre )) (PreH21 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH22 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH23 : (problem_113_pre_z rows )) (PreH24 : ((Zlength (output_rows)) = i)) (PreH25 : ((Zlength (output_ptrs)) = i)) (PreH26 : (odd_count_state_113 rows i output_rows )) (PreH27 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH28 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) (PreH29 : (template_fill_state_113 t (decimal_digits_113 (sum)) k out_prefix )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.seg row_out 0 k out_prefix )
  **  (CharArray.undef_full (row_out + (k * sizeof(CHAR) ) ) numlen )
  **  (CharArray.undef_seg row_out (k + numlen ) (outlen + 1 ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (all_ascii (decimal_digits_113 (sum)) ) ” 
  &&  “ ((Zlength ((decimal_digits_113 (sum)))) = numlen) ” 
  &&  “ (0 <= numlen) ” 
  &&  “ (numlen < INT_MAX) ”
.

Definition odd_count_partial_solve_wit_7_aux := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (row_ptr: Z) (out_prefix: (@list Z)) (ch_v: Z) (i: Z) (t: Z) (out: Z) (data: Z) (numbuf: Z) (row_out: Z) (n: Z) (sum: Z) (numlen: Z) (outlen: Z) (tpl: Z) (k: Z) (PreH1 : (0 <= i)) (PreH2 : (i < lst_size_pre)) (PreH3 : (0 <= t)) (PreH4 : (t < 56)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (numbuf <> 0)) (PreH8 : (row_out <> 0)) (PreH9 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH10 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH11 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH12 : (0 <= numlen)) (PreH13 : (numlen < INT_MAX)) (PreH14 : (all_ascii (decimal_digits_113 (sum)) )) (PreH15 : (outlen = ((Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))) - 1 ))) (PreH16 : (ch_v = 105)) (PreH17 : (tpl = (LitMap (template_literal_113)))) (PreH18 : ((StringLength (template_literal_113)) = 56)) (PreH19 : ((k + numlen ) <= (outlen + 1 ))) (PreH20 : (rows_well_formed_113 rows lst_size_pre )) (PreH21 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH22 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH23 : (problem_113_pre_z rows )) (PreH24 : ((Zlength (output_rows)) = i)) (PreH25 : ((Zlength (output_ptrs)) = i)) (PreH26 : (odd_count_state_113 rows i output_rows )) (PreH27 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH28 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) (PreH29 : (template_fill_state_113 t (decimal_digits_113 (sum)) k out_prefix )) ,
  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.seg row_out 0 k out_prefix )
  **  (CharArray.undef_full (row_out + (k * sizeof(CHAR) ) ) numlen )
  **  (CharArray.undef_seg row_out (k + numlen ) (outlen + 1 ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (all_ascii (decimal_digits_113 (sum)) ) ” 
  &&  “ ((Zlength ((decimal_digits_113 (sum)))) = numlen) ” 
  &&  “ (0 <= numlen) ” 
  &&  “ (numlen < INT_MAX) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 )) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= t) ” 
  &&  “ (t < 56) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (numbuf <> 0) ” 
  &&  “ (row_out <> 0) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (numlen = (Zlength ((decimal_digits_113 (sum))))) ” 
  &&  “ (0 <= numlen) ” 
  &&  “ (numlen < INT_MAX) ” 
  &&  “ (all_ascii (decimal_digits_113 (sum)) ) ” 
  &&  “ (outlen = ((Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))) - 1 )) ” 
  &&  “ (ch_v = 105) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ ((StringLength (template_literal_113)) = 56) ” 
  &&  “ ((k + numlen ) <= (outlen + 1 )) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ ((Zlength (output_rows)) = i) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) ) ” 
  &&  “ ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX) ” 
  &&  “ (template_fill_state_113 t (decimal_digits_113 (sum)) k out_prefix ) ”
  &&  (CharArray.undef_full (row_out + (k * sizeof(CHAR) ) ) numlen )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.seg row_out 0 k out_prefix )
  **  (CharArray.undef_seg row_out (k + numlen ) (outlen + 1 ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
.

Definition odd_count_partial_solve_wit_7 := odd_count_partial_solve_wit_7_pure -> odd_count_partial_solve_wit_7_aux.

Definition odd_count_partial_solve_wit_8 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (row_ptr: Z) (out_prefix: (@list Z)) (ch_v: Z) (i: Z) (t: Z) (out: Z) (data: Z) (numbuf: Z) (row_out: Z) (n: Z) (sum: Z) (numlen: Z) (outlen: Z) (tpl: Z) (k: Z) (PreH1 : (0 <= i)) (PreH2 : (i < lst_size_pre)) (PreH3 : (0 <= t)) (PreH4 : (t < 56)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (numbuf <> 0)) (PreH8 : (row_out <> 0)) (PreH9 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH10 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH11 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH12 : (outlen = ((Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))) - 1 ))) (PreH13 : (ch_v <> 105)) (PreH14 : (0 <= ch_v)) (PreH15 : (ch_v <= 127)) (PreH16 : (tpl = (LitMap (template_literal_113)))) (PreH17 : ((StringLength (template_literal_113)) = 56)) (PreH18 : ((k + 1 ) <= (outlen + 1 ))) (PreH19 : (rows_well_formed_113 rows lst_size_pre )) (PreH20 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH21 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH22 : (problem_113_pre_z rows )) (PreH23 : ((Zlength (output_rows)) = i)) (PreH24 : ((Zlength (output_ptrs)) = i)) (PreH25 : (odd_count_state_113 rows i output_rows )) (PreH26 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH27 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) (PreH28 : (template_fill_state_113 t (decimal_digits_113 (sum)) k out_prefix )) ,
  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.seg row_out 0 k out_prefix )
  **  (CharArray.undef_seg row_out k (k + 1 ) )
  **  (CharArray.undef_seg row_out (k + 1 ) (outlen + 1 ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 )) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (0 <= numlen) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= t) ” 
  &&  “ (t < 56) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (numbuf <> 0) ” 
  &&  “ (row_out <> 0) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (numlen = (Zlength ((decimal_digits_113 (sum))))) ” 
  &&  “ (outlen = ((Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))) - 1 )) ” 
  &&  “ (ch_v <> 105) ” 
  &&  “ (0 <= ch_v) ” 
  &&  “ (ch_v <= 127) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ ((StringLength (template_literal_113)) = 56) ” 
  &&  “ ((k + 1 ) <= (outlen + 1 )) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ ((Zlength (output_rows)) = i) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) ) ” 
  &&  “ ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX) ” 
  &&  “ (template_fill_state_113 t (decimal_digits_113 (sum)) k out_prefix ) ”
  &&  (((row_out + (k * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  (CharArray.undef_missing_i row_out k k (k + 1 ) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.seg row_out 0 k out_prefix )
  **  (CharArray.undef_seg row_out (k + 1 ) (outlen + 1 ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
.

Definition odd_count_partial_solve_wit_9 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (row_ptr: Z) (out_prefix: (@list Z)) (ch_v: Z) (i: Z) (out: Z) (data: Z) (numbuf: Z) (row_out: Z) (n: Z) (sum: Z) (numlen: Z) (outlen: Z) (k: Z) (t: Z) (tpl: Z) (PreH1 : (0 <= i)) (PreH2 : (i < lst_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (numbuf <> 0)) (PreH6 : (row_out <> 0)) (PreH7 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH8 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH9 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH10 : (outlen = ((Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))) - 1 ))) (PreH11 : (k = outlen)) (PreH12 : (t = 56)) (PreH13 : (0 <= ch_v)) (PreH14 : (ch_v <= 127)) (PreH15 : (tpl = (LitMap (template_literal_113)))) (PreH16 : ((StringLength (template_literal_113)) = 56)) (PreH17 : (rows_well_formed_113 rows lst_size_pre )) (PreH18 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH19 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH20 : (problem_113_pre_z rows )) (PreH21 : ((Zlength (output_rows)) = i)) (PreH22 : ((Zlength (output_ptrs)) = i)) (PreH23 : (odd_count_state_113 rows i output_rows )) (PreH24 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH25 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.seg row_out 0 k out_prefix )
  **  (CharArray.undef_seg row_out k (k + 1 ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 )) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (0 <= numlen) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (numbuf <> 0) ” 
  &&  “ (row_out <> 0) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (numlen = (Zlength ((decimal_digits_113 (sum))))) ” 
  &&  “ (outlen = ((Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))) - 1 )) ” 
  &&  “ (k = outlen) ” 
  &&  “ (t = 56) ” 
  &&  “ (0 <= ch_v) ” 
  &&  “ (ch_v <= 127) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ ((StringLength (template_literal_113)) = 56) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ ((Zlength (output_rows)) = i) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) ) ” 
  &&  “ ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX) ”
  &&  (((row_out + (k * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  (CharArray.undef_missing_i row_out k k (k + 1 ) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.seg row_out 0 k out_prefix )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
.

Definition odd_count_partial_solve_wit_10 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (row_ptr: Z) (out_prefix: (@list Z)) (ch_v: Z) (i: Z) (out: Z) (data: Z) (numbuf: Z) (row_out: Z) (n: Z) (sum: Z) (numlen: Z) (outlen: Z) (k: Z) (t: Z) (tpl: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH2 : (0 <= 1)) (PreH3 : (0 <= numlen)) (PreH4 : (0 <= i)) (PreH5 : (i < lst_size_pre)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (numbuf <> 0)) (PreH9 : (row_out <> 0)) (PreH10 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH11 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH12 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH13 : (outlen = ((Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))) - 1 ))) (PreH14 : (k = outlen)) (PreH15 : (t = 56)) (PreH16 : (0 <= ch_v)) (PreH17 : (ch_v <= 127)) (PreH18 : (tpl = (LitMap (template_literal_113)))) (PreH19 : ((StringLength (template_literal_113)) = 56)) (PreH20 : (rows_well_formed_113 rows lst_size_pre )) (PreH21 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH22 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH23 : (problem_113_pre_z rows )) (PreH24 : ((Zlength (output_rows)) = i)) (PreH25 : ((Zlength (output_ptrs)) = i)) (PreH26 : (odd_count_state_113 rows i output_rows )) (PreH27 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH28 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  (CharArray.seg row_out 0 (k + 1 ) (app (out_prefix) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg row_out (k + 1 ) (k + 1 ) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 )) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (0 <= numlen) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (numbuf <> 0) ” 
  &&  “ (row_out <> 0) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (numlen = (Zlength ((decimal_digits_113 (sum))))) ” 
  &&  “ (outlen = ((Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))) - 1 )) ” 
  &&  “ (k = outlen) ” 
  &&  “ (t = 56) ” 
  &&  “ (0 <= ch_v) ” 
  &&  “ (ch_v <= 127) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ ((StringLength (template_literal_113)) = 56) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ ((Zlength (output_rows)) = i) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) ) ” 
  &&  “ ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX) ”
  &&  (((data + (i * sizeof(PTR) ) )) # Ptr  |->_)
  **  (PtrArray.undef_seg data (i + 1 ) lst_size_pre )
  **  (CharArray.seg row_out 0 (k + 1 ) (app (out_prefix) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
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
Axiom proof_of_odd_count_entail_wit_4 : odd_count_entail_wit_4.
Axiom proof_of_odd_count_entail_wit_5_1 : odd_count_entail_wit_5_1.
Axiom proof_of_odd_count_entail_wit_5_2 : odd_count_entail_wit_5_2.
Axiom proof_of_odd_count_entail_wit_5_3 : odd_count_entail_wit_5_3.
Axiom proof_of_odd_count_entail_wit_5_4 : odd_count_entail_wit_5_4.
Axiom proof_of_odd_count_entail_wit_6 : odd_count_entail_wit_6.
Axiom proof_of_odd_count_entail_wit_7 : odd_count_entail_wit_7.
Axiom proof_of_odd_count_entail_wit_8 : odd_count_entail_wit_8.
Axiom proof_of_odd_count_entail_wit_9 : odd_count_entail_wit_9.
Axiom proof_of_odd_count_entail_wit_10_1 : odd_count_entail_wit_10_1.
Axiom proof_of_odd_count_entail_wit_10_2 : odd_count_entail_wit_10_2.
Axiom proof_of_odd_count_entail_wit_11 : odd_count_entail_wit_11.
Axiom proof_of_odd_count_entail_wit_12 : odd_count_entail_wit_12.
Axiom proof_of_odd_count_return_wit_1 : odd_count_return_wit_1.
Axiom proof_of_odd_count_partial_solve_wit_1 : odd_count_partial_solve_wit_1.
Axiom proof_of_odd_count_partial_solve_wit_2_pure : odd_count_partial_solve_wit_2_pure.
Axiom proof_of_odd_count_partial_solve_wit_2 : odd_count_partial_solve_wit_2.
Axiom proof_of_odd_count_partial_solve_wit_3_pure : odd_count_partial_solve_wit_3_pure.
Axiom proof_of_odd_count_partial_solve_wit_3 : odd_count_partial_solve_wit_3.
Axiom proof_of_odd_count_partial_solve_wit_4_pure : odd_count_partial_solve_wit_4_pure.
Axiom proof_of_odd_count_partial_solve_wit_4 : odd_count_partial_solve_wit_4.
Axiom proof_of_odd_count_partial_solve_wit_5_pure : odd_count_partial_solve_wit_5_pure.
Axiom proof_of_odd_count_partial_solve_wit_5 : odd_count_partial_solve_wit_5.
Axiom proof_of_odd_count_partial_solve_wit_6_pure : odd_count_partial_solve_wit_6_pure.
Axiom proof_of_odd_count_partial_solve_wit_6 : odd_count_partial_solve_wit_6.
Axiom proof_of_odd_count_partial_solve_wit_7_pure : odd_count_partial_solve_wit_7_pure.
Axiom proof_of_odd_count_partial_solve_wit_7 : odd_count_partial_solve_wit_7.
Axiom proof_of_odd_count_partial_solve_wit_8 : odd_count_partial_solve_wit_8.
Axiom proof_of_odd_count_partial_solve_wit_9 : odd_count_partial_solve_wit_9.
Axiom proof_of_odd_count_partial_solve_wit_10 : odd_count_partial_solve_wit_10.

End VC_Correct.
