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
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (out: Z) (data: Z) (i: Z) (n: Z) (sum: Z) (ch: Z) (numlen: Z) (outlen: Z) (k: Z) (t: Z) (tpl: Z) (cur: Z) (numbuf: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (0 <= i)) (PreH6 : (i < lst_size_pre)) (PreH7 : (rows_well_formed_113 rows lst_size_pre )) (PreH8 : (problem_113_pre_z rows )) (PreH9 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH10 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH11 : (0 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : (0 <= sum)) (PreH14 : (sum < INT_MAX)) (PreH15 : (0 <= ch)) (PreH16 : (ch < INT_MAX)) (PreH17 : (0 <= numlen)) (PreH18 : (numlen < INT_MAX)) (PreH19 : (0 <= outlen)) (PreH20 : (outlen < INT_MAX)) (PreH21 : (0 <= k)) (PreH22 : (k < INT_MAX)) (PreH23 : (0 <= t)) (PreH24 : (t < INT_MAX)) (PreH25 : (tpl = (LitMap (template_literal_113)))) (PreH26 : (odd_count_state_113 rows i output_rows )) (PreH27 : ((Zlength (output_ptrs)) = i)) (PreH28 : ((row_at_113 (i) (rows)) = (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH29 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH30 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  (store_string cur (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur rows )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.undef_full numbuf 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition odd_count_safety_wit_13 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (out: Z) (data: Z) (i: Z) (n: Z) (sum: Z) (ch: Z) (numlen: Z) (outlen: Z) (k: Z) (t: Z) (tpl: Z) (cur: Z) (numbuf: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (0 <= i)) (PreH6 : (i < lst_size_pre)) (PreH7 : (rows_well_formed_113 rows lst_size_pre )) (PreH8 : (problem_113_pre_z rows )) (PreH9 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH10 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH11 : (0 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : (0 <= sum)) (PreH14 : (sum < INT_MAX)) (PreH15 : (0 <= ch)) (PreH16 : (ch < INT_MAX)) (PreH17 : (0 <= numlen)) (PreH18 : (numlen < INT_MAX)) (PreH19 : (0 <= outlen)) (PreH20 : (outlen < INT_MAX)) (PreH21 : (0 <= k)) (PreH22 : (k < INT_MAX)) (PreH23 : (0 <= t)) (PreH24 : (t < INT_MAX)) (PreH25 : (tpl = (LitMap (template_literal_113)))) (PreH26 : (odd_count_state_113 rows i output_rows )) (PreH27 : ((Zlength (output_ptrs)) = i)) (PreH28 : ((row_at_113 (i) (rows)) = (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH29 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH30 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  ((( &( "j" ) )) # Int  |->_)
  **  (store_string cur (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "sum" ) )) # Int  |-> 0)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur rows )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.undef_full numbuf 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition odd_count_safety_wit_14 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (cur: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (tpl: Z) (t: Z) (k: Z) (outlen: Z) (numlen: Z) (ch: Z) (sum: Z) (j: Z) (n: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (j < n)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (0 <= i)) (PreH5 : (i < lst_size_pre)) (PreH6 : (rows_well_formed_113 rows lst_size_pre )) (PreH7 : (problem_113_pre_z rows )) (PreH8 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH9 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH10 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH11 : (0 <= j)) (PreH12 : (j <= n)) (PreH13 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH14 : (0 <= sum)) (PreH15 : (sum < INT_MAX)) (PreH16 : (0 <= ch)) (PreH17 : (ch < INT_MAX)) (PreH18 : (0 <= numlen)) (PreH19 : (numlen < INT_MAX)) (PreH20 : (0 <= outlen)) (PreH21 : (outlen < INT_MAX)) (PreH22 : (0 <= k)) (PreH23 : (k < INT_MAX)) (PreH24 : (0 <= t)) (PreH25 : (t < INT_MAX)) (PreH26 : (tpl = (LitMap (template_literal_113)))) (PreH27 : (odd_count_state_113 rows i output_rows )) (PreH28 : ((Zlength (output_ptrs)) = i)) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> (Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0))
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur rows )
  **  (store_string cur (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.undef_full numbuf 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (48 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 48) ”
.

Definition odd_count_safety_wit_15 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (cur: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (tpl: Z) (t: Z) (k: Z) (outlen: Z) (numlen: Z) (ch: Z) (sum: Z) (j: Z) (n: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) >= 48)) (PreH2 : (j < n)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (0 <= i)) (PreH6 : (i < lst_size_pre)) (PreH7 : (rows_well_formed_113 rows lst_size_pre )) (PreH8 : (problem_113_pre_z rows )) (PreH9 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH10 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH11 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH12 : (0 <= j)) (PreH13 : (j <= n)) (PreH14 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH15 : (0 <= sum)) (PreH16 : (sum < INT_MAX)) (PreH17 : (0 <= ch)) (PreH18 : (ch < INT_MAX)) (PreH19 : (0 <= numlen)) (PreH20 : (numlen < INT_MAX)) (PreH21 : (0 <= outlen)) (PreH22 : (outlen < INT_MAX)) (PreH23 : (0 <= k)) (PreH24 : (k < INT_MAX)) (PreH25 : (0 <= t)) (PreH26 : (t < INT_MAX)) (PreH27 : (tpl = (LitMap (template_literal_113)))) (PreH28 : (odd_count_state_113 rows i output_rows )) (PreH29 : ((Zlength (output_ptrs)) = i)) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> (Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0))
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur rows )
  **  (store_string cur (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.undef_full numbuf 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (57 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 57) ”
.

Definition odd_count_safety_wit_16 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (cur: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (tpl: Z) (t: Z) (k: Z) (outlen: Z) (numlen: Z) (ch: Z) (sum: Z) (j: Z) (n: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) <= 57)) (PreH2 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) >= 48)) (PreH3 : (j < n)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (0 <= i)) (PreH7 : (i < lst_size_pre)) (PreH8 : (rows_well_formed_113 rows lst_size_pre )) (PreH9 : (problem_113_pre_z rows )) (PreH10 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH11 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH12 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH13 : (0 <= j)) (PreH14 : (j <= n)) (PreH15 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH16 : (0 <= sum)) (PreH17 : (sum < INT_MAX)) (PreH18 : (0 <= ch)) (PreH19 : (ch < INT_MAX)) (PreH20 : (0 <= numlen)) (PreH21 : (numlen < INT_MAX)) (PreH22 : (0 <= outlen)) (PreH23 : (outlen < INT_MAX)) (PreH24 : (0 <= k)) (PreH25 : (k < INT_MAX)) (PreH26 : (0 <= t)) (PreH27 : (t < INT_MAX)) (PreH28 : (tpl = (LitMap (template_literal_113)))) (PreH29 : (odd_count_state_113 rows i output_rows )) (PreH30 : ((Zlength (output_ptrs)) = i)) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> (Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0))
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur rows )
  **  (store_string cur (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.undef_full numbuf 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) <> (INT_MIN)) \/ (2 <> (-1))) ” 
  &&  “ (2 <> 0) ”
.

Definition odd_count_safety_wit_17 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (cur: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (tpl: Z) (t: Z) (k: Z) (outlen: Z) (numlen: Z) (ch: Z) (sum: Z) (j: Z) (n: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) <= 57)) (PreH2 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) >= 48)) (PreH3 : (j < n)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (0 <= i)) (PreH7 : (i < lst_size_pre)) (PreH8 : (rows_well_formed_113 rows lst_size_pre )) (PreH9 : (problem_113_pre_z rows )) (PreH10 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH11 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH12 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH13 : (0 <= j)) (PreH14 : (j <= n)) (PreH15 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH16 : (0 <= sum)) (PreH17 : (sum < INT_MAX)) (PreH18 : (0 <= ch)) (PreH19 : (ch < INT_MAX)) (PreH20 : (0 <= numlen)) (PreH21 : (numlen < INT_MAX)) (PreH22 : (0 <= outlen)) (PreH23 : (outlen < INT_MAX)) (PreH24 : (0 <= k)) (PreH25 : (k < INT_MAX)) (PreH26 : (0 <= t)) (PreH27 : (t < INT_MAX)) (PreH28 : (tpl = (LitMap (template_literal_113)))) (PreH29 : (odd_count_state_113 rows i output_rows )) (PreH30 : ((Zlength (output_ptrs)) = i)) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> (Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0))
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur rows )
  **  (store_string cur (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.undef_full numbuf 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition odd_count_safety_wit_18 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (cur: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (tpl: Z) (t: Z) (k: Z) (outlen: Z) (numlen: Z) (ch: Z) (sum: Z) (j: Z) (n: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) <= 57)) (PreH2 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) >= 48)) (PreH3 : (j < n)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (0 <= i)) (PreH7 : (i < lst_size_pre)) (PreH8 : (rows_well_formed_113 rows lst_size_pre )) (PreH9 : (problem_113_pre_z rows )) (PreH10 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH11 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH12 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH13 : (0 <= j)) (PreH14 : (j <= n)) (PreH15 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH16 : (0 <= sum)) (PreH17 : (sum < INT_MAX)) (PreH18 : (0 <= ch)) (PreH19 : (ch < INT_MAX)) (PreH20 : (0 <= numlen)) (PreH21 : (numlen < INT_MAX)) (PreH22 : (0 <= outlen)) (PreH23 : (outlen < INT_MAX)) (PreH24 : (0 <= k)) (PreH25 : (k < INT_MAX)) (PreH26 : (0 <= t)) (PreH27 : (t < INT_MAX)) (PreH28 : (tpl = (LitMap (template_literal_113)))) (PreH29 : (odd_count_state_113 rows i output_rows )) (PreH30 : ((Zlength (output_ptrs)) = i)) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> (Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0))
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur rows )
  **  (store_string cur (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.undef_full numbuf 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition odd_count_safety_wit_19 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (cur: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (tpl: Z) (t: Z) (k: Z) (outlen: Z) (numlen: Z) (ch: Z) (sum: Z) (j: Z) (n: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) % ( 2 ) ) = 1)) (PreH2 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) <= 57)) (PreH3 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) >= 48)) (PreH4 : (j < n)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= i)) (PreH8 : (i < lst_size_pre)) (PreH9 : (rows_well_formed_113 rows lst_size_pre )) (PreH10 : (problem_113_pre_z rows )) (PreH11 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH12 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH13 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH14 : (0 <= j)) (PreH15 : (j <= n)) (PreH16 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH17 : (0 <= sum)) (PreH18 : (sum < INT_MAX)) (PreH19 : (0 <= ch)) (PreH20 : (ch < INT_MAX)) (PreH21 : (0 <= numlen)) (PreH22 : (numlen < INT_MAX)) (PreH23 : (0 <= outlen)) (PreH24 : (outlen < INT_MAX)) (PreH25 : (0 <= k)) (PreH26 : (k < INT_MAX)) (PreH27 : (0 <= t)) (PreH28 : (t < INT_MAX)) (PreH29 : (tpl = (LitMap (template_literal_113)))) (PreH30 : (odd_count_state_113 rows i output_rows )) (PreH31 : ((Zlength (output_ptrs)) = i)) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> (Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0))
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur rows )
  **  (store_string cur (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.undef_full numbuf 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((sum + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (sum + 1 )) ”
.

Definition odd_count_safety_wit_20 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (cur: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (tpl: Z) (t: Z) (k: Z) (outlen: Z) (numlen: Z) (ch: Z) (sum: Z) (j: Z) (n: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) % ( 2 ) ) = 1)) (PreH2 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) <= 57)) (PreH3 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) >= 48)) (PreH4 : (j < n)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= i)) (PreH8 : (i < lst_size_pre)) (PreH9 : (rows_well_formed_113 rows lst_size_pre )) (PreH10 : (problem_113_pre_z rows )) (PreH11 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH12 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH13 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH14 : (0 <= j)) (PreH15 : (j <= n)) (PreH16 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH17 : (0 <= sum)) (PreH18 : (sum < INT_MAX)) (PreH19 : (0 <= ch)) (PreH20 : (ch < INT_MAX)) (PreH21 : (0 <= numlen)) (PreH22 : (numlen < INT_MAX)) (PreH23 : (0 <= outlen)) (PreH24 : (outlen < INT_MAX)) (PreH25 : (0 <= k)) (PreH26 : (k < INT_MAX)) (PreH27 : (0 <= t)) (PreH28 : (t < INT_MAX)) (PreH29 : (tpl = (LitMap (template_literal_113)))) (PreH30 : (odd_count_state_113 rows i output_rows )) (PreH31 : ((Zlength (output_ptrs)) = i)) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> (Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0))
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur rows )
  **  (store_string cur (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.undef_full numbuf 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition odd_count_safety_wit_21 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (cur: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (tpl: Z) (t: Z) (k: Z) (outlen: Z) (numlen: Z) (ch: Z) (sum: Z) (j: Z) (n: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) % ( 2 ) ) = 1)) (PreH2 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) <= 57)) (PreH3 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) >= 48)) (PreH4 : (j < n)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= i)) (PreH8 : (i < lst_size_pre)) (PreH9 : (rows_well_formed_113 rows lst_size_pre )) (PreH10 : (problem_113_pre_z rows )) (PreH11 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH12 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH13 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH14 : (0 <= j)) (PreH15 : (j <= n)) (PreH16 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH17 : (0 <= sum)) (PreH18 : (sum < INT_MAX)) (PreH19 : (0 <= ch)) (PreH20 : (ch < INT_MAX)) (PreH21 : (0 <= numlen)) (PreH22 : (numlen < INT_MAX)) (PreH23 : (0 <= outlen)) (PreH24 : (outlen < INT_MAX)) (PreH25 : (0 <= k)) (PreH26 : (k < INT_MAX)) (PreH27 : (0 <= t)) (PreH28 : (t < INT_MAX)) (PreH29 : (tpl = (LitMap (template_literal_113)))) (PreH30 : (odd_count_state_113 rows i output_rows )) (PreH31 : ((Zlength (output_ptrs)) = i)) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "sum" ) )) # Int  |-> (sum + 1 ))
  **  ((( &( "ch" ) )) # Int  |-> (Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0))
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur rows )
  **  (store_string cur (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.undef_full numbuf 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition odd_count_safety_wit_22 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (cur: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (tpl: Z) (t: Z) (k: Z) (outlen: Z) (numlen: Z) (ch: Z) (sum: Z) (j: Z) (n: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) > 57)) (PreH2 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) >= 48)) (PreH3 : (j < n)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (0 <= i)) (PreH7 : (i < lst_size_pre)) (PreH8 : (rows_well_formed_113 rows lst_size_pre )) (PreH9 : (problem_113_pre_z rows )) (PreH10 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH11 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH12 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH13 : (0 <= j)) (PreH14 : (j <= n)) (PreH15 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH16 : (0 <= sum)) (PreH17 : (sum < INT_MAX)) (PreH18 : (0 <= ch)) (PreH19 : (ch < INT_MAX)) (PreH20 : (0 <= numlen)) (PreH21 : (numlen < INT_MAX)) (PreH22 : (0 <= outlen)) (PreH23 : (outlen < INT_MAX)) (PreH24 : (0 <= k)) (PreH25 : (k < INT_MAX)) (PreH26 : (0 <= t)) (PreH27 : (t < INT_MAX)) (PreH28 : (tpl = (LitMap (template_literal_113)))) (PreH29 : (odd_count_state_113 rows i output_rows )) (PreH30 : ((Zlength (output_ptrs)) = i)) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> (Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0))
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur rows )
  **  (store_string cur (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.undef_full numbuf 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition odd_count_safety_wit_23 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (cur: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (tpl: Z) (t: Z) (k: Z) (outlen: Z) (numlen: Z) (ch: Z) (sum: Z) (j: Z) (n: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) < 48)) (PreH2 : (j < n)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (0 <= i)) (PreH6 : (i < lst_size_pre)) (PreH7 : (rows_well_formed_113 rows lst_size_pre )) (PreH8 : (problem_113_pre_z rows )) (PreH9 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH10 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH11 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH12 : (0 <= j)) (PreH13 : (j <= n)) (PreH14 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH15 : (0 <= sum)) (PreH16 : (sum < INT_MAX)) (PreH17 : (0 <= ch)) (PreH18 : (ch < INT_MAX)) (PreH19 : (0 <= numlen)) (PreH20 : (numlen < INT_MAX)) (PreH21 : (0 <= outlen)) (PreH22 : (outlen < INT_MAX)) (PreH23 : (0 <= k)) (PreH24 : (k < INT_MAX)) (PreH25 : (0 <= t)) (PreH26 : (t < INT_MAX)) (PreH27 : (tpl = (LitMap (template_literal_113)))) (PreH28 : (odd_count_state_113 rows i output_rows )) (PreH29 : ((Zlength (output_ptrs)) = i)) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> (Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0))
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur rows )
  **  (store_string cur (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.undef_full numbuf 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition odd_count_safety_wit_24 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (cur: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (tpl: Z) (t: Z) (k: Z) (outlen: Z) (numlen: Z) (ch: Z) (sum: Z) (j: Z) (n: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) % ( 2 ) ) <> 1)) (PreH2 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) <= 57)) (PreH3 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) >= 48)) (PreH4 : (j < n)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= i)) (PreH8 : (i < lst_size_pre)) (PreH9 : (rows_well_formed_113 rows lst_size_pre )) (PreH10 : (problem_113_pre_z rows )) (PreH11 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH12 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH13 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH14 : (0 <= j)) (PreH15 : (j <= n)) (PreH16 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH17 : (0 <= sum)) (PreH18 : (sum < INT_MAX)) (PreH19 : (0 <= ch)) (PreH20 : (ch < INT_MAX)) (PreH21 : (0 <= numlen)) (PreH22 : (numlen < INT_MAX)) (PreH23 : (0 <= outlen)) (PreH24 : (outlen < INT_MAX)) (PreH25 : (0 <= k)) (PreH26 : (k < INT_MAX)) (PreH27 : (0 <= t)) (PreH28 : (t < INT_MAX)) (PreH29 : (tpl = (LitMap (template_literal_113)))) (PreH30 : (odd_count_state_113 rows i output_rows )) (PreH31 : ((Zlength (output_ptrs)) = i)) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> (Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0))
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur rows )
  **  (store_string cur (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.undef_full numbuf 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition odd_count_safety_wit_25 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (out: Z) (data: Z) (i: Z) (n: Z) (sum: Z) (numlen: Z) (ch: Z) (outlen: Z) (k: Z) (t: Z) (tpl: Z) (cur: Z) (numbuf: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (0 <= i)) (PreH4 : (i < lst_size_pre)) (PreH5 : (rows_well_formed_113 rows lst_size_pre )) (PreH6 : (problem_113_pre_z rows )) (PreH7 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH9 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH10 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH11 : (0 <= sum)) (PreH12 : (sum < INT_MAX)) (PreH13 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH14 : (1 <= numlen)) (PreH15 : ((numlen + 1 ) < 32)) (PreH16 : ((Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) (PreH17 : (0 <= ch)) (PreH18 : (ch < INT_MAX)) (PreH19 : (0 <= outlen)) (PreH20 : (outlen < INT_MAX)) (PreH21 : (0 <= k)) (PreH22 : (k < INT_MAX)) (PreH23 : (0 <= t)) (PreH24 : (t < INT_MAX)) (PreH25 : (tpl = (LitMap (template_literal_113)))) (PreH26 : (odd_count_state_113 rows i output_rows )) (PreH27 : ((Zlength (output_ptrs)) = i)) (PreH28 : ((row_at_113 (i) (rows)) = (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH29 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH30 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur rows )
  **  (store_string cur (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((56 + (4 * (numlen - 1 ) ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (56 + (4 * (numlen - 1 ) ) )) ”
.

Definition odd_count_safety_wit_26 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (out: Z) (data: Z) (i: Z) (n: Z) (sum: Z) (numlen: Z) (ch: Z) (outlen: Z) (k: Z) (t: Z) (tpl: Z) (cur: Z) (numbuf: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (0 <= i)) (PreH4 : (i < lst_size_pre)) (PreH5 : (rows_well_formed_113 rows lst_size_pre )) (PreH6 : (problem_113_pre_z rows )) (PreH7 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH9 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH10 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH11 : (0 <= sum)) (PreH12 : (sum < INT_MAX)) (PreH13 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH14 : (1 <= numlen)) (PreH15 : ((numlen + 1 ) < 32)) (PreH16 : ((Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) (PreH17 : (0 <= ch)) (PreH18 : (ch < INT_MAX)) (PreH19 : (0 <= outlen)) (PreH20 : (outlen < INT_MAX)) (PreH21 : (0 <= k)) (PreH22 : (k < INT_MAX)) (PreH23 : (0 <= t)) (PreH24 : (t < INT_MAX)) (PreH25 : (tpl = (LitMap (template_literal_113)))) (PreH26 : (odd_count_state_113 rows i output_rows )) (PreH27 : ((Zlength (output_ptrs)) = i)) (PreH28 : ((row_at_113 (i) (rows)) = (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH29 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH30 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur rows )
  **  (store_string cur (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((4 * (numlen - 1 ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (4 * (numlen - 1 ) )) ”
.

Definition odd_count_safety_wit_27 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (out: Z) (data: Z) (i: Z) (n: Z) (sum: Z) (numlen: Z) (ch: Z) (outlen: Z) (k: Z) (t: Z) (tpl: Z) (cur: Z) (numbuf: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (0 <= i)) (PreH4 : (i < lst_size_pre)) (PreH5 : (rows_well_formed_113 rows lst_size_pre )) (PreH6 : (problem_113_pre_z rows )) (PreH7 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH9 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH10 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH11 : (0 <= sum)) (PreH12 : (sum < INT_MAX)) (PreH13 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH14 : (1 <= numlen)) (PreH15 : ((numlen + 1 ) < 32)) (PreH16 : ((Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) (PreH17 : (0 <= ch)) (PreH18 : (ch < INT_MAX)) (PreH19 : (0 <= outlen)) (PreH20 : (outlen < INT_MAX)) (PreH21 : (0 <= k)) (PreH22 : (k < INT_MAX)) (PreH23 : (0 <= t)) (PreH24 : (t < INT_MAX)) (PreH25 : (tpl = (LitMap (template_literal_113)))) (PreH26 : (odd_count_state_113 rows i output_rows )) (PreH27 : ((Zlength (output_ptrs)) = i)) (PreH28 : ((row_at_113 (i) (rows)) = (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH29 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH30 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur rows )
  **  (store_string cur (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((numlen - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (numlen - 1 )) ”
.

Definition odd_count_safety_wit_28 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (out: Z) (data: Z) (i: Z) (n: Z) (sum: Z) (numlen: Z) (ch: Z) (outlen: Z) (k: Z) (t: Z) (tpl: Z) (cur: Z) (numbuf: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (0 <= i)) (PreH4 : (i < lst_size_pre)) (PreH5 : (rows_well_formed_113 rows lst_size_pre )) (PreH6 : (problem_113_pre_z rows )) (PreH7 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH9 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH10 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH11 : (0 <= sum)) (PreH12 : (sum < INT_MAX)) (PreH13 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH14 : (1 <= numlen)) (PreH15 : ((numlen + 1 ) < 32)) (PreH16 : ((Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) (PreH17 : (0 <= ch)) (PreH18 : (ch < INT_MAX)) (PreH19 : (0 <= outlen)) (PreH20 : (outlen < INT_MAX)) (PreH21 : (0 <= k)) (PreH22 : (k < INT_MAX)) (PreH23 : (0 <= t)) (PreH24 : (t < INT_MAX)) (PreH25 : (tpl = (LitMap (template_literal_113)))) (PreH26 : (odd_count_state_113 rows i output_rows )) (PreH27 : ((Zlength (output_ptrs)) = i)) (PreH28 : ((row_at_113 (i) (rows)) = (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH29 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH30 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur rows )
  **  (store_string cur (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (56 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 56) ”
.

Definition odd_count_safety_wit_29 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (out: Z) (data: Z) (i: Z) (n: Z) (sum: Z) (numlen: Z) (ch: Z) (outlen: Z) (k: Z) (t: Z) (tpl: Z) (cur: Z) (numbuf: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (0 <= i)) (PreH4 : (i < lst_size_pre)) (PreH5 : (rows_well_formed_113 rows lst_size_pre )) (PreH6 : (problem_113_pre_z rows )) (PreH7 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH9 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH10 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH11 : (0 <= sum)) (PreH12 : (sum < INT_MAX)) (PreH13 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH14 : (1 <= numlen)) (PreH15 : ((numlen + 1 ) < 32)) (PreH16 : ((Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) (PreH17 : (0 <= ch)) (PreH18 : (ch < INT_MAX)) (PreH19 : (0 <= outlen)) (PreH20 : (outlen < INT_MAX)) (PreH21 : (0 <= k)) (PreH22 : (k < INT_MAX)) (PreH23 : (0 <= t)) (PreH24 : (t < INT_MAX)) (PreH25 : (tpl = (LitMap (template_literal_113)))) (PreH26 : (odd_count_state_113 rows i output_rows )) (PreH27 : ((Zlength (output_ptrs)) = i)) (PreH28 : ((row_at_113 (i) (rows)) = (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH29 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH30 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur rows )
  **  (store_string cur (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (4 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 4) ”
.

Definition odd_count_safety_wit_30 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (out: Z) (data: Z) (i: Z) (n: Z) (sum: Z) (numlen: Z) (ch: Z) (outlen: Z) (k: Z) (t: Z) (tpl: Z) (cur: Z) (numbuf: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (0 <= i)) (PreH4 : (i < lst_size_pre)) (PreH5 : (rows_well_formed_113 rows lst_size_pre )) (PreH6 : (problem_113_pre_z rows )) (PreH7 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH9 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH10 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH11 : (0 <= sum)) (PreH12 : (sum < INT_MAX)) (PreH13 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH14 : (1 <= numlen)) (PreH15 : ((numlen + 1 ) < 32)) (PreH16 : ((Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) (PreH17 : (0 <= ch)) (PreH18 : (ch < INT_MAX)) (PreH19 : (0 <= outlen)) (PreH20 : (outlen < INT_MAX)) (PreH21 : (0 <= k)) (PreH22 : (k < INT_MAX)) (PreH23 : (0 <= t)) (PreH24 : (t < INT_MAX)) (PreH25 : (tpl = (LitMap (template_literal_113)))) (PreH26 : (odd_count_state_113 rows i output_rows )) (PreH27 : ((Zlength (output_ptrs)) = i)) (PreH28 : ((row_at_113 (i) (rows)) = (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH29 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH30 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur rows )
  **  (store_string cur (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition odd_count_safety_wit_31 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (out: Z) (data: Z) (i: Z) (n: Z) (sum: Z) (numlen: Z) (outlen: Z) (ch: Z) (k: Z) (t: Z) (tpl: Z) (cur: Z) (numbuf: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (0 <= i)) (PreH4 : (i < lst_size_pre)) (PreH5 : (rows_well_formed_113 rows lst_size_pre )) (PreH6 : (problem_113_pre_z rows )) (PreH7 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH9 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH10 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH11 : (0 <= sum)) (PreH12 : (sum < INT_MAX)) (PreH13 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH14 : (1 <= numlen)) (PreH15 : ((numlen + 1 ) < 32)) (PreH16 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH17 : (0 < (outlen + 1 ))) (PreH18 : ((outlen + 1 ) < INT_MAX)) (PreH19 : ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))))) (PreH20 : (0 <= ch)) (PreH21 : (ch < INT_MAX)) (PreH22 : (0 <= k)) (PreH23 : (k < INT_MAX)) (PreH24 : (0 <= t)) (PreH25 : (t < INT_MAX)) (PreH26 : (tpl = (LitMap (template_literal_113)))) (PreH27 : (odd_count_state_113 rows i output_rows )) (PreH28 : ((Zlength (output_ptrs)) = i)) (PreH29 : ((row_at_113 (i) (rows)) = (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH30 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH31 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  ((( &( "row_out" ) )) # Ptr  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur rows )
  **  (store_string cur (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((outlen + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (outlen + 1 )) ”
.

Definition odd_count_safety_wit_32 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (out: Z) (data: Z) (i: Z) (n: Z) (sum: Z) (numlen: Z) (outlen: Z) (ch: Z) (k: Z) (t: Z) (tpl: Z) (cur: Z) (numbuf: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (0 <= i)) (PreH4 : (i < lst_size_pre)) (PreH5 : (rows_well_formed_113 rows lst_size_pre )) (PreH6 : (problem_113_pre_z rows )) (PreH7 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH9 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH10 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH11 : (0 <= sum)) (PreH12 : (sum < INT_MAX)) (PreH13 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH14 : (1 <= numlen)) (PreH15 : ((numlen + 1 ) < 32)) (PreH16 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH17 : (0 < (outlen + 1 ))) (PreH18 : ((outlen + 1 ) < INT_MAX)) (PreH19 : ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))))) (PreH20 : (0 <= ch)) (PreH21 : (ch < INT_MAX)) (PreH22 : (0 <= k)) (PreH23 : (k < INT_MAX)) (PreH24 : (0 <= t)) (PreH25 : (t < INT_MAX)) (PreH26 : (tpl = (LitMap (template_literal_113)))) (PreH27 : (odd_count_state_113 rows i output_rows )) (PreH28 : ((Zlength (output_ptrs)) = i)) (PreH29 : ((row_at_113 (i) (rows)) = (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH30 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH31 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  ((( &( "row_out" ) )) # Ptr  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur rows )
  **  (store_string cur (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition odd_count_safety_wit_33 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (out: Z) (data: Z) (i: Z) (n: Z) (sum: Z) (numlen: Z) (outlen: Z) (ch: Z) (k: Z) (t: Z) (tpl: Z) (cur: Z) (numbuf: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (0 <= 1)) (PreH4 : (0 <= numlen)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= i)) (PreH8 : (i < lst_size_pre)) (PreH9 : (rows_well_formed_113 rows lst_size_pre )) (PreH10 : (problem_113_pre_z rows )) (PreH11 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH12 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH13 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH14 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH15 : (0 <= sum)) (PreH16 : (sum < INT_MAX)) (PreH17 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH18 : (1 <= numlen)) (PreH19 : ((numlen + 1 ) < 32)) (PreH20 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH21 : (0 < (outlen + 1 ))) (PreH22 : ((outlen + 1 ) < INT_MAX)) (PreH23 : ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))))) (PreH24 : (0 <= ch)) (PreH25 : (ch < INT_MAX)) (PreH26 : (0 <= k)) (PreH27 : (k < INT_MAX)) (PreH28 : (0 <= t)) (PreH29 : (t < INT_MAX)) (PreH30 : (tpl = (LitMap (template_literal_113)))) (PreH31 : (odd_count_state_113 rows i output_rows )) (PreH32 : ((Zlength (output_ptrs)) = i)) (PreH33 : ((row_at_113 (i) (rows)) = (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH34 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH35 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  (CharArray.undef_full retval (outlen + 1 ) )
  **  (CharArray.full cur ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "row_out" ) )) # Ptr  |-> retval)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur rows )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition odd_count_safety_wit_34 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (out: Z) (data: Z) (i: Z) (n: Z) (sum: Z) (numlen: Z) (outlen: Z) (ch: Z) (k: Z) (t: Z) (tpl: Z) (cur: Z) (numbuf: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (0 <= 1)) (PreH4 : (0 <= numlen)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= i)) (PreH8 : (i < lst_size_pre)) (PreH9 : (rows_well_formed_113 rows lst_size_pre )) (PreH10 : (problem_113_pre_z rows )) (PreH11 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH12 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH13 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH14 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH15 : (0 <= sum)) (PreH16 : (sum < INT_MAX)) (PreH17 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH18 : (1 <= numlen)) (PreH19 : ((numlen + 1 ) < 32)) (PreH20 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH21 : (0 < (outlen + 1 ))) (PreH22 : ((outlen + 1 ) < INT_MAX)) (PreH23 : ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))))) (PreH24 : (0 <= ch)) (PreH25 : (ch < INT_MAX)) (PreH26 : (0 <= k)) (PreH27 : (k < INT_MAX)) (PreH28 : (0 <= t)) (PreH29 : (t < INT_MAX)) (PreH30 : (tpl = (LitMap (template_literal_113)))) (PreH31 : (odd_count_state_113 rows i output_rows )) (PreH32 : ((Zlength (output_ptrs)) = i)) (PreH33 : ((row_at_113 (i) (rows)) = (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH34 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH35 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  (CharArray.undef_full retval (outlen + 1 ) )
  **  (CharArray.full cur ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "row_out" ) )) # Ptr  |-> retval)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "k" ) )) # Int  |-> 0)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur rows )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition odd_count_safety_wit_35 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (row_out: Z) (numbuf: Z) (cur: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (tpl: Z) (written_prefix: (@list Z)) (t: Z) (k: Z) (outlen: Z) (numlen: Z) (ch: Z) (sum: Z) (n: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (0 <= i)) (PreH4 : (i < lst_size_pre)) (PreH5 : (rows_well_formed_113 rows lst_size_pre )) (PreH6 : (problem_113_pre_z rows )) (PreH7 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH9 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH10 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH11 : (0 <= sum)) (PreH12 : (sum < INT_MAX)) (PreH13 : (0 <= ch)) (PreH14 : (ch < INT_MAX)) (PreH15 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH16 : (1 <= numlen)) (PreH17 : ((numlen + 1 ) < 32)) (PreH18 : (all_ascii (decimal_digits_113 (sum)) )) (PreH19 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH20 : ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))))) (PreH21 : (k <= (outlen + 1 ))) (PreH22 : (0 <= t)) (PreH23 : (t <= 56)) (PreH24 : (template_len_113 = 56)) (PreH25 : ((StringLength (template_literal_113)) = 56)) (PreH26 : (template_fill_state_113 t (decimal_digits_113 (sum)) k written_prefix )) (PreH27 : (tpl = (LitMap (template_literal_113)))) (PreH28 : (odd_count_state_113 rows i output_rows )) (PreH29 : ((Zlength (output_ptrs)) = i)) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur rows )
  **  (store_string cur (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out)
  **  (CharArray.full row_out k written_prefix )
  **  (CharArray.undef_full (row_out + (k * sizeof(CHAR) ) ) ((outlen + 1 ) - k ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (56 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 56) ”
.

Definition odd_count_safety_wit_36 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (row_out: Z) (numbuf: Z) (cur: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (tpl: Z) (written_prefix: (@list Z)) (t: Z) (k: Z) (outlen: Z) (numlen: Z) (ch: Z) (sum: Z) (n: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (t < 56)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (0 <= i)) (PreH5 : (i < lst_size_pre)) (PreH6 : (rows_well_formed_113 rows lst_size_pre )) (PreH7 : (problem_113_pre_z rows )) (PreH8 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH9 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH10 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH11 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH12 : (0 <= sum)) (PreH13 : (sum < INT_MAX)) (PreH14 : (0 <= ch)) (PreH15 : (ch < INT_MAX)) (PreH16 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH17 : (1 <= numlen)) (PreH18 : ((numlen + 1 ) < 32)) (PreH19 : (all_ascii (decimal_digits_113 (sum)) )) (PreH20 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH21 : ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))))) (PreH22 : (k <= (outlen + 1 ))) (PreH23 : (0 <= t)) (PreH24 : (t <= 56)) (PreH25 : (template_len_113 = 56)) (PreH26 : ((StringLength (template_literal_113)) = 56)) (PreH27 : (template_fill_state_113 t (decimal_digits_113 (sum)) k written_prefix )) (PreH28 : (tpl = (LitMap (template_literal_113)))) (PreH29 : (odd_count_state_113 rows i output_rows )) (PreH30 : ((Zlength (output_ptrs)) = i)) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> (Znth t (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0))
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur rows )
  **  (store_string cur (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out)
  **  (CharArray.full row_out k written_prefix )
  **  (CharArray.undef_full (row_out + (k * sizeof(CHAR) ) ) ((outlen + 1 ) - k ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (105 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 105) ”
.

Definition odd_count_safety_wit_37 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (written_prefix: (@list Z)) (out: Z) (data: Z) (i: Z) (n: Z) (sum: Z) (ch: Z) (numlen: Z) (outlen: Z) (k: Z) (t: Z) (tpl: Z) (cur: Z) (numbuf: Z) (row_out: Z) (retval: Z) (PreH1 : (retval = (row_out + (k * sizeof(CHAR) ) ))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (0 <= k)) (PreH4 : (0 <= 1)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= i)) (PreH8 : (i < lst_size_pre)) (PreH9 : (rows_well_formed_113 rows lst_size_pre )) (PreH10 : (problem_113_pre_z rows )) (PreH11 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH12 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH13 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH14 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH15 : (0 <= sum)) (PreH16 : (sum < INT_MAX)) (PreH17 : (ch = 105)) (PreH18 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH19 : (1 <= numlen)) (PreH20 : ((numlen + 1 ) < 32)) (PreH21 : (all_ascii (decimal_digits_113 (sum)) )) (PreH22 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH23 : ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))))) (PreH24 : (k <= (outlen + 1 ))) (PreH25 : ((k + numlen ) <= (outlen + 1 ))) (PreH26 : (0 <= t)) (PreH27 : (t < 56)) (PreH28 : (template_len_113 = 56)) (PreH29 : ((StringLength (template_literal_113)) = 56)) (PreH30 : (template_fill_state_113 t (decimal_digits_113 (sum)) k written_prefix )) (PreH31 : (tpl = (LitMap (template_literal_113)))) (PreH32 : (odd_count_state_113 rows i output_rows )) (PreH33 : ((Zlength (output_ptrs)) = i)) ,
  (CharArray.full (row_out + (k * sizeof(CHAR) ) ) numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full cur ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur rows )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out)
  **  (CharArray.full row_out k written_prefix )
  **  (CharArray.undef_full (row_out + ((k + numlen ) * sizeof(CHAR) ) ) (((outlen + 1 ) - k ) - numlen ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((k + numlen ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + numlen )) ”
.

Definition odd_count_safety_wit_38 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (written_prefix: (@list Z)) (out: Z) (data: Z) (i: Z) (n: Z) (sum: Z) (ch: Z) (numlen: Z) (outlen: Z) (k: Z) (t: Z) (tpl: Z) (cur: Z) (numbuf: Z) (row_out: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH2 : (0 <= k)) (PreH3 : (0 <= 1)) (PreH4 : (0 <= numlen)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= i)) (PreH8 : (i < lst_size_pre)) (PreH9 : (rows_well_formed_113 rows lst_size_pre )) (PreH10 : (problem_113_pre_z rows )) (PreH11 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH12 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH13 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH14 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH15 : (0 <= sum)) (PreH16 : (sum < INT_MAX)) (PreH17 : (ch <> 105)) (PreH18 : (0 <= ch)) (PreH19 : (ch <= 127)) (PreH20 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH21 : (1 <= numlen)) (PreH22 : ((numlen + 1 ) < 32)) (PreH23 : (all_ascii (decimal_digits_113 (sum)) )) (PreH24 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH25 : ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))))) (PreH26 : (k <= (outlen + 1 ))) (PreH27 : ((k + 1 ) <= (outlen + 1 ))) (PreH28 : (0 <= t)) (PreH29 : (t < 56)) (PreH30 : (template_len_113 = 56)) (PreH31 : ((StringLength (template_literal_113)) = 56)) (PreH32 : (template_fill_state_113 t (decimal_digits_113 (sum)) k written_prefix )) (PreH33 : (tpl = (LitMap (template_literal_113)))) (PreH34 : (odd_count_state_113 rows i output_rows )) (PreH35 : ((Zlength (output_ptrs)) = i)) ,
  (CharArray.full row_out (k + 1 ) (app (written_prefix) ((cons (ch) ((@nil Z))))) )
  **  (CharArray.undef_seg row_out (k + 1 ) (k + 1 ) )
  **  (CharArray.full cur ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur rows )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out)
  **  (CharArray.undef_full (row_out + ((k + 1 ) * sizeof(CHAR) ) ) (((outlen + 1 ) - k ) - 1 ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition odd_count_safety_wit_39 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (written_prefix: (@list Z)) (out: Z) (data: Z) (i: Z) (n: Z) (sum: Z) (ch: Z) (numlen: Z) (outlen: Z) (k: Z) (t: Z) (tpl: Z) (cur: Z) (numbuf: Z) (row_out: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH2 : (0 <= k)) (PreH3 : (0 <= 1)) (PreH4 : (0 <= numlen)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= i)) (PreH8 : (i < lst_size_pre)) (PreH9 : (rows_well_formed_113 rows lst_size_pre )) (PreH10 : (problem_113_pre_z rows )) (PreH11 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH12 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH13 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH14 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH15 : (0 <= sum)) (PreH16 : (sum < INT_MAX)) (PreH17 : (ch <> 105)) (PreH18 : (0 <= ch)) (PreH19 : (ch <= 127)) (PreH20 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH21 : (1 <= numlen)) (PreH22 : ((numlen + 1 ) < 32)) (PreH23 : (all_ascii (decimal_digits_113 (sum)) )) (PreH24 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH25 : ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))))) (PreH26 : (k <= (outlen + 1 ))) (PreH27 : ((k + 1 ) <= (outlen + 1 ))) (PreH28 : (0 <= t)) (PreH29 : (t < 56)) (PreH30 : (template_len_113 = 56)) (PreH31 : ((StringLength (template_literal_113)) = 56)) (PreH32 : (template_fill_state_113 t (decimal_digits_113 (sum)) k written_prefix )) (PreH33 : (tpl = (LitMap (template_literal_113)))) (PreH34 : (odd_count_state_113 rows i output_rows )) (PreH35 : ((Zlength (output_ptrs)) = i)) ,
  (CharArray.full row_out (k + 1 ) (app (written_prefix) ((cons (ch) ((@nil Z))))) )
  **  (CharArray.undef_seg row_out (k + 1 ) (k + 1 ) )
  **  (CharArray.full cur ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur rows )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out)
  **  (CharArray.undef_full (row_out + ((k + 1 ) * sizeof(CHAR) ) ) (((outlen + 1 ) - k ) - 1 ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition odd_count_safety_wit_40 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (written_prefix: (@list Z)) (out: Z) (data: Z) (i: Z) (n: Z) (sum: Z) (ch: Z) (numlen: Z) (outlen: Z) (k: Z) (t: Z) (tpl: Z) (cur: Z) (numbuf: Z) (row_out: Z) (retval: Z) (PreH1 : (retval = (row_out + (k * sizeof(CHAR) ) ))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (0 <= k)) (PreH4 : (0 <= 1)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= i)) (PreH8 : (i < lst_size_pre)) (PreH9 : (rows_well_formed_113 rows lst_size_pre )) (PreH10 : (problem_113_pre_z rows )) (PreH11 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH12 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH13 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH14 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH15 : (0 <= sum)) (PreH16 : (sum < INT_MAX)) (PreH17 : (ch = 105)) (PreH18 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH19 : (1 <= numlen)) (PreH20 : ((numlen + 1 ) < 32)) (PreH21 : (all_ascii (decimal_digits_113 (sum)) )) (PreH22 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH23 : ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))))) (PreH24 : (k <= (outlen + 1 ))) (PreH25 : ((k + numlen ) <= (outlen + 1 ))) (PreH26 : (0 <= t)) (PreH27 : (t < 56)) (PreH28 : (template_len_113 = 56)) (PreH29 : ((StringLength (template_literal_113)) = 56)) (PreH30 : (template_fill_state_113 t (decimal_digits_113 (sum)) k written_prefix )) (PreH31 : (tpl = (LitMap (template_literal_113)))) (PreH32 : (odd_count_state_113 rows i output_rows )) (PreH33 : ((Zlength (output_ptrs)) = i)) ,
  (CharArray.full (row_out + (k * sizeof(CHAR) ) ) numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full cur ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> (k + numlen ))
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur rows )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out)
  **  (CharArray.full row_out k written_prefix )
  **  (CharArray.undef_full (row_out + ((k + numlen ) * sizeof(CHAR) ) ) (((outlen + 1 ) - k ) - numlen ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((t + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (t + 1 )) ”
.

Definition odd_count_safety_wit_41 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (written_prefix: (@list Z)) (out: Z) (data: Z) (i: Z) (n: Z) (sum: Z) (ch: Z) (numlen: Z) (outlen: Z) (k: Z) (t: Z) (tpl: Z) (cur: Z) (numbuf: Z) (row_out: Z) (retval: Z) (PreH1 : (retval = (row_out + (k * sizeof(CHAR) ) ))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (0 <= k)) (PreH4 : (0 <= 1)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= i)) (PreH8 : (i < lst_size_pre)) (PreH9 : (rows_well_formed_113 rows lst_size_pre )) (PreH10 : (problem_113_pre_z rows )) (PreH11 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH12 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH13 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH14 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH15 : (0 <= sum)) (PreH16 : (sum < INT_MAX)) (PreH17 : (ch = 105)) (PreH18 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH19 : (1 <= numlen)) (PreH20 : ((numlen + 1 ) < 32)) (PreH21 : (all_ascii (decimal_digits_113 (sum)) )) (PreH22 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH23 : ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))))) (PreH24 : (k <= (outlen + 1 ))) (PreH25 : ((k + numlen ) <= (outlen + 1 ))) (PreH26 : (0 <= t)) (PreH27 : (t < 56)) (PreH28 : (template_len_113 = 56)) (PreH29 : ((StringLength (template_literal_113)) = 56)) (PreH30 : (template_fill_state_113 t (decimal_digits_113 (sum)) k written_prefix )) (PreH31 : (tpl = (LitMap (template_literal_113)))) (PreH32 : (odd_count_state_113 rows i output_rows )) (PreH33 : ((Zlength (output_ptrs)) = i)) ,
  (CharArray.full (row_out + (k * sizeof(CHAR) ) ) numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full cur ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> (k + numlen ))
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur rows )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out)
  **  (CharArray.full row_out k written_prefix )
  **  (CharArray.undef_full (row_out + ((k + numlen ) * sizeof(CHAR) ) ) (((outlen + 1 ) - k ) - numlen ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition odd_count_safety_wit_42 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (written_prefix: (@list Z)) (out: Z) (data: Z) (i: Z) (n: Z) (sum: Z) (ch: Z) (numlen: Z) (outlen: Z) (k: Z) (t: Z) (tpl: Z) (cur: Z) (numbuf: Z) (row_out: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH2 : (0 <= k)) (PreH3 : (0 <= 1)) (PreH4 : (0 <= numlen)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= i)) (PreH8 : (i < lst_size_pre)) (PreH9 : (rows_well_formed_113 rows lst_size_pre )) (PreH10 : (problem_113_pre_z rows )) (PreH11 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH12 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH13 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH14 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH15 : (0 <= sum)) (PreH16 : (sum < INT_MAX)) (PreH17 : (ch <> 105)) (PreH18 : (0 <= ch)) (PreH19 : (ch <= 127)) (PreH20 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH21 : (1 <= numlen)) (PreH22 : ((numlen + 1 ) < 32)) (PreH23 : (all_ascii (decimal_digits_113 (sum)) )) (PreH24 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH25 : ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))))) (PreH26 : (k <= (outlen + 1 ))) (PreH27 : ((k + 1 ) <= (outlen + 1 ))) (PreH28 : (0 <= t)) (PreH29 : (t < 56)) (PreH30 : (template_len_113 = 56)) (PreH31 : ((StringLength (template_literal_113)) = 56)) (PreH32 : (template_fill_state_113 t (decimal_digits_113 (sum)) k written_prefix )) (PreH33 : (tpl = (LitMap (template_literal_113)))) (PreH34 : (odd_count_state_113 rows i output_rows )) (PreH35 : ((Zlength (output_ptrs)) = i)) ,
  (CharArray.full row_out (k + 1 ) (app (written_prefix) ((cons (ch) ((@nil Z))))) )
  **  (CharArray.undef_seg row_out (k + 1 ) (k + 1 ) )
  **  (CharArray.full cur ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur rows )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out)
  **  (CharArray.undef_full (row_out + ((k + 1 ) * sizeof(CHAR) ) ) (((outlen + 1 ) - k ) - 1 ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((t + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (t + 1 )) ”
.

Definition odd_count_safety_wit_43 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (written_prefix: (@list Z)) (out: Z) (data: Z) (i: Z) (n: Z) (sum: Z) (ch: Z) (numlen: Z) (outlen: Z) (k: Z) (t: Z) (tpl: Z) (cur: Z) (numbuf: Z) (row_out: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH2 : (0 <= k)) (PreH3 : (0 <= 1)) (PreH4 : (0 <= numlen)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= i)) (PreH8 : (i < lst_size_pre)) (PreH9 : (rows_well_formed_113 rows lst_size_pre )) (PreH10 : (problem_113_pre_z rows )) (PreH11 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH12 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH13 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH14 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH15 : (0 <= sum)) (PreH16 : (sum < INT_MAX)) (PreH17 : (ch <> 105)) (PreH18 : (0 <= ch)) (PreH19 : (ch <= 127)) (PreH20 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH21 : (1 <= numlen)) (PreH22 : ((numlen + 1 ) < 32)) (PreH23 : (all_ascii (decimal_digits_113 (sum)) )) (PreH24 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH25 : ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))))) (PreH26 : (k <= (outlen + 1 ))) (PreH27 : ((k + 1 ) <= (outlen + 1 ))) (PreH28 : (0 <= t)) (PreH29 : (t < 56)) (PreH30 : (template_len_113 = 56)) (PreH31 : ((StringLength (template_literal_113)) = 56)) (PreH32 : (template_fill_state_113 t (decimal_digits_113 (sum)) k written_prefix )) (PreH33 : (tpl = (LitMap (template_literal_113)))) (PreH34 : (odd_count_state_113 rows i output_rows )) (PreH35 : ((Zlength (output_ptrs)) = i)) ,
  (CharArray.full row_out (k + 1 ) (app (written_prefix) ((cons (ch) ((@nil Z))))) )
  **  (CharArray.undef_seg row_out (k + 1 ) (k + 1 ) )
  **  (CharArray.full cur ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur rows )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out)
  **  (CharArray.undef_full (row_out + ((k + 1 ) * sizeof(CHAR) ) ) (((outlen + 1 ) - k ) - 1 ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition odd_count_safety_wit_44 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (written_prefix: (@list Z)) (out: Z) (data: Z) (i: Z) (n: Z) (sum: Z) (ch: Z) (numlen: Z) (outlen: Z) (k: Z) (t: Z) (tpl: Z) (cur: Z) (numbuf: Z) (row_out: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (0 <= i)) (PreH4 : (i < lst_size_pre)) (PreH5 : (rows_well_formed_113 rows lst_size_pre )) (PreH6 : (problem_113_pre_z rows )) (PreH7 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH9 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH10 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH11 : (0 <= sum)) (PreH12 : (sum < INT_MAX)) (PreH13 : (0 <= ch)) (PreH14 : (ch < INT_MAX)) (PreH15 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH16 : (1 <= numlen)) (PreH17 : ((numlen + 1 ) < 32)) (PreH18 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH19 : ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))))) (PreH20 : (template_fill_state_113 t (decimal_digits_113 (sum)) k written_prefix )) (PreH21 : (t >= 56)) (PreH22 : (t <= template_len_113)) (PreH23 : ((app (written_prefix) ((cons (0) ((@nil Z))))) = (odd_count_row_113 ((row_at_113 (i) (rows)))))) (PreH24 : ((k + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))))) (PreH25 : (tpl = (LitMap (template_literal_113)))) (PreH26 : (odd_count_state_113 rows i output_rows )) (PreH27 : ((Zlength (output_ptrs)) = i)) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur rows )
  **  (store_string cur (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out)
  **  (CharArray.full row_out k written_prefix )
  **  (CharArray.undef_seg row_out k (k + 1 ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition odd_count_safety_wit_45 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (written_prefix: (@list Z)) (out: Z) (data: Z) (i: Z) (n: Z) (sum: Z) (ch: Z) (numlen: Z) (outlen: Z) (k: Z) (t: Z) (tpl: Z) (cur: Z) (numbuf: Z) (row_out: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (0 <= k)) (PreH4 : (0 <= 1)) (PreH5 : (0 <= numlen)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= i)) (PreH9 : (i < lst_size_pre)) (PreH10 : (rows_well_formed_113 rows lst_size_pre )) (PreH11 : (problem_113_pre_z rows )) (PreH12 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH13 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH14 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH15 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH16 : (0 <= sum)) (PreH17 : (sum < INT_MAX)) (PreH18 : (0 <= ch)) (PreH19 : (ch < INT_MAX)) (PreH20 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH21 : (1 <= numlen)) (PreH22 : ((numlen + 1 ) < 32)) (PreH23 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH24 : ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))))) (PreH25 : (template_fill_state_113 t (decimal_digits_113 (sum)) k written_prefix )) (PreH26 : (t >= 56)) (PreH27 : (t <= template_len_113)) (PreH28 : ((app (written_prefix) ((cons (0) ((@nil Z))))) = (odd_count_row_113 ((row_at_113 (i) (rows)))))) (PreH29 : ((k + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))))) (PreH30 : (tpl = (LitMap (template_literal_113)))) (PreH31 : (odd_count_state_113 rows i output_rows )) (PreH32 : ((Zlength (output_ptrs)) = i)) ,
  (PtrArray.seg data 0 (i + 1 ) (app (output_ptrs) ((cons (row_out) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (i + 1 ) lst_size_pre )
  **  (CharArray.full row_out (k + 1 ) (app (written_prefix) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full cur ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur rows )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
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
  “ (retval <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 < INT_MAX) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 < INT_MAX) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 < INT_MAX) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 < INT_MAX) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 < INT_MAX) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 < INT_MAX) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 < INT_MAX) ” 
  &&  “ (((LitMap (("the number of odd elements in the string i of the input."%string))) + (0 * sizeof(CHAR) ) ) = (LitMap (template_literal_113))) ” 
  &&  “ (odd_count_state_113 rows 0 output_rows ) ” 
  &&  “ ((Zlength (output_ptrs)) = 0) ”
  &&  (CharPtrArray2.full lst_pre lst_size_pre rows )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg retval_2 0 0 output_ptrs )
  **  (PtrArray.undef_seg retval_2 0 lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.undef_full retval_3 32 )
  **  (store_stringLit ((LitMap (("the number of odd elements in the string i of the input."%string))) + (0 * sizeof(CHAR) ) ) template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
) \/
(
forall (lst_size_pre: Z) (rows: (@list (@list Z))) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (0 <= lst_size_pre)) (PreH5 : (lst_size_pre <= 100)) (PreH6 : (rows_well_formed_113 rows lst_size_pre )) (PreH7 : forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p_3) (rows)))))))) + 1 ) < 32))) (PreH8 : forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_4) (rows)))))) < INT_MAX))) (PreH9 : (problem_113_pre_z rows )) ,
  (CharArray.undef_full retval_3 32 )
  **  (GlobalStrings LitMap )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ (retval <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 < INT_MAX) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 < INT_MAX) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 < INT_MAX) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 < INT_MAX) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 < INT_MAX) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 < INT_MAX) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 < INT_MAX) ” 
  &&  “ (((LitMap (("the number of odd elements in the string i of the input."%string))) + (0 * sizeof(CHAR) ) ) = (LitMap (template_literal_113))) ” 
  &&  “ (odd_count_state_113 rows 0 output_rows ) ” 
  &&  “ ((Zlength ((@nil Z))) = 0) ”
  &&  (odd_count_rows_heap_113 (@nil Z) output_rows )
  **  (CharArray.undef_full retval_3 32 )
  **  (store_stringLit ((LitMap (("the number of odd elements in the string i of the input."%string))) + (0 * sizeof(CHAR) ) ) template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
).

Definition odd_count_entail_wit_2 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (tpl: Z) (t: Z) (k: Z) (outlen: Z) (numlen: Z) (ch: Z) (sum: Z) (n: Z) (i: Z) (data: Z) (out: Z) (row_ptr: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < lst_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (0 <= i)) (PreH6 : (i <= lst_size_pre)) (PreH7 : (rows_well_formed_113 rows lst_size_pre )) (PreH8 : (problem_113_pre_z rows )) (PreH9 : forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p_3) (rows)))))))) + 1 ) < 32))) (PreH10 : forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_4) (rows)))))) < INT_MAX))) (PreH11 : (0 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : (0 <= sum)) (PreH14 : (sum < INT_MAX)) (PreH15 : (0 <= ch)) (PreH16 : (ch < INT_MAX)) (PreH17 : (0 <= numlen)) (PreH18 : (numlen < INT_MAX)) (PreH19 : (0 <= outlen)) (PreH20 : (outlen < INT_MAX)) (PreH21 : (0 <= k)) (PreH22 : (k < INT_MAX)) (PreH23 : (0 <= t)) (PreH24 : (t < INT_MAX)) (PreH25 : (tpl = (LitMap (template_literal_113)))) (PreH26 : (odd_count_state_113 rows i output_rows_2 )) (PreH27 : ((Zlength (output_ptrs_2)) = i)) ,
  (CharPtrArray2.full lst_pre lst_size_pre rows )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs_2 )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.undef_full numbuf 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum < INT_MAX) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch < INT_MAX) ” 
  &&  “ (0 <= numlen) ” 
  &&  “ (numlen < INT_MAX) ” 
  &&  “ (0 <= outlen) ” 
  &&  “ (outlen < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ (0 <= t) ” 
  &&  “ (t < INT_MAX) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ” 
  &&  “ ((row_at_113 (i) (rows)) = (c_string ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) ) ” 
  &&  “ ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX) ”
  &&  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
) \/
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (tpl: Z) (t: Z) (k: Z) (outlen: Z) (numlen: Z) (ch: Z) (sum: Z) (n: Z) (i: Z) (data: Z) (out: Z) (row_ptr: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < lst_size_pre)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (0 <= i)) (PreH6 : (i <= lst_size_pre)) (PreH7 : (rows_well_formed_113 rows lst_size_pre )) (PreH8 : (problem_113_pre_z rows )) (PreH9 : forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p_3) (rows)))))))) + 1 ) < 32))) (PreH10 : forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_4) (rows)))))) < INT_MAX))) (PreH11 : (0 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : (0 <= sum)) (PreH14 : (sum < INT_MAX)) (PreH15 : (0 <= ch)) (PreH16 : (ch < INT_MAX)) (PreH17 : (0 <= numlen)) (PreH18 : (numlen < INT_MAX)) (PreH19 : (0 <= outlen)) (PreH20 : (outlen < INT_MAX)) (PreH21 : (0 <= k)) (PreH22 : (k < INT_MAX)) (PreH23 : (0 <= t)) (PreH24 : (t < INT_MAX)) (PreH25 : (tpl = (LitMap (template_literal_113)))) (PreH26 : (odd_count_state_113 rows i output_rows_2 )) (PreH27 : ((Zlength (output_ptrs_2)) = i)) ,
  (GlobalStrings_missing LitMap (cons (template_literal_113) ((cons (template_literal_113) ((@nil string))))) )
  **  (CharPtrArray2.full lst_pre lst_size_pre rows )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.undef_full numbuf 32 )
  **  (store_stringLit tpl template_literal_113 )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum < INT_MAX) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch < INT_MAX) ” 
  &&  “ (0 <= numlen) ” 
  &&  “ (numlen < INT_MAX) ” 
  &&  “ (0 <= outlen) ” 
  &&  “ (outlen < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ (0 <= t) ” 
  &&  “ (t < INT_MAX) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ ((Zlength (output_ptrs_2)) = i) ” 
  &&  “ ((row_at_113 (i) (rows)) = (c_string ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) ) ” 
  &&  “ ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX) ”
  &&  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
).

Definition odd_count_entail_wit_3 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (out: Z) (data: Z) (i: Z) (n: Z) (sum: Z) (ch: Z) (numlen: Z) (outlen: Z) (k: Z) (t: Z) (tpl: Z) (cur: Z) (numbuf: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (0 <= i)) (PreH6 : (i < lst_size_pre)) (PreH7 : (rows_well_formed_113 rows lst_size_pre )) (PreH8 : (problem_113_pre_z rows )) (PreH9 : forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p_3) (rows)))))))) + 1 ) < 32))) (PreH10 : forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_4) (rows)))))) < INT_MAX))) (PreH11 : (0 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : (0 <= sum)) (PreH14 : (sum < INT_MAX)) (PreH15 : (0 <= ch)) (PreH16 : (ch < INT_MAX)) (PreH17 : (0 <= numlen)) (PreH18 : (numlen < INT_MAX)) (PreH19 : (0 <= outlen)) (PreH20 : (outlen < INT_MAX)) (PreH21 : (0 <= k)) (PreH22 : (k < INT_MAX)) (PreH23 : (0 <= t)) (PreH24 : (t < INT_MAX)) (PreH25 : (tpl = (LitMap (template_literal_113)))) (PreH26 : (odd_count_state_113 rows i output_rows_2 )) (PreH27 : ((Zlength (output_ptrs_2)) = i)) (PreH28 : ((row_at_113 (i) (rows)) = (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH29 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH30 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  (store_string cur (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur rows )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs_2 )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.undef_full numbuf 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (retval = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (0 = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (0))) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 < INT_MAX) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch < INT_MAX) ” 
  &&  “ (0 <= numlen) ” 
  &&  “ (numlen < INT_MAX) ” 
  &&  “ (0 <= outlen) ” 
  &&  “ (outlen < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ (0 <= t) ” 
  &&  “ (t < INT_MAX) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ”
  &&  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur rows )
  **  (store_string cur (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
) \/
(
forall (lst_size_pre: Z) (rows: (@list (@list Z))) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (out: Z) (data: Z) (i: Z) (n: Z) (sum: Z) (ch: Z) (numlen: Z) (outlen: Z) (k: Z) (t: Z) (tpl: Z) (numbuf: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (0 <= i)) (PreH6 : (i < lst_size_pre)) (PreH7 : (rows_well_formed_113 rows lst_size_pre )) (PreH8 : (problem_113_pre_z rows )) (PreH9 : forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p_3) (rows)))))))) + 1 ) < 32))) (PreH10 : forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_4) (rows)))))) < INT_MAX))) (PreH11 : (0 <= n)) (PreH12 : (n < INT_MAX)) (PreH13 : (0 <= sum)) (PreH14 : (sum < INT_MAX)) (PreH15 : (0 <= ch)) (PreH16 : (ch < INT_MAX)) (PreH17 : (0 <= numlen)) (PreH18 : (numlen < INT_MAX)) (PreH19 : (0 <= outlen)) (PreH20 : (outlen < INT_MAX)) (PreH21 : (0 <= k)) (PreH22 : (k < INT_MAX)) (PreH23 : (0 <= t)) (PreH24 : (t < INT_MAX)) (PreH25 : (tpl = (LitMap (template_literal_113)))) (PreH26 : (odd_count_state_113 rows i output_rows_2 )) (PreH27 : ((Zlength (output_ptrs_2)) = i)) (PreH28 : ((row_at_113 (i) (rows)) = (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH29 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH30 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  (GlobalStrings_missing LitMap (cons (template_literal_113) ((cons (template_literal_113) ((@nil string))))) )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.undef_full numbuf 32 )
  **  (store_stringLit tpl template_literal_113 )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (retval = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (0 = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (0))) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 < INT_MAX) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch < INT_MAX) ” 
  &&  “ (0 <= numlen) ” 
  &&  “ (numlen < INT_MAX) ” 
  &&  “ (0 <= outlen) ” 
  &&  “ (outlen < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ (0 <= t) ” 
  &&  “ (t < INT_MAX) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ ((Zlength (output_ptrs_2)) = i) ”
  &&  (odd_count_rows_heap_113 output_ptrs_2 output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
).

Definition odd_count_entail_wit_4_1 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (cur: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (tpl: Z) (t: Z) (k: Z) (outlen: Z) (numlen: Z) (ch: Z) (sum: Z) (j: Z) (n: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) % ( 2 ) ) = 1)) (PreH2 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) <= 57)) (PreH3 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) >= 48)) (PreH4 : (j < n)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= i)) (PreH8 : (i < lst_size_pre)) (PreH9 : (rows_well_formed_113 rows lst_size_pre )) (PreH10 : (problem_113_pre_z rows )) (PreH11 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH12 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH13 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH14 : (0 <= j)) (PreH15 : (j <= n)) (PreH16 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH17 : (0 <= sum)) (PreH18 : (sum < INT_MAX)) (PreH19 : (0 <= ch)) (PreH20 : (ch < INT_MAX)) (PreH21 : (0 <= numlen)) (PreH22 : (numlen < INT_MAX)) (PreH23 : (0 <= outlen)) (PreH24 : (outlen < INT_MAX)) (PreH25 : (0 <= k)) (PreH26 : (k < INT_MAX)) (PreH27 : (0 <= t)) (PreH28 : (t < INT_MAX)) (PreH29 : (tpl = (LitMap (template_literal_113)))) (PreH30 : (odd_count_state_113 rows i output_rows_2 )) (PreH31 : ((Zlength (output_ptrs_2)) = i)) ,
  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur rows )
  **  (store_string cur (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs_2 )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.undef_full numbuf 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= n) ” 
  &&  “ ((sum + 1 ) = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) ((j + 1 )))) ” 
  &&  “ (0 <= (sum + 1 )) ” 
  &&  “ ((sum + 1 ) < INT_MAX) ” 
  &&  “ (0 <= (Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0)) ” 
  &&  “ ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) < INT_MAX) ” 
  &&  “ (0 <= numlen) ” 
  &&  “ (numlen < INT_MAX) ” 
  &&  “ (0 <= outlen) ” 
  &&  “ (outlen < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ (0 <= t) ” 
  &&  “ (t < INT_MAX) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ”
  &&  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur rows )
  **  (store_string cur (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
) \/
(
forall (lst_size_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (tpl: Z) (t: Z) (k: Z) (outlen: Z) (numlen: Z) (ch: Z) (sum: Z) (j: Z) (n: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH2 : (((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) % ( 2 ) ) = 1)) (PreH3 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) <= 57)) (PreH4 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) >= 48)) (PreH5 : (j < n)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= i)) (PreH9 : (i < lst_size_pre)) (PreH10 : (rows_well_formed_113 rows lst_size_pre )) (PreH11 : (problem_113_pre_z rows )) (PreH12 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH13 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH14 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH15 : (0 <= j)) (PreH16 : (j <= n)) (PreH17 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH18 : (0 <= sum)) (PreH19 : (sum < INT_MAX)) (PreH20 : (0 <= ch)) (PreH21 : (ch < INT_MAX)) (PreH22 : (0 <= numlen)) (PreH23 : (numlen < INT_MAX)) (PreH24 : (0 <= outlen)) (PreH25 : (outlen < INT_MAX)) (PreH26 : (0 <= k)) (PreH27 : (k < INT_MAX)) (PreH28 : (0 <= t)) (PreH29 : (t < INT_MAX)) (PreH30 : (tpl = (LitMap (template_literal_113)))) (PreH31 : (odd_count_state_113 rows i output_rows_2 )) (PreH32 : ((Zlength (output_ptrs_2)) = i)) ,
  (GlobalStrings_missing LitMap (cons (template_literal_113) ((cons (template_literal_113) ((@nil string))))) )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.undef_full numbuf 32 )
  **  (store_stringLit tpl template_literal_113 )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= n) ” 
  &&  “ ((sum + 1 ) = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) ((j + 1 )))) ” 
  &&  “ (0 <= (sum + 1 )) ” 
  &&  “ ((sum + 1 ) < INT_MAX) ” 
  &&  “ (0 <= (Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0)) ” 
  &&  “ ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) < INT_MAX) ” 
  &&  “ (0 <= numlen) ” 
  &&  “ (numlen < INT_MAX) ” 
  &&  “ (0 <= outlen) ” 
  &&  “ (outlen < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ (0 <= t) ” 
  &&  “ (t < INT_MAX) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ ((Zlength (output_ptrs_2)) = i) ”
  &&  (odd_count_rows_heap_113 output_ptrs_2 output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
).

Definition odd_count_entail_wit_4_2 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (cur: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (tpl: Z) (t: Z) (k: Z) (outlen: Z) (numlen: Z) (ch: Z) (sum: Z) (j: Z) (n: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) > 57)) (PreH2 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) >= 48)) (PreH3 : (j < n)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (0 <= i)) (PreH7 : (i < lst_size_pre)) (PreH8 : (rows_well_formed_113 rows lst_size_pre )) (PreH9 : (problem_113_pre_z rows )) (PreH10 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH11 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH12 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH13 : (0 <= j)) (PreH14 : (j <= n)) (PreH15 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH16 : (0 <= sum)) (PreH17 : (sum < INT_MAX)) (PreH18 : (0 <= ch)) (PreH19 : (ch < INT_MAX)) (PreH20 : (0 <= numlen)) (PreH21 : (numlen < INT_MAX)) (PreH22 : (0 <= outlen)) (PreH23 : (outlen < INT_MAX)) (PreH24 : (0 <= k)) (PreH25 : (k < INT_MAX)) (PreH26 : (0 <= t)) (PreH27 : (t < INT_MAX)) (PreH28 : (tpl = (LitMap (template_literal_113)))) (PreH29 : (odd_count_state_113 rows i output_rows_2 )) (PreH30 : ((Zlength (output_ptrs_2)) = i)) ,
  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur rows )
  **  (store_string cur (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs_2 )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.undef_full numbuf 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= n) ” 
  &&  “ (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) ((j + 1 )))) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum < INT_MAX) ” 
  &&  “ (0 <= (Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0)) ” 
  &&  “ ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) < INT_MAX) ” 
  &&  “ (0 <= numlen) ” 
  &&  “ (numlen < INT_MAX) ” 
  &&  “ (0 <= outlen) ” 
  &&  “ (outlen < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ (0 <= t) ” 
  &&  “ (t < INT_MAX) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ”
  &&  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur rows )
  **  (store_string cur (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
) \/
(
forall (lst_size_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (tpl: Z) (t: Z) (k: Z) (outlen: Z) (numlen: Z) (ch: Z) (sum: Z) (j: Z) (n: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH2 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) > 57)) (PreH3 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) >= 48)) (PreH4 : (j < n)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= i)) (PreH8 : (i < lst_size_pre)) (PreH9 : (rows_well_formed_113 rows lst_size_pre )) (PreH10 : (problem_113_pre_z rows )) (PreH11 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH12 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH13 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH14 : (0 <= j)) (PreH15 : (j <= n)) (PreH16 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH17 : (0 <= sum)) (PreH18 : (sum < INT_MAX)) (PreH19 : (0 <= ch)) (PreH20 : (ch < INT_MAX)) (PreH21 : (0 <= numlen)) (PreH22 : (numlen < INT_MAX)) (PreH23 : (0 <= outlen)) (PreH24 : (outlen < INT_MAX)) (PreH25 : (0 <= k)) (PreH26 : (k < INT_MAX)) (PreH27 : (0 <= t)) (PreH28 : (t < INT_MAX)) (PreH29 : (tpl = (LitMap (template_literal_113)))) (PreH30 : (odd_count_state_113 rows i output_rows_2 )) (PreH31 : ((Zlength (output_ptrs_2)) = i)) ,
  (GlobalStrings_missing LitMap (cons (template_literal_113) ((cons (template_literal_113) ((@nil string))))) )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.undef_full numbuf 32 )
  **  (store_stringLit tpl template_literal_113 )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= n) ” 
  &&  “ (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) ((j + 1 )))) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum < INT_MAX) ” 
  &&  “ (0 <= (Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0)) ” 
  &&  “ ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) < INT_MAX) ” 
  &&  “ (0 <= numlen) ” 
  &&  “ (numlen < INT_MAX) ” 
  &&  “ (0 <= outlen) ” 
  &&  “ (outlen < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ (0 <= t) ” 
  &&  “ (t < INT_MAX) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ ((Zlength (output_ptrs_2)) = i) ”
  &&  (odd_count_rows_heap_113 output_ptrs_2 output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
).

Definition odd_count_entail_wit_4_3 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (cur: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (tpl: Z) (t: Z) (k: Z) (outlen: Z) (numlen: Z) (ch: Z) (sum: Z) (j: Z) (n: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) < 48)) (PreH2 : (j < n)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (0 <= i)) (PreH6 : (i < lst_size_pre)) (PreH7 : (rows_well_formed_113 rows lst_size_pre )) (PreH8 : (problem_113_pre_z rows )) (PreH9 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH10 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH11 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH12 : (0 <= j)) (PreH13 : (j <= n)) (PreH14 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH15 : (0 <= sum)) (PreH16 : (sum < INT_MAX)) (PreH17 : (0 <= ch)) (PreH18 : (ch < INT_MAX)) (PreH19 : (0 <= numlen)) (PreH20 : (numlen < INT_MAX)) (PreH21 : (0 <= outlen)) (PreH22 : (outlen < INT_MAX)) (PreH23 : (0 <= k)) (PreH24 : (k < INT_MAX)) (PreH25 : (0 <= t)) (PreH26 : (t < INT_MAX)) (PreH27 : (tpl = (LitMap (template_literal_113)))) (PreH28 : (odd_count_state_113 rows i output_rows_2 )) (PreH29 : ((Zlength (output_ptrs_2)) = i)) ,
  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur rows )
  **  (store_string cur (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs_2 )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.undef_full numbuf 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= n) ” 
  &&  “ (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) ((j + 1 )))) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum < INT_MAX) ” 
  &&  “ (0 <= (Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0)) ” 
  &&  “ ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) < INT_MAX) ” 
  &&  “ (0 <= numlen) ” 
  &&  “ (numlen < INT_MAX) ” 
  &&  “ (0 <= outlen) ” 
  &&  “ (outlen < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ (0 <= t) ” 
  &&  “ (t < INT_MAX) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ”
  &&  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur rows )
  **  (store_string cur (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
) \/
(
forall (lst_size_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (tpl: Z) (t: Z) (k: Z) (outlen: Z) (numlen: Z) (ch: Z) (sum: Z) (j: Z) (n: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH2 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) < 48)) (PreH3 : (j < n)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (0 <= i)) (PreH7 : (i < lst_size_pre)) (PreH8 : (rows_well_formed_113 rows lst_size_pre )) (PreH9 : (problem_113_pre_z rows )) (PreH10 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH11 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH12 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH13 : (0 <= j)) (PreH14 : (j <= n)) (PreH15 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH16 : (0 <= sum)) (PreH17 : (sum < INT_MAX)) (PreH18 : (0 <= ch)) (PreH19 : (ch < INT_MAX)) (PreH20 : (0 <= numlen)) (PreH21 : (numlen < INT_MAX)) (PreH22 : (0 <= outlen)) (PreH23 : (outlen < INT_MAX)) (PreH24 : (0 <= k)) (PreH25 : (k < INT_MAX)) (PreH26 : (0 <= t)) (PreH27 : (t < INT_MAX)) (PreH28 : (tpl = (LitMap (template_literal_113)))) (PreH29 : (odd_count_state_113 rows i output_rows_2 )) (PreH30 : ((Zlength (output_ptrs_2)) = i)) ,
  (GlobalStrings_missing LitMap (cons (template_literal_113) ((cons (template_literal_113) ((@nil string))))) )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.undef_full numbuf 32 )
  **  (store_stringLit tpl template_literal_113 )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= n) ” 
  &&  “ (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) ((j + 1 )))) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum < INT_MAX) ” 
  &&  “ (0 <= (Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0)) ” 
  &&  “ ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) < INT_MAX) ” 
  &&  “ (0 <= numlen) ” 
  &&  “ (numlen < INT_MAX) ” 
  &&  “ (0 <= outlen) ” 
  &&  “ (outlen < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ (0 <= t) ” 
  &&  “ (t < INT_MAX) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ ((Zlength (output_ptrs_2)) = i) ”
  &&  (odd_count_rows_heap_113 output_ptrs_2 output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
).

Definition odd_count_entail_wit_4_4 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (cur: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (tpl: Z) (t: Z) (k: Z) (outlen: Z) (numlen: Z) (ch: Z) (sum: Z) (j: Z) (n: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) % ( 2 ) ) <> 1)) (PreH2 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) <= 57)) (PreH3 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) >= 48)) (PreH4 : (j < n)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= i)) (PreH8 : (i < lst_size_pre)) (PreH9 : (rows_well_formed_113 rows lst_size_pre )) (PreH10 : (problem_113_pre_z rows )) (PreH11 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH12 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH13 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH14 : (0 <= j)) (PreH15 : (j <= n)) (PreH16 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH17 : (0 <= sum)) (PreH18 : (sum < INT_MAX)) (PreH19 : (0 <= ch)) (PreH20 : (ch < INT_MAX)) (PreH21 : (0 <= numlen)) (PreH22 : (numlen < INT_MAX)) (PreH23 : (0 <= outlen)) (PreH24 : (outlen < INT_MAX)) (PreH25 : (0 <= k)) (PreH26 : (k < INT_MAX)) (PreH27 : (0 <= t)) (PreH28 : (t < INT_MAX)) (PreH29 : (tpl = (LitMap (template_literal_113)))) (PreH30 : (odd_count_state_113 rows i output_rows_2 )) (PreH31 : ((Zlength (output_ptrs_2)) = i)) ,
  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur rows )
  **  (store_string cur (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs_2 )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.undef_full numbuf 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= n) ” 
  &&  “ (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) ((j + 1 )))) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum < INT_MAX) ” 
  &&  “ (0 <= (Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0)) ” 
  &&  “ ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) < INT_MAX) ” 
  &&  “ (0 <= numlen) ” 
  &&  “ (numlen < INT_MAX) ” 
  &&  “ (0 <= outlen) ” 
  &&  “ (outlen < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ (0 <= t) ” 
  &&  “ (t < INT_MAX) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ”
  &&  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur rows )
  **  (store_string cur (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
) \/
(
forall (lst_size_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (tpl: Z) (t: Z) (k: Z) (outlen: Z) (numlen: Z) (ch: Z) (sum: Z) (j: Z) (n: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH2 : (((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) % ( 2 ) ) <> 1)) (PreH3 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) <= 57)) (PreH4 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) >= 48)) (PreH5 : (j < n)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= i)) (PreH9 : (i < lst_size_pre)) (PreH10 : (rows_well_formed_113 rows lst_size_pre )) (PreH11 : (problem_113_pre_z rows )) (PreH12 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH13 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH14 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH15 : (0 <= j)) (PreH16 : (j <= n)) (PreH17 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH18 : (0 <= sum)) (PreH19 : (sum < INT_MAX)) (PreH20 : (0 <= ch)) (PreH21 : (ch < INT_MAX)) (PreH22 : (0 <= numlen)) (PreH23 : (numlen < INT_MAX)) (PreH24 : (0 <= outlen)) (PreH25 : (outlen < INT_MAX)) (PreH26 : (0 <= k)) (PreH27 : (k < INT_MAX)) (PreH28 : (0 <= t)) (PreH29 : (t < INT_MAX)) (PreH30 : (tpl = (LitMap (template_literal_113)))) (PreH31 : (odd_count_state_113 rows i output_rows_2 )) (PreH32 : ((Zlength (output_ptrs_2)) = i)) ,
  (GlobalStrings_missing LitMap (cons (template_literal_113) ((cons (template_literal_113) ((@nil string))))) )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.undef_full numbuf 32 )
  **  (store_stringLit tpl template_literal_113 )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= n) ” 
  &&  “ (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) ((j + 1 )))) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum < INT_MAX) ” 
  &&  “ (0 <= (Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0)) ” 
  &&  “ ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) < INT_MAX) ” 
  &&  “ (0 <= numlen) ” 
  &&  “ (numlen < INT_MAX) ” 
  &&  “ (0 <= outlen) ” 
  &&  “ (outlen < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ (0 <= t) ” 
  &&  “ (t < INT_MAX) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ ((Zlength (output_ptrs_2)) = i) ”
  &&  (odd_count_rows_heap_113 output_ptrs_2 output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
).

Definition odd_count_entail_wit_5 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (cur: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (tpl: Z) (t: Z) (k: Z) (outlen: Z) (numlen: Z) (ch: Z) (sum: Z) (j: Z) (n: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (j >= n)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (0 <= i)) (PreH5 : (i < lst_size_pre)) (PreH6 : (rows_well_formed_113 rows lst_size_pre )) (PreH7 : (problem_113_pre_z rows )) (PreH8 : forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p_3) (rows)))))))) + 1 ) < 32))) (PreH9 : forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_4) (rows)))))) < INT_MAX))) (PreH10 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH11 : (0 <= j)) (PreH12 : (j <= n)) (PreH13 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH14 : (0 <= sum)) (PreH15 : (sum < INT_MAX)) (PreH16 : (0 <= ch)) (PreH17 : (ch < INT_MAX)) (PreH18 : (0 <= numlen)) (PreH19 : (numlen < INT_MAX)) (PreH20 : (0 <= outlen)) (PreH21 : (outlen < INT_MAX)) (PreH22 : (0 <= k)) (PreH23 : (k < INT_MAX)) (PreH24 : (0 <= t)) (PreH25 : (t < INT_MAX)) (PreH26 : (tpl = (LitMap (template_literal_113)))) (PreH27 : (odd_count_state_113 rows i output_rows_2 )) (PreH28 : ((Zlength (output_ptrs_2)) = i)) ,
  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur rows )
  **  (store_string cur (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs_2 )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.undef_full numbuf 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum < INT_MAX) ” 
  &&  “ (((Zlength ((decimal_digits_113 (sum)))) + 1 ) < 32) ” 
  &&  “ ((Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))) < INT_MAX) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch < INT_MAX) ” 
  &&  “ (0 <= numlen) ” 
  &&  “ (numlen < INT_MAX) ” 
  &&  “ (0 <= outlen) ” 
  &&  “ (outlen < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ (0 <= t) ” 
  &&  “ (t < INT_MAX) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ” 
  &&  “ ((row_at_113 (i) (rows)) = (c_string ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) ) ” 
  &&  “ ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX) ”
  &&  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur rows )
  **  (store_string cur (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
) \/
(
forall (lst_size_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (tpl: Z) (t: Z) (k: Z) (outlen: Z) (numlen: Z) (ch: Z) (sum: Z) (j: Z) (n: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH2 : (j >= n)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (0 <= i)) (PreH6 : (i < lst_size_pre)) (PreH7 : (rows_well_formed_113 rows lst_size_pre )) (PreH8 : (problem_113_pre_z rows )) (PreH9 : forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p_3) (rows)))))))) + 1 ) < 32))) (PreH10 : forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_4) (rows)))))) < INT_MAX))) (PreH11 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH12 : (0 <= j)) (PreH13 : (j <= n)) (PreH14 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH15 : (0 <= sum)) (PreH16 : (sum < INT_MAX)) (PreH17 : (0 <= ch)) (PreH18 : (ch < INT_MAX)) (PreH19 : (0 <= numlen)) (PreH20 : (numlen < INT_MAX)) (PreH21 : (0 <= outlen)) (PreH22 : (outlen < INT_MAX)) (PreH23 : (0 <= k)) (PreH24 : (k < INT_MAX)) (PreH25 : (0 <= t)) (PreH26 : (t < INT_MAX)) (PreH27 : (tpl = (LitMap (template_literal_113)))) (PreH28 : (odd_count_state_113 rows i output_rows_2 )) (PreH29 : ((Zlength (output_ptrs_2)) = i)) ,
  (GlobalStrings_missing LitMap (cons (template_literal_113) ((cons (template_literal_113) ((@nil string))))) )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.undef_full numbuf 32 )
  **  (store_stringLit tpl template_literal_113 )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum < INT_MAX) ” 
  &&  “ (((Zlength ((decimal_digits_113 (sum)))) + 1 ) < 32) ” 
  &&  “ ((Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))) < INT_MAX) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch < INT_MAX) ” 
  &&  “ (0 <= numlen) ” 
  &&  “ (numlen < INT_MAX) ” 
  &&  “ (0 <= outlen) ” 
  &&  “ (outlen < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ (0 <= t) ” 
  &&  “ (t < INT_MAX) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ ((Zlength (output_ptrs_2)) = i) ” 
  &&  “ ((row_at_113 (i) (rows)) = (c_string ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) ) ” 
  &&  “ ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX) ”
  &&  (odd_count_rows_heap_113 output_ptrs_2 output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
).

Definition odd_count_entail_wit_6 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (out: Z) (data: Z) (i: Z) (n: Z) (sum: Z) (ch: Z) (numlen: Z) (outlen: Z) (k: Z) (t: Z) (tpl: Z) (cur: Z) (numbuf: Z) (retval: Z) (PreH1 : (retval = (Zlength ((decimal_digits_113 (sum)))))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (0 <= i)) (PreH6 : (i < lst_size_pre)) (PreH7 : (rows_well_formed_113 rows lst_size_pre )) (PreH8 : (problem_113_pre_z rows )) (PreH9 : forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p_3) (rows)))))))) + 1 ) < 32))) (PreH10 : forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_4) (rows)))))) < INT_MAX))) (PreH11 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH12 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH13 : (0 <= sum)) (PreH14 : (sum < INT_MAX)) (PreH15 : (((Zlength ((decimal_digits_113 (sum)))) + 1 ) < 32)) (PreH16 : ((Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) (PreH17 : (0 <= ch)) (PreH18 : (ch < INT_MAX)) (PreH19 : (0 <= numlen)) (PreH20 : (numlen < INT_MAX)) (PreH21 : (0 <= outlen)) (PreH22 : (outlen < INT_MAX)) (PreH23 : (0 <= k)) (PreH24 : (k < INT_MAX)) (PreH25 : (0 <= t)) (PreH26 : (t < INT_MAX)) (PreH27 : (tpl = (LitMap (template_literal_113)))) (PreH28 : (odd_count_state_113 rows i output_rows_2 )) (PreH29 : ((Zlength (output_ptrs_2)) = i)) (PreH30 : ((row_at_113 (i) (rows)) = (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH31 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH32 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  (CharArray.full numbuf retval (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full cur ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur rows )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs_2 )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum < INT_MAX) ” 
  &&  “ (retval = (Zlength ((decimal_digits_113 (sum))))) ” 
  &&  “ (1 <= retval) ” 
  &&  “ ((retval + 1 ) < 32) ” 
  &&  “ ((Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))) < INT_MAX) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch < INT_MAX) ” 
  &&  “ (0 <= outlen) ” 
  &&  “ (outlen < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ (0 <= t) ” 
  &&  “ (t < INT_MAX) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ” 
  &&  “ ((row_at_113 (i) (rows)) = (c_string ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) ) ” 
  &&  “ ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX) ”
  &&  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur rows )
  **  (store_string cur (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.full numbuf retval (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
) \/
(
forall (lst_size_pre: Z) (rows: (@list (@list Z))) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (out: Z) (data: Z) (i: Z) (n: Z) (sum: Z) (ch: Z) (numlen: Z) (outlen: Z) (k: Z) (t: Z) (tpl: Z) (retval: Z) (PreH1 : (retval = (Zlength ((decimal_digits_113 (sum)))))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (0 <= i)) (PreH6 : (i < lst_size_pre)) (PreH7 : (rows_well_formed_113 rows lst_size_pre )) (PreH8 : (problem_113_pre_z rows )) (PreH9 : forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p_3) (rows)))))))) + 1 ) < 32))) (PreH10 : forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_4) (rows)))))) < INT_MAX))) (PreH11 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH12 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH13 : (0 <= sum)) (PreH14 : (sum < INT_MAX)) (PreH15 : (((Zlength ((decimal_digits_113 (sum)))) + 1 ) < 32)) (PreH16 : ((Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) (PreH17 : (0 <= ch)) (PreH18 : (ch < INT_MAX)) (PreH19 : (0 <= numlen)) (PreH20 : (numlen < INT_MAX)) (PreH21 : (0 <= outlen)) (PreH22 : (outlen < INT_MAX)) (PreH23 : (0 <= k)) (PreH24 : (k < INT_MAX)) (PreH25 : (0 <= t)) (PreH26 : (t < INT_MAX)) (PreH27 : (tpl = (LitMap (template_literal_113)))) (PreH28 : (odd_count_state_113 rows i output_rows_2 )) (PreH29 : ((Zlength (output_ptrs_2)) = i)) (PreH30 : ((row_at_113 (i) (rows)) = (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH31 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH32 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  (GlobalStrings_missing LitMap (cons (template_literal_113) ((cons (template_literal_113) ((@nil string))))) )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (store_stringLit tpl template_literal_113 )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum < INT_MAX) ” 
  &&  “ (retval = (Zlength ((decimal_digits_113 (sum))))) ” 
  &&  “ (1 <= retval) ” 
  &&  “ ((retval + 1 ) < 32) ” 
  &&  “ ((Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))) < INT_MAX) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch < INT_MAX) ” 
  &&  “ (0 <= outlen) ” 
  &&  “ (outlen < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ (0 <= t) ” 
  &&  “ (t < INT_MAX) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ ((Zlength (output_ptrs_2)) = i) ” 
  &&  “ ((row_at_113 (i) (rows)) = (c_string ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) ) ” 
  &&  “ ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX) ”
  &&  (odd_count_rows_heap_113 output_ptrs_2 output_rows )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
).

Definition odd_count_entail_wit_7 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (out: Z) (data: Z) (i: Z) (n: Z) (sum: Z) (numlen: Z) (ch: Z) (outlen: Z) (k: Z) (t: Z) (tpl: Z) (cur: Z) (numbuf: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (0 <= i)) (PreH4 : (i < lst_size_pre)) (PreH5 : (rows_well_formed_113 rows lst_size_pre )) (PreH6 : (problem_113_pre_z rows )) (PreH7 : forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p_3) (rows)))))))) + 1 ) < 32))) (PreH8 : forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_4) (rows)))))) < INT_MAX))) (PreH9 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH10 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH11 : (0 <= sum)) (PreH12 : (sum < INT_MAX)) (PreH13 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH14 : (1 <= numlen)) (PreH15 : ((numlen + 1 ) < 32)) (PreH16 : ((Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) (PreH17 : (0 <= ch)) (PreH18 : (ch < INT_MAX)) (PreH19 : (0 <= outlen)) (PreH20 : (outlen < INT_MAX)) (PreH21 : (0 <= k)) (PreH22 : (k < INT_MAX)) (PreH23 : (0 <= t)) (PreH24 : (t < INT_MAX)) (PreH25 : (tpl = (LitMap (template_literal_113)))) (PreH26 : (odd_count_state_113 rows i output_rows_2 )) (PreH27 : ((Zlength (output_ptrs_2)) = i)) (PreH28 : ((row_at_113 (i) (rows)) = (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH29 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH30 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur rows )
  **  (store_string cur (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs_2 )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum < INT_MAX) ” 
  &&  “ (numlen = (Zlength ((decimal_digits_113 (sum))))) ” 
  &&  “ (1 <= numlen) ” 
  &&  “ ((numlen + 1 ) < 32) ” 
  &&  “ ((56 + (4 * (numlen - 1 ) ) ) = (56 + (4 * (numlen - 1 ) ) )) ” 
  &&  “ (0 < ((56 + (4 * (numlen - 1 ) ) ) + 1 )) ” 
  &&  “ (((56 + (4 * (numlen - 1 ) ) ) + 1 ) < INT_MAX) ” 
  &&  “ (((56 + (4 * (numlen - 1 ) ) ) + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ (0 <= t) ” 
  &&  “ (t < INT_MAX) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ” 
  &&  “ ((row_at_113 (i) (rows)) = (c_string ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) ) ” 
  &&  “ ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX) ”
  &&  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur rows )
  **  (store_string cur (row_payload_z_113 ((row_at_113 (i) (rows)))) )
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
) \/
(
forall (lst_size_pre: Z) (rows: (@list (@list Z))) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (out: Z) (data: Z) (i: Z) (n: Z) (sum: Z) (numlen: Z) (ch: Z) (outlen: Z) (k: Z) (t: Z) (tpl: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (0 <= i)) (PreH5 : (i < lst_size_pre)) (PreH6 : (rows_well_formed_113 rows lst_size_pre )) (PreH7 : (problem_113_pre_z rows )) (PreH8 : forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p_3) (rows)))))))) + 1 ) < 32))) (PreH9 : forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_4) (rows)))))) < INT_MAX))) (PreH10 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH11 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH12 : (0 <= sum)) (PreH13 : (sum < INT_MAX)) (PreH14 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH15 : (1 <= numlen)) (PreH16 : ((numlen + 1 ) < 32)) (PreH17 : ((Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) (PreH18 : (0 <= ch)) (PreH19 : (ch < INT_MAX)) (PreH20 : (0 <= outlen)) (PreH21 : (outlen < INT_MAX)) (PreH22 : (0 <= k)) (PreH23 : (k < INT_MAX)) (PreH24 : (0 <= t)) (PreH25 : (t < INT_MAX)) (PreH26 : (tpl = (LitMap (template_literal_113)))) (PreH27 : (odd_count_state_113 rows i output_rows_2 )) (PreH28 : ((Zlength (output_ptrs_2)) = i)) (PreH29 : ((row_at_113 (i) (rows)) = (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH30 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH31 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  (GlobalStrings_missing LitMap (cons (template_literal_113) ((cons (template_literal_113) ((@nil string))))) )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (store_stringLit tpl template_literal_113 )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum < INT_MAX) ” 
  &&  “ (numlen = (Zlength ((decimal_digits_113 (sum))))) ” 
  &&  “ (1 <= numlen) ” 
  &&  “ ((numlen + 1 ) < 32) ” 
  &&  “ (0 < ((56 + (4 * (numlen - 1 ) ) ) + 1 )) ” 
  &&  “ (((56 + (4 * (numlen - 1 ) ) ) + 1 ) < INT_MAX) ” 
  &&  “ (((56 + (4 * (numlen - 1 ) ) ) + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ (0 <= t) ” 
  &&  “ (t < INT_MAX) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ ((Zlength (output_ptrs_2)) = i) ” 
  &&  “ ((row_at_113 (i) (rows)) = (c_string ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) ) ” 
  &&  “ ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX) ”
  &&  (odd_count_rows_heap_113 output_ptrs_2 output_rows )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
).

Definition odd_count_entail_wit_8 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (out: Z) (data: Z) (i: Z) (n: Z) (sum: Z) (numlen: Z) (outlen: Z) (ch: Z) (k: Z) (t: Z) (tpl: Z) (cur: Z) (numbuf: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (0 <= 1)) (PreH4 : (0 <= numlen)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= i)) (PreH8 : (i < lst_size_pre)) (PreH9 : (rows_well_formed_113 rows lst_size_pre )) (PreH10 : (problem_113_pre_z rows )) (PreH11 : forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p_3) (rows)))))))) + 1 ) < 32))) (PreH12 : forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_4) (rows)))))) < INT_MAX))) (PreH13 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH14 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH15 : (0 <= sum)) (PreH16 : (sum < INT_MAX)) (PreH17 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH18 : (1 <= numlen)) (PreH19 : ((numlen + 1 ) < 32)) (PreH20 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH21 : (0 < (outlen + 1 ))) (PreH22 : ((outlen + 1 ) < INT_MAX)) (PreH23 : ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))))) (PreH24 : (0 <= ch)) (PreH25 : (ch < INT_MAX)) (PreH26 : (0 <= k)) (PreH27 : (k < INT_MAX)) (PreH28 : (0 <= t)) (PreH29 : (t < INT_MAX)) (PreH30 : (tpl = (LitMap (template_literal_113)))) (PreH31 : (odd_count_state_113 rows i output_rows_2 )) (PreH32 : ((Zlength (output_ptrs_2)) = i)) (PreH33 : ((row_at_113 (i) (rows)) = (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH34 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH35 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  (CharArray.undef_full retval (outlen + 1 ) )
  **  (CharArray.full cur ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur rows )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs_2 )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z)))  (written_prefix: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum < INT_MAX) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch < INT_MAX) ” 
  &&  “ (numlen = (Zlength ((decimal_digits_113 (sum))))) ” 
  &&  “ (1 <= numlen) ” 
  &&  “ ((numlen + 1 ) < 32) ” 
  &&  “ (all_ascii (decimal_digits_113 (sum)) ) ” 
  &&  “ (outlen = (56 + (4 * (numlen - 1 ) ) )) ” 
  &&  “ ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (0 <= (outlen + 1 )) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 56) ” 
  &&  “ (template_len_113 = 56) ” 
  &&  “ ((StringLength (template_literal_113)) = 56) ” 
  &&  “ (template_fill_state_113 0 (decimal_digits_113 (sum)) 0 written_prefix ) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ”
  &&  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur rows )
  **  (store_string cur (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full retval 0 written_prefix )
  **  (CharArray.undef_full (retval + (0 * sizeof(CHAR) ) ) ((outlen + 1 ) - 0 ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
) \/
(
forall (lst_size_pre: Z) (rows: (@list (@list Z))) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (out: Z) (data: Z) (i: Z) (n: Z) (sum: Z) (numlen: Z) (outlen: Z) (ch: Z) (k: Z) (t: Z) (tpl: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (0 <= 1)) (PreH4 : (0 <= numlen)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= i)) (PreH8 : (i < lst_size_pre)) (PreH9 : (rows_well_formed_113 rows lst_size_pre )) (PreH10 : (problem_113_pre_z rows )) (PreH11 : forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p_3) (rows)))))))) + 1 ) < 32))) (PreH12 : forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_4) (rows)))))) < INT_MAX))) (PreH13 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH14 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH15 : (0 <= sum)) (PreH16 : (sum < INT_MAX)) (PreH17 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH18 : (1 <= numlen)) (PreH19 : ((numlen + 1 ) < 32)) (PreH20 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH21 : (0 < (outlen + 1 ))) (PreH22 : ((outlen + 1 ) < INT_MAX)) (PreH23 : ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))))) (PreH24 : (0 <= ch)) (PreH25 : (ch < INT_MAX)) (PreH26 : (0 <= k)) (PreH27 : (k < INT_MAX)) (PreH28 : (0 <= t)) (PreH29 : (t < INT_MAX)) (PreH30 : (tpl = (LitMap (template_literal_113)))) (PreH31 : (odd_count_state_113 rows i output_rows_2 )) (PreH32 : ((Zlength (output_ptrs_2)) = i)) (PreH33 : ((row_at_113 (i) (rows)) = (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH34 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH35 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  (GlobalStrings_missing LitMap (cons (template_literal_113) ((cons (template_literal_113) ((@nil string))))) )
  **  (CharArray.undef_full retval (outlen + 1 ) )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (store_stringLit tpl template_literal_113 )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum < INT_MAX) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch < INT_MAX) ” 
  &&  “ (numlen = (Zlength ((decimal_digits_113 (sum))))) ” 
  &&  “ (1 <= numlen) ” 
  &&  “ ((numlen + 1 ) < 32) ” 
  &&  “ (all_ascii (decimal_digits_113 (sum)) ) ” 
  &&  “ (outlen = (56 + (4 * (numlen - 1 ) ) )) ” 
  &&  “ ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (0 <= (outlen + 1 )) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 56) ” 
  &&  “ (template_len_113 = 56) ” 
  &&  “ ((StringLength (template_literal_113)) = 56) ” 
  &&  “ (template_fill_state_113 0 (decimal_digits_113 (sum)) 0 (@nil Z) ) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ ((Zlength (output_ptrs_2)) = i) ”
  &&  (odd_count_rows_heap_113 output_ptrs_2 output_rows )
  **  (CharArray.undef_full (retval + (0 * sizeof(CHAR) ) ) ((outlen + 1 ) - 0 ) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
).

Definition odd_count_entail_wit_9 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (row_out: Z) (numbuf: Z) (cur: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (tpl: Z) (written_prefix_2: (@list Z)) (t: Z) (k: Z) (outlen: Z) (numlen: Z) (ch: Z) (sum: Z) (n: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth t (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0) = 105)) (PreH2 : (t < 56)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (0 <= i)) (PreH6 : (i < lst_size_pre)) (PreH7 : (rows_well_formed_113 rows lst_size_pre )) (PreH8 : (problem_113_pre_z rows )) (PreH9 : forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p_3) (rows)))))))) + 1 ) < 32))) (PreH10 : forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_4) (rows)))))) < INT_MAX))) (PreH11 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH12 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH13 : (0 <= sum)) (PreH14 : (sum < INT_MAX)) (PreH15 : (0 <= ch)) (PreH16 : (ch < INT_MAX)) (PreH17 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH18 : (1 <= numlen)) (PreH19 : ((numlen + 1 ) < 32)) (PreH20 : (all_ascii (decimal_digits_113 (sum)) )) (PreH21 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH22 : ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))))) (PreH23 : (k <= (outlen + 1 ))) (PreH24 : (0 <= t)) (PreH25 : (t <= 56)) (PreH26 : (template_len_113 = 56)) (PreH27 : ((StringLength (template_literal_113)) = 56)) (PreH28 : (template_fill_state_113 t (decimal_digits_113 (sum)) k written_prefix_2 )) (PreH29 : (tpl = (LitMap (template_literal_113)))) (PreH30 : (odd_count_state_113 rows i output_rows_2 )) (PreH31 : ((Zlength (output_ptrs_2)) = i)) ,
  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur rows )
  **  (store_string cur (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs_2 )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full row_out k written_prefix_2 )
  **  (CharArray.undef_full (row_out + (k * sizeof(CHAR) ) ) ((outlen + 1 ) - k ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z)))  (written_prefix: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum < INT_MAX) ” 
  &&  “ ((Znth t (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0) = 105) ” 
  &&  “ (numlen = (Zlength ((decimal_digits_113 (sum))))) ” 
  &&  “ (1 <= numlen) ” 
  &&  “ ((numlen + 1 ) < 32) ” 
  &&  “ (all_ascii (decimal_digits_113 (sum)) ) ” 
  &&  “ (outlen = (56 + (4 * (numlen - 1 ) ) )) ” 
  &&  “ ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (k <= (outlen + 1 )) ” 
  &&  “ ((k + numlen ) <= (outlen + 1 )) ” 
  &&  “ (0 <= t) ” 
  &&  “ (t < 56) ” 
  &&  “ (template_len_113 = 56) ” 
  &&  “ ((StringLength (template_literal_113)) = 56) ” 
  &&  “ (template_fill_state_113 t (decimal_digits_113 (sum)) k written_prefix ) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ”
  &&  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur rows )
  **  (store_string cur (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full row_out k written_prefix )
  **  (CharArray.undef_full (row_out + (k * sizeof(CHAR) ) ) numlen )
  **  (CharArray.undef_full (row_out + ((k + numlen ) * sizeof(CHAR) ) ) (((outlen + 1 ) - k ) - numlen ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
) \/
(
forall (lst_size_pre: Z) (rows: (@list (@list Z))) (row_out: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (tpl: Z) (written_prefix_2: (@list Z)) (t: Z) (k: Z) (outlen: Z) (numlen: Z) (ch: Z) (sum: Z) (n: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH2 : ((Znth t (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0) = 105)) (PreH3 : (t < 56)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (0 <= i)) (PreH7 : (i < lst_size_pre)) (PreH8 : (rows_well_formed_113 rows lst_size_pre )) (PreH9 : (problem_113_pre_z rows )) (PreH10 : forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p_3) (rows)))))))) + 1 ) < 32))) (PreH11 : forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_4) (rows)))))) < INT_MAX))) (PreH12 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH13 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH14 : (0 <= sum)) (PreH15 : (sum < INT_MAX)) (PreH16 : (0 <= ch)) (PreH17 : (ch < INT_MAX)) (PreH18 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH19 : (1 <= numlen)) (PreH20 : ((numlen + 1 ) < 32)) (PreH21 : (all_ascii (decimal_digits_113 (sum)) )) (PreH22 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH23 : ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))))) (PreH24 : (k <= (outlen + 1 ))) (PreH25 : (0 <= t)) (PreH26 : (t <= 56)) (PreH27 : (template_len_113 = 56)) (PreH28 : ((StringLength (template_literal_113)) = 56)) (PreH29 : (template_fill_state_113 t (decimal_digits_113 (sum)) k written_prefix_2 )) (PreH30 : (tpl = (LitMap (template_literal_113)))) (PreH31 : (odd_count_state_113 rows i output_rows_2 )) (PreH32 : ((Zlength (output_ptrs_2)) = i)) ,
  (GlobalStrings_missing LitMap (cons (template_literal_113) ((cons (template_literal_113) ((@nil string))))) )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.undef_full (row_out + (k * sizeof(CHAR) ) ) ((outlen + 1 ) - k ) )
  **  (store_stringLit tpl template_literal_113 )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum < INT_MAX) ” 
  &&  “ ((Znth t (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0) = 105) ” 
  &&  “ (numlen = (Zlength ((decimal_digits_113 (sum))))) ” 
  &&  “ (1 <= numlen) ” 
  &&  “ ((numlen + 1 ) < 32) ” 
  &&  “ (all_ascii (decimal_digits_113 (sum)) ) ” 
  &&  “ (outlen = (56 + (4 * (numlen - 1 ) ) )) ” 
  &&  “ ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (k <= (outlen + 1 )) ” 
  &&  “ ((k + numlen ) <= (outlen + 1 )) ” 
  &&  “ (0 <= t) ” 
  &&  “ (t < 56) ” 
  &&  “ (template_len_113 = 56) ” 
  &&  “ ((StringLength (template_literal_113)) = 56) ” 
  &&  “ (template_fill_state_113 t (decimal_digits_113 (sum)) k written_prefix_2 ) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ ((Zlength (output_ptrs_2)) = i) ”
  &&  (odd_count_rows_heap_113 output_ptrs_2 output_rows )
  **  (CharArray.undef_full (row_out + (k * sizeof(CHAR) ) ) numlen )
  **  (CharArray.undef_full (row_out + ((k + numlen ) * sizeof(CHAR) ) ) (((outlen + 1 ) - k ) - numlen ) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
).

Definition odd_count_entail_wit_10 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (row_out: Z) (numbuf: Z) (cur: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (tpl: Z) (written_prefix_2: (@list Z)) (t: Z) (k: Z) (outlen: Z) (numlen: Z) (ch: Z) (sum: Z) (n: Z) (i: Z) (data: Z) (out: Z) (PreH1 : ((Znth t (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0) <> 105)) (PreH2 : (t < 56)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (0 <= i)) (PreH6 : (i < lst_size_pre)) (PreH7 : (rows_well_formed_113 rows lst_size_pre )) (PreH8 : (problem_113_pre_z rows )) (PreH9 : forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p_3) (rows)))))))) + 1 ) < 32))) (PreH10 : forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_4) (rows)))))) < INT_MAX))) (PreH11 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH12 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH13 : (0 <= sum)) (PreH14 : (sum < INT_MAX)) (PreH15 : (0 <= ch)) (PreH16 : (ch < INT_MAX)) (PreH17 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH18 : (1 <= numlen)) (PreH19 : ((numlen + 1 ) < 32)) (PreH20 : (all_ascii (decimal_digits_113 (sum)) )) (PreH21 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH22 : ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))))) (PreH23 : (k <= (outlen + 1 ))) (PreH24 : (0 <= t)) (PreH25 : (t <= 56)) (PreH26 : (template_len_113 = 56)) (PreH27 : ((StringLength (template_literal_113)) = 56)) (PreH28 : (template_fill_state_113 t (decimal_digits_113 (sum)) k written_prefix_2 )) (PreH29 : (tpl = (LitMap (template_literal_113)))) (PreH30 : (odd_count_state_113 rows i output_rows_2 )) (PreH31 : ((Zlength (output_ptrs_2)) = i)) ,
  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur rows )
  **  (store_string cur (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs_2 )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full row_out k written_prefix_2 )
  **  (CharArray.undef_full (row_out + (k * sizeof(CHAR) ) ) ((outlen + 1 ) - k ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z)))  (written_prefix: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum < INT_MAX) ” 
  &&  “ ((Znth t (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0) <> 105) ” 
  &&  “ (0 <= (Znth t (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0)) ” 
  &&  “ ((Znth t (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0) <= 127) ” 
  &&  “ (numlen = (Zlength ((decimal_digits_113 (sum))))) ” 
  &&  “ (1 <= numlen) ” 
  &&  “ ((numlen + 1 ) < 32) ” 
  &&  “ (all_ascii (decimal_digits_113 (sum)) ) ” 
  &&  “ (outlen = (56 + (4 * (numlen - 1 ) ) )) ” 
  &&  “ ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (k <= (outlen + 1 )) ” 
  &&  “ ((k + 1 ) <= (outlen + 1 )) ” 
  &&  “ (0 <= t) ” 
  &&  “ (t < 56) ” 
  &&  “ (template_len_113 = 56) ” 
  &&  “ ((StringLength (template_literal_113)) = 56) ” 
  &&  “ (template_fill_state_113 t (decimal_digits_113 (sum)) k written_prefix ) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ”
  &&  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur rows )
  **  (store_string cur (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full row_out k written_prefix )
  **  (CharArray.undef_seg row_out k (k + 1 ) )
  **  (CharArray.undef_full (row_out + ((k + 1 ) * sizeof(CHAR) ) ) (((outlen + 1 ) - k ) - 1 ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
) \/
(
forall (lst_size_pre: Z) (rows: (@list (@list Z))) (row_out: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (tpl: Z) (written_prefix_2: (@list Z)) (t: Z) (k: Z) (outlen: Z) (numlen: Z) (ch: Z) (sum: Z) (n: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH2 : ((Znth t (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0) <> 105)) (PreH3 : (t < 56)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (0 <= i)) (PreH7 : (i < lst_size_pre)) (PreH8 : (rows_well_formed_113 rows lst_size_pre )) (PreH9 : (problem_113_pre_z rows )) (PreH10 : forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p_3) (rows)))))))) + 1 ) < 32))) (PreH11 : forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_4) (rows)))))) < INT_MAX))) (PreH12 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH13 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH14 : (0 <= sum)) (PreH15 : (sum < INT_MAX)) (PreH16 : (0 <= ch)) (PreH17 : (ch < INT_MAX)) (PreH18 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH19 : (1 <= numlen)) (PreH20 : ((numlen + 1 ) < 32)) (PreH21 : (all_ascii (decimal_digits_113 (sum)) )) (PreH22 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH23 : ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))))) (PreH24 : (k <= (outlen + 1 ))) (PreH25 : (0 <= t)) (PreH26 : (t <= 56)) (PreH27 : (template_len_113 = 56)) (PreH28 : ((StringLength (template_literal_113)) = 56)) (PreH29 : (template_fill_state_113 t (decimal_digits_113 (sum)) k written_prefix_2 )) (PreH30 : (tpl = (LitMap (template_literal_113)))) (PreH31 : (odd_count_state_113 rows i output_rows_2 )) (PreH32 : ((Zlength (output_ptrs_2)) = i)) ,
  (GlobalStrings_missing LitMap (cons (template_literal_113) ((cons (template_literal_113) ((@nil string))))) )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.undef_full (row_out + (k * sizeof(CHAR) ) ) ((outlen + 1 ) - k ) )
  **  (store_stringLit tpl template_literal_113 )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum < INT_MAX) ” 
  &&  “ ((Znth t (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0) <> 105) ” 
  &&  “ (0 <= (Znth t (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0)) ” 
  &&  “ ((Znth t (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0) <= 127) ” 
  &&  “ (numlen = (Zlength ((decimal_digits_113 (sum))))) ” 
  &&  “ (1 <= numlen) ” 
  &&  “ ((numlen + 1 ) < 32) ” 
  &&  “ (all_ascii (decimal_digits_113 (sum)) ) ” 
  &&  “ (outlen = (56 + (4 * (numlen - 1 ) ) )) ” 
  &&  “ ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (k <= (outlen + 1 )) ” 
  &&  “ ((k + 1 ) <= (outlen + 1 )) ” 
  &&  “ (0 <= t) ” 
  &&  “ (t < 56) ” 
  &&  “ (template_len_113 = 56) ” 
  &&  “ ((StringLength (template_literal_113)) = 56) ” 
  &&  “ (template_fill_state_113 t (decimal_digits_113 (sum)) k written_prefix_2 ) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ ((Zlength (output_ptrs_2)) = i) ”
  &&  (odd_count_rows_heap_113 output_ptrs_2 output_rows )
  **  (CharArray.undef_seg row_out k (k + 1 ) )
  **  (CharArray.undef_full (row_out + ((k + 1 ) * sizeof(CHAR) ) ) (((outlen + 1 ) - k ) - 1 ) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
).

Definition odd_count_entail_wit_11_1 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (written_prefix_2: (@list Z)) (out: Z) (data: Z) (i: Z) (n: Z) (sum: Z) (ch: Z) (numlen: Z) (outlen: Z) (k: Z) (t: Z) (tpl: Z) (cur: Z) (numbuf: Z) (row_out: Z) (retval: Z) (PreH1 : (retval = (row_out + (k * sizeof(CHAR) ) ))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (0 <= k)) (PreH4 : (0 <= 1)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= i)) (PreH8 : (i < lst_size_pre)) (PreH9 : (rows_well_formed_113 rows lst_size_pre )) (PreH10 : (problem_113_pre_z rows )) (PreH11 : forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p_3) (rows)))))))) + 1 ) < 32))) (PreH12 : forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_4) (rows)))))) < INT_MAX))) (PreH13 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH14 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH15 : (0 <= sum)) (PreH16 : (sum < INT_MAX)) (PreH17 : (ch = 105)) (PreH18 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH19 : (1 <= numlen)) (PreH20 : ((numlen + 1 ) < 32)) (PreH21 : (all_ascii (decimal_digits_113 (sum)) )) (PreH22 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH23 : ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))))) (PreH24 : (k <= (outlen + 1 ))) (PreH25 : ((k + numlen ) <= (outlen + 1 ))) (PreH26 : (0 <= t)) (PreH27 : (t < 56)) (PreH28 : (template_len_113 = 56)) (PreH29 : ((StringLength (template_literal_113)) = 56)) (PreH30 : (template_fill_state_113 t (decimal_digits_113 (sum)) k written_prefix_2 )) (PreH31 : (tpl = (LitMap (template_literal_113)))) (PreH32 : (odd_count_state_113 rows i output_rows_2 )) (PreH33 : ((Zlength (output_ptrs_2)) = i)) ,
  (CharArray.full (row_out + (k * sizeof(CHAR) ) ) numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full cur ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur rows )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs_2 )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full row_out k written_prefix_2 )
  **  (CharArray.undef_full (row_out + ((k + numlen ) * sizeof(CHAR) ) ) (((outlen + 1 ) - k ) - numlen ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z)))  (written_prefix: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum < INT_MAX) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch < INT_MAX) ” 
  &&  “ (numlen = (Zlength ((decimal_digits_113 (sum))))) ” 
  &&  “ (1 <= numlen) ” 
  &&  “ ((numlen + 1 ) < 32) ” 
  &&  “ (all_ascii (decimal_digits_113 (sum)) ) ” 
  &&  “ (outlen = (56 + (4 * (numlen - 1 ) ) )) ” 
  &&  “ ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ ((k + numlen ) <= (outlen + 1 )) ” 
  &&  “ (0 <= (t + 1 )) ” 
  &&  “ ((t + 1 ) <= 56) ” 
  &&  “ (template_len_113 = 56) ” 
  &&  “ ((StringLength (template_literal_113)) = 56) ” 
  &&  “ (template_fill_state_113 (t + 1 ) (decimal_digits_113 (sum)) (k + numlen ) written_prefix ) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ”
  &&  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur rows )
  **  (store_string cur (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full row_out (k + numlen ) written_prefix )
  **  (CharArray.undef_full (row_out + ((k + numlen ) * sizeof(CHAR) ) ) ((outlen + 1 ) - (k + numlen ) ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
) \/
(
forall (lst_size_pre: Z) (rows: (@list (@list Z))) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (written_prefix_2: (@list Z)) (out: Z) (data: Z) (i: Z) (n: Z) (sum: Z) (ch: Z) (numlen: Z) (outlen: Z) (k: Z) (t: Z) (tpl: Z) (row_out: Z) (retval: Z) (PreH1 : (0 <= numlen)) (PreH2 : (retval = (row_out + (k * sizeof(CHAR) ) ))) (PreH3 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH4 : (0 <= k)) (PreH5 : (0 <= 1)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= i)) (PreH9 : (i < lst_size_pre)) (PreH10 : (rows_well_formed_113 rows lst_size_pre )) (PreH11 : (problem_113_pre_z rows )) (PreH12 : forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p_3) (rows)))))))) + 1 ) < 32))) (PreH13 : forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_4) (rows)))))) < INT_MAX))) (PreH14 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH15 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH16 : (0 <= sum)) (PreH17 : (sum < INT_MAX)) (PreH18 : (ch = 105)) (PreH19 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH20 : (1 <= numlen)) (PreH21 : ((numlen + 1 ) < 32)) (PreH22 : (all_ascii (decimal_digits_113 (sum)) )) (PreH23 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH24 : ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))))) (PreH25 : (k <= (outlen + 1 ))) (PreH26 : ((k + numlen ) <= (outlen + 1 ))) (PreH27 : (0 <= t)) (PreH28 : (t < 56)) (PreH29 : (template_len_113 = 56)) (PreH30 : ((StringLength (template_literal_113)) = 56)) (PreH31 : (template_fill_state_113 t (decimal_digits_113 (sum)) k written_prefix_2 )) (PreH32 : (tpl = (LitMap (template_literal_113)))) (PreH33 : (odd_count_state_113 rows i output_rows_2 )) (PreH34 : ((Zlength (output_ptrs_2)) = i)) ,
  (GlobalStrings_missing LitMap (cons (template_literal_113) ((cons (template_literal_113) ((@nil string))))) )
  **  (CharArray.full (row_out + (k * sizeof(CHAR) ) ) numlen (decimal_digits_113 (sum)) )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.full row_out k written_prefix_2 )
  **  (CharArray.undef_full (row_out + ((k + numlen ) * sizeof(CHAR) ) ) (((outlen + 1 ) - k ) - numlen ) )
  **  (store_stringLit tpl template_literal_113 )
|--
  EX (output_rows: (@list (@list Z)))  (written_prefix: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum < INT_MAX) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch < INT_MAX) ” 
  &&  “ (numlen = (Zlength ((decimal_digits_113 (sum))))) ” 
  &&  “ (1 <= numlen) ” 
  &&  “ ((numlen + 1 ) < 32) ” 
  &&  “ (all_ascii (decimal_digits_113 (sum)) ) ” 
  &&  “ (outlen = (56 + (4 * (numlen - 1 ) ) )) ” 
  &&  “ ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ ((k + numlen ) <= (outlen + 1 )) ” 
  &&  “ (0 <= (t + 1 )) ” 
  &&  “ ((t + 1 ) <= 56) ” 
  &&  “ (template_len_113 = 56) ” 
  &&  “ ((StringLength (template_literal_113)) = 56) ” 
  &&  “ (template_fill_state_113 (t + 1 ) (decimal_digits_113 (sum)) (k + numlen ) written_prefix ) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ ((Zlength (output_ptrs_2)) = i) ”
  &&  (odd_count_rows_heap_113 output_ptrs_2 output_rows )
  **  (CharArray.full row_out (k + numlen ) written_prefix )
  **  (CharArray.undef_full (row_out + ((k + numlen ) * sizeof(CHAR) ) ) ((outlen + 1 ) - (k + numlen ) ) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
).

Definition odd_count_entail_wit_11_2 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (written_prefix_2: (@list Z)) (out: Z) (data: Z) (i: Z) (n: Z) (sum: Z) (ch: Z) (numlen: Z) (outlen: Z) (k: Z) (t: Z) (tpl: Z) (cur: Z) (numbuf: Z) (row_out: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH2 : (0 <= k)) (PreH3 : (0 <= 1)) (PreH4 : (0 <= numlen)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= i)) (PreH8 : (i < lst_size_pre)) (PreH9 : (rows_well_formed_113 rows lst_size_pre )) (PreH10 : (problem_113_pre_z rows )) (PreH11 : forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p_3) (rows)))))))) + 1 ) < 32))) (PreH12 : forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_4) (rows)))))) < INT_MAX))) (PreH13 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH14 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH15 : (0 <= sum)) (PreH16 : (sum < INT_MAX)) (PreH17 : (ch <> 105)) (PreH18 : (0 <= ch)) (PreH19 : (ch <= 127)) (PreH20 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH21 : (1 <= numlen)) (PreH22 : ((numlen + 1 ) < 32)) (PreH23 : (all_ascii (decimal_digits_113 (sum)) )) (PreH24 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH25 : ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))))) (PreH26 : (k <= (outlen + 1 ))) (PreH27 : ((k + 1 ) <= (outlen + 1 ))) (PreH28 : (0 <= t)) (PreH29 : (t < 56)) (PreH30 : (template_len_113 = 56)) (PreH31 : ((StringLength (template_literal_113)) = 56)) (PreH32 : (template_fill_state_113 t (decimal_digits_113 (sum)) k written_prefix_2 )) (PreH33 : (tpl = (LitMap (template_literal_113)))) (PreH34 : (odd_count_state_113 rows i output_rows_2 )) (PreH35 : ((Zlength (output_ptrs_2)) = i)) ,
  (CharArray.full row_out (k + 1 ) (app (written_prefix_2) ((cons (ch) ((@nil Z))))) )
  **  (CharArray.undef_seg row_out (k + 1 ) (k + 1 ) )
  **  (CharArray.full cur ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur rows )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs_2 )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.undef_full (row_out + ((k + 1 ) * sizeof(CHAR) ) ) (((outlen + 1 ) - k ) - 1 ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z)))  (written_prefix: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum < INT_MAX) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch < INT_MAX) ” 
  &&  “ (numlen = (Zlength ((decimal_digits_113 (sum))))) ” 
  &&  “ (1 <= numlen) ” 
  &&  “ ((numlen + 1 ) < 32) ” 
  &&  “ (all_ascii (decimal_digits_113 (sum)) ) ” 
  &&  “ (outlen = (56 + (4 * (numlen - 1 ) ) )) ” 
  &&  “ ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ ((k + 1 ) <= (outlen + 1 )) ” 
  &&  “ (0 <= (t + 1 )) ” 
  &&  “ ((t + 1 ) <= 56) ” 
  &&  “ (template_len_113 = 56) ” 
  &&  “ ((StringLength (template_literal_113)) = 56) ” 
  &&  “ (template_fill_state_113 (t + 1 ) (decimal_digits_113 (sum)) (k + 1 ) written_prefix ) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ”
  &&  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur rows )
  **  (store_string cur (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full row_out (k + 1 ) written_prefix )
  **  (CharArray.undef_full (row_out + ((k + 1 ) * sizeof(CHAR) ) ) ((outlen + 1 ) - (k + 1 ) ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
) \/
(
forall (lst_size_pre: Z) (rows: (@list (@list Z))) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (written_prefix_2: (@list Z)) (out: Z) (data: Z) (i: Z) (n: Z) (sum: Z) (ch: Z) (numlen: Z) (outlen: Z) (k: Z) (t: Z) (tpl: Z) (row_out: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH2 : (0 <= k)) (PreH3 : (0 <= 1)) (PreH4 : (0 <= numlen)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= i)) (PreH8 : (i < lst_size_pre)) (PreH9 : (rows_well_formed_113 rows lst_size_pre )) (PreH10 : (problem_113_pre_z rows )) (PreH11 : forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p_3) (rows)))))))) + 1 ) < 32))) (PreH12 : forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_4) (rows)))))) < INT_MAX))) (PreH13 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH14 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH15 : (0 <= sum)) (PreH16 : (sum < INT_MAX)) (PreH17 : (ch <> 105)) (PreH18 : (0 <= ch)) (PreH19 : (ch <= 127)) (PreH20 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH21 : (1 <= numlen)) (PreH22 : ((numlen + 1 ) < 32)) (PreH23 : (all_ascii (decimal_digits_113 (sum)) )) (PreH24 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH25 : ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))))) (PreH26 : (k <= (outlen + 1 ))) (PreH27 : ((k + 1 ) <= (outlen + 1 ))) (PreH28 : (0 <= t)) (PreH29 : (t < 56)) (PreH30 : (template_len_113 = 56)) (PreH31 : ((StringLength (template_literal_113)) = 56)) (PreH32 : (template_fill_state_113 t (decimal_digits_113 (sum)) k written_prefix_2 )) (PreH33 : (tpl = (LitMap (template_literal_113)))) (PreH34 : (odd_count_state_113 rows i output_rows_2 )) (PreH35 : ((Zlength (output_ptrs_2)) = i)) ,
  (GlobalStrings_missing LitMap (cons (template_literal_113) ((cons (template_literal_113) ((@nil string))))) )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.undef_full (row_out + ((k + 1 ) * sizeof(CHAR) ) ) (((outlen + 1 ) - k ) - 1 ) )
  **  (store_stringLit tpl template_literal_113 )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum < INT_MAX) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch < INT_MAX) ” 
  &&  “ (numlen = (Zlength ((decimal_digits_113 (sum))))) ” 
  &&  “ (1 <= numlen) ” 
  &&  “ ((numlen + 1 ) < 32) ” 
  &&  “ (all_ascii (decimal_digits_113 (sum)) ) ” 
  &&  “ (outlen = (56 + (4 * (numlen - 1 ) ) )) ” 
  &&  “ ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ ((k + 1 ) <= (outlen + 1 )) ” 
  &&  “ (0 <= (t + 1 )) ” 
  &&  “ ((t + 1 ) <= 56) ” 
  &&  “ (template_len_113 = 56) ” 
  &&  “ ((StringLength (template_literal_113)) = 56) ” 
  &&  “ (template_fill_state_113 (t + 1 ) (decimal_digits_113 (sum)) (k + 1 ) (app (written_prefix_2) ((cons (ch) ((@nil Z))))) ) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ ((Zlength (output_ptrs_2)) = i) ”
  &&  (odd_count_rows_heap_113 output_ptrs_2 output_rows )
  **  (CharArray.undef_full (row_out + ((k + 1 ) * sizeof(CHAR) ) ) ((outlen + 1 ) - (k + 1 ) ) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
).

Definition odd_count_entail_wit_12 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (row_out: Z) (numbuf: Z) (cur: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (tpl: Z) (written_prefix_2: (@list Z)) (t: Z) (k: Z) (outlen: Z) (numlen: Z) (ch: Z) (sum: Z) (n: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (t >= 56)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (0 <= i)) (PreH5 : (i < lst_size_pre)) (PreH6 : (rows_well_formed_113 rows lst_size_pre )) (PreH7 : (problem_113_pre_z rows )) (PreH8 : forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p_3) (rows)))))))) + 1 ) < 32))) (PreH9 : forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_4) (rows)))))) < INT_MAX))) (PreH10 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH11 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH12 : (0 <= sum)) (PreH13 : (sum < INT_MAX)) (PreH14 : (0 <= ch)) (PreH15 : (ch < INT_MAX)) (PreH16 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH17 : (1 <= numlen)) (PreH18 : ((numlen + 1 ) < 32)) (PreH19 : (all_ascii (decimal_digits_113 (sum)) )) (PreH20 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH21 : ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))))) (PreH22 : (k <= (outlen + 1 ))) (PreH23 : (0 <= t)) (PreH24 : (t <= 56)) (PreH25 : (template_len_113 = 56)) (PreH26 : ((StringLength (template_literal_113)) = 56)) (PreH27 : (template_fill_state_113 t (decimal_digits_113 (sum)) k written_prefix_2 )) (PreH28 : (tpl = (LitMap (template_literal_113)))) (PreH29 : (odd_count_state_113 rows i output_rows_2 )) (PreH30 : ((Zlength (output_ptrs_2)) = i)) ,
  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur rows )
  **  (store_string cur (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs_2 )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full row_out k written_prefix_2 )
  **  (CharArray.undef_full (row_out + (k * sizeof(CHAR) ) ) ((outlen + 1 ) - k ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z)))  (written_prefix: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum < INT_MAX) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch < INT_MAX) ” 
  &&  “ (numlen = (Zlength ((decimal_digits_113 (sum))))) ” 
  &&  “ (1 <= numlen) ” 
  &&  “ ((numlen + 1 ) < 32) ” 
  &&  “ (outlen = (56 + (4 * (numlen - 1 ) ) )) ” 
  &&  “ ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (template_fill_state_113 t (decimal_digits_113 (sum)) k written_prefix ) ” 
  &&  “ (t >= 56) ” 
  &&  “ (t <= template_len_113) ” 
  &&  “ ((app (written_prefix) ((cons (0) ((@nil Z))))) = (odd_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ ((k + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ”
  &&  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur rows )
  **  (store_string cur (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full row_out k written_prefix )
  **  (CharArray.undef_seg row_out k (k + 1 ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
) \/
(
forall (lst_size_pre: Z) (rows: (@list (@list Z))) (row_out: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (tpl: Z) (written_prefix_2: (@list Z)) (t: Z) (k: Z) (outlen: Z) (numlen: Z) (ch: Z) (sum: Z) (n: Z) (i: Z) (data: Z) (out: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH2 : (t >= 56)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (0 <= i)) (PreH6 : (i < lst_size_pre)) (PreH7 : (rows_well_formed_113 rows lst_size_pre )) (PreH8 : (problem_113_pre_z rows )) (PreH9 : forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p_3) (rows)))))))) + 1 ) < 32))) (PreH10 : forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_4) (rows)))))) < INT_MAX))) (PreH11 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH12 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH13 : (0 <= sum)) (PreH14 : (sum < INT_MAX)) (PreH15 : (0 <= ch)) (PreH16 : (ch < INT_MAX)) (PreH17 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH18 : (1 <= numlen)) (PreH19 : ((numlen + 1 ) < 32)) (PreH20 : (all_ascii (decimal_digits_113 (sum)) )) (PreH21 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH22 : ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))))) (PreH23 : (k <= (outlen + 1 ))) (PreH24 : (0 <= t)) (PreH25 : (t <= 56)) (PreH26 : (template_len_113 = 56)) (PreH27 : ((StringLength (template_literal_113)) = 56)) (PreH28 : (template_fill_state_113 t (decimal_digits_113 (sum)) k written_prefix_2 )) (PreH29 : (tpl = (LitMap (template_literal_113)))) (PreH30 : (odd_count_state_113 rows i output_rows_2 )) (PreH31 : ((Zlength (output_ptrs_2)) = i)) ,
  (GlobalStrings_missing LitMap (cons (template_literal_113) ((cons (template_literal_113) ((@nil string))))) )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.undef_full (row_out + (k * sizeof(CHAR) ) ) ((outlen + 1 ) - k ) )
  **  (store_stringLit tpl template_literal_113 )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum < INT_MAX) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch < INT_MAX) ” 
  &&  “ (numlen = (Zlength ((decimal_digits_113 (sum))))) ” 
  &&  “ (1 <= numlen) ” 
  &&  “ ((numlen + 1 ) < 32) ” 
  &&  “ (outlen = (56 + (4 * (numlen - 1 ) ) )) ” 
  &&  “ ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (template_fill_state_113 t (decimal_digits_113 (sum)) k written_prefix_2 ) ” 
  &&  “ (t >= 56) ” 
  &&  “ (t <= template_len_113) ” 
  &&  “ ((app (written_prefix_2) ((cons (0) ((@nil Z))))) = (odd_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ ((k + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ ((Zlength (output_ptrs_2)) = i) ”
  &&  (odd_count_rows_heap_113 output_ptrs_2 output_rows )
  **  (CharArray.undef_seg row_out k (k + 1 ) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
).

Definition odd_count_entail_wit_13 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (written_prefix: (@list Z)) (out: Z) (data: Z) (i: Z) (n: Z) (sum: Z) (ch: Z) (numlen: Z) (outlen: Z) (k: Z) (t: Z) (tpl: Z) (cur: Z) (numbuf: Z) (row_out: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (0 <= k)) (PreH4 : (0 <= 1)) (PreH5 : (0 <= numlen)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= i)) (PreH9 : (i < lst_size_pre)) (PreH10 : (rows_well_formed_113 rows lst_size_pre )) (PreH11 : (problem_113_pre_z rows )) (PreH12 : forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p_3) (rows)))))))) + 1 ) < 32))) (PreH13 : forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_4) (rows)))))) < INT_MAX))) (PreH14 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH15 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH16 : (0 <= sum)) (PreH17 : (sum < INT_MAX)) (PreH18 : (0 <= ch)) (PreH19 : (ch < INT_MAX)) (PreH20 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH21 : (1 <= numlen)) (PreH22 : ((numlen + 1 ) < 32)) (PreH23 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH24 : ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))))) (PreH25 : (template_fill_state_113 t (decimal_digits_113 (sum)) k written_prefix )) (PreH26 : (t >= 56)) (PreH27 : (t <= template_len_113)) (PreH28 : ((app (written_prefix) ((cons (0) ((@nil Z))))) = (odd_count_row_113 ((row_at_113 (i) (rows)))))) (PreH29 : ((k + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))))) (PreH30 : (tpl = (LitMap (template_literal_113)))) (PreH31 : (odd_count_state_113 rows i output_rows_2 )) (PreH32 : ((Zlength (output_ptrs_2)) = i)) ,
  (PtrArray.seg data 0 (i + 1 ) (app (output_ptrs_2) ((cons (row_out) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (i + 1 ) lst_size_pre )
  **  (CharArray.full row_out (k + 1 ) (app (written_prefix) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full cur ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur rows )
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
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= lst_size_pre) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum < INT_MAX) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch < INT_MAX) ” 
  &&  “ (0 <= numlen) ” 
  &&  “ (numlen < INT_MAX) ” 
  &&  “ (0 <= outlen) ” 
  &&  “ (outlen < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ (0 <= t) ” 
  &&  “ (t < INT_MAX) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (odd_count_state_113 rows (i + 1 ) output_rows ) ” 
  &&  “ ((Zlength (output_ptrs)) = (i + 1 )) ”
  &&  (CharPtrArray2.full lst_pre lst_size_pre rows )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 (i + 1 ) output_ptrs )
  **  (PtrArray.undef_seg data (i + 1 ) lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
) \/
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (written_prefix: (@list Z)) (out: Z) (data: Z) (i: Z) (n: Z) (sum: Z) (ch: Z) (numlen: Z) (outlen: Z) (k: Z) (t: Z) (tpl: Z) (cur: Z) (numbuf: Z) (row_out: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (0 <= k)) (PreH4 : (0 <= 1)) (PreH5 : (0 <= numlen)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (0 <= i)) (PreH9 : (i < lst_size_pre)) (PreH10 : (rows_well_formed_113 rows lst_size_pre )) (PreH11 : (problem_113_pre_z rows )) (PreH12 : forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p_3) (rows)))))))) + 1 ) < 32))) (PreH13 : forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_4) (rows)))))) < INT_MAX))) (PreH14 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH15 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH16 : (0 <= sum)) (PreH17 : (sum < INT_MAX)) (PreH18 : (0 <= ch)) (PreH19 : (ch < INT_MAX)) (PreH20 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH21 : (1 <= numlen)) (PreH22 : ((numlen + 1 ) < 32)) (PreH23 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH24 : ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))))) (PreH25 : (template_fill_state_113 t (decimal_digits_113 (sum)) k written_prefix )) (PreH26 : (t >= 56)) (PreH27 : (t <= template_len_113)) (PreH28 : ((app (written_prefix) ((cons (0) ((@nil Z))))) = (odd_count_row_113 ((row_at_113 (i) (rows)))))) (PreH29 : ((k + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))))) (PreH30 : (tpl = (LitMap (template_literal_113)))) (PreH31 : (odd_count_state_113 rows i output_rows_2 )) (PreH32 : ((Zlength (output_ptrs_2)) = i)) ,
  (GlobalStrings_missing LitMap (cons (template_literal_113) ((cons (template_literal_113) ((@nil string))))) )
  **  (CharArray.full row_out (k + 1 ) (app (written_prefix) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full cur ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur rows )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (store_stringLit tpl template_literal_113 )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= lst_size_pre) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum < INT_MAX) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch < INT_MAX) ” 
  &&  “ (0 <= numlen) ” 
  &&  “ (numlen < INT_MAX) ” 
  &&  “ (0 <= outlen) ” 
  &&  “ (outlen < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ (0 <= t) ” 
  &&  “ (t < INT_MAX) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (odd_count_state_113 rows (i + 1 ) output_rows ) ” 
  &&  “ ((Zlength ((app (output_ptrs_2) ((cons (row_out) ((@nil Z))))))) = (i + 1 )) ”
  &&  (CharPtrArray2.full lst_pre lst_size_pre rows )
  **  (odd_count_rows_heap_113 (app (output_ptrs_2) ((cons (row_out) ((@nil Z))))) output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
).

Definition odd_count_return_wit_1 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (tpl: Z) (t: Z) (k: Z) (outlen: Z) (numlen: Z) (ch: Z) (sum: Z) (n: Z) (i: Z) (data_2: Z) (out: Z) (PreH1 : (i >= lst_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (data_2 <> 0)) (PreH4 : (0 <= i)) (PreH5 : (i <= lst_size_pre)) (PreH6 : (rows_well_formed_113 rows lst_size_pre )) (PreH7 : (problem_113_pre_z rows )) (PreH8 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH9 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH10 : (0 <= n)) (PreH11 : (n < INT_MAX)) (PreH12 : (0 <= sum)) (PreH13 : (sum < INT_MAX)) (PreH14 : (0 <= ch)) (PreH15 : (ch < INT_MAX)) (PreH16 : (0 <= numlen)) (PreH17 : (numlen < INT_MAX)) (PreH18 : (0 <= outlen)) (PreH19 : (outlen < INT_MAX)) (PreH20 : (0 <= k)) (PreH21 : (k < INT_MAX)) (PreH22 : (0 <= t)) (PreH23 : (t < INT_MAX)) (PreH24 : (tpl = (LitMap (template_literal_113)))) (PreH25 : (odd_count_state_113 rows i output_rows_2 )) (PreH26 : ((Zlength (output_ptrs_2)) = i)) ,
  (CharPtrArray2.full lst_pre lst_size_pre rows )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data_2 0 i output_ptrs_2 )
  **  (PtrArray.undef_seg data_2 i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.undef_full numbuf 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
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
forall (lst_size_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (tpl: Z) (t: Z) (k: Z) (outlen: Z) (numlen: Z) (ch: Z) (sum: Z) (n: Z) (i: Z) (data_2: Z) (out: Z) (PreH1 : (i >= lst_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (data_2 <> 0)) (PreH4 : (0 <= i)) (PreH5 : (i <= lst_size_pre)) (PreH6 : (rows_well_formed_113 rows lst_size_pre )) (PreH7 : (problem_113_pre_z rows )) (PreH8 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH9 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH10 : (0 <= n)) (PreH11 : (n < INT_MAX)) (PreH12 : (0 <= sum)) (PreH13 : (sum < INT_MAX)) (PreH14 : (0 <= ch)) (PreH15 : (ch < INT_MAX)) (PreH16 : (0 <= numlen)) (PreH17 : (numlen < INT_MAX)) (PreH18 : (0 <= outlen)) (PreH19 : (outlen < INT_MAX)) (PreH20 : (0 <= k)) (PreH21 : (k < INT_MAX)) (PreH22 : (0 <= t)) (PreH23 : (t < INT_MAX)) (PreH24 : (tpl = (LitMap (template_literal_113)))) (PreH25 : (odd_count_state_113 rows i output_rows_2 )) (PreH26 : ((Zlength (output_ptrs_2)) = i)) ,
  (PtrArray.seg data_2 0 i output_ptrs_2 )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.undef_full numbuf 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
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

Definition odd_count_partial_solve_wit_4 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (tpl: Z) (t: Z) (k: Z) (outlen: Z) (numlen: Z) (ch: Z) (sum: Z) (n: Z) (i: Z) (data: Z) (out: Z)  __default__List_Z (PreH1 : (i < lst_size_pre)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (0 <= i)) (PreH5 : (i <= lst_size_pre)) (PreH6 : (rows_well_formed_113 rows lst_size_pre )) (PreH7 : (problem_113_pre_z rows )) (PreH8 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH9 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH10 : (0 <= n)) (PreH11 : (n < INT_MAX)) (PreH12 : (0 <= sum)) (PreH13 : (sum < INT_MAX)) (PreH14 : (0 <= ch)) (PreH15 : (ch < INT_MAX)) (PreH16 : (0 <= numlen)) (PreH17 : (numlen < INT_MAX)) (PreH18 : (0 <= outlen)) (PreH19 : (outlen < INT_MAX)) (PreH20 : (0 <= k)) (PreH21 : (k < INT_MAX)) (PreH22 : (0 <= t)) (PreH23 : (t < INT_MAX)) (PreH24 : (tpl = (LitMap (template_literal_113)))) (PreH25 : (odd_count_state_113 rows i output_rows )) (PreH26 : ((Zlength (output_ptrs)) = i)) ,
  (CharPtrArray2.full lst_pre lst_size_pre rows )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  EX (row_ptr: Z) ,
  “ (0 <= (Zlength ((Znth i rows __default__List_Z)))) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum < INT_MAX) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch < INT_MAX) ” 
  &&  “ (0 <= numlen) ” 
  &&  “ (numlen < INT_MAX) ” 
  &&  “ (0 <= outlen) ” 
  &&  “ (outlen < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ (0 <= t) ” 
  &&  “ (t < INT_MAX) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ”
  &&  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
.

Definition odd_count_partial_solve_wit_5_pure := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (out: Z) (data: Z) (i: Z) (n: Z) (sum: Z) (ch: Z) (numlen: Z) (outlen: Z) (k: Z) (t: Z) (tpl: Z) (cur: Z) (numbuf: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (0 <= i)) (PreH4 : (i < lst_size_pre)) (PreH5 : (rows_well_formed_113 rows lst_size_pre )) (PreH6 : (problem_113_pre_z rows )) (PreH7 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH9 : (0 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : (0 <= sum)) (PreH12 : (sum < INT_MAX)) (PreH13 : (0 <= ch)) (PreH14 : (ch < INT_MAX)) (PreH15 : (0 <= numlen)) (PreH16 : (numlen < INT_MAX)) (PreH17 : (0 <= outlen)) (PreH18 : (outlen < INT_MAX)) (PreH19 : (0 <= k)) (PreH20 : (k < INT_MAX)) (PreH21 : (0 <= t)) (PreH22 : (t < INT_MAX)) (PreH23 : (tpl = (LitMap (template_literal_113)))) (PreH24 : (odd_count_state_113 rows i output_rows )) (PreH25 : ((Zlength (output_ptrs)) = i)) (PreH26 : ((row_at_113 (i) (rows)) = (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH27 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH28 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur rows )
  **  (store_string cur (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.undef_full numbuf 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) ) ” 
  &&  “ ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX) ”
.

Definition odd_count_partial_solve_wit_5_aux := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (out: Z) (data: Z) (i: Z) (n: Z) (sum: Z) (ch: Z) (numlen: Z) (outlen: Z) (k: Z) (t: Z) (tpl: Z) (cur: Z) (numbuf: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (0 <= i)) (PreH4 : (i < lst_size_pre)) (PreH5 : (rows_well_formed_113 rows lst_size_pre )) (PreH6 : (problem_113_pre_z rows )) (PreH7 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH9 : (0 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : (0 <= sum)) (PreH12 : (sum < INT_MAX)) (PreH13 : (0 <= ch)) (PreH14 : (ch < INT_MAX)) (PreH15 : (0 <= numlen)) (PreH16 : (numlen < INT_MAX)) (PreH17 : (0 <= outlen)) (PreH18 : (outlen < INT_MAX)) (PreH19 : (0 <= k)) (PreH20 : (k < INT_MAX)) (PreH21 : (0 <= t)) (PreH22 : (t < INT_MAX)) (PreH23 : (tpl = (LitMap (template_literal_113)))) (PreH24 : (odd_count_state_113 rows i output_rows )) (PreH25 : ((Zlength (output_ptrs)) = i)) (PreH26 : ((row_at_113 (i) (rows)) = (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH27 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH28 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur rows )
  **  (store_string cur (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) ) ” 
  &&  “ ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum < INT_MAX) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch < INT_MAX) ” 
  &&  “ (0 <= numlen) ” 
  &&  “ (numlen < INT_MAX) ” 
  &&  “ (0 <= outlen) ” 
  &&  “ (outlen < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ (0 <= t) ” 
  &&  “ (t < INT_MAX) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ” 
  &&  “ ((row_at_113 (i) (rows)) = (c_string ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) ) ” 
  &&  “ ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX) ”
  &&  (store_string cur (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur rows )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
.

Definition odd_count_partial_solve_wit_5 := odd_count_partial_solve_wit_5_pure -> odd_count_partial_solve_wit_5_aux.

Definition odd_count_partial_solve_wit_6_pure := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (out: Z) (data: Z) (i: Z) (n: Z) (sum: Z) (ch: Z) (numlen: Z) (outlen: Z) (k: Z) (t: Z) (tpl: Z) (cur: Z) (numbuf: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (0 <= i)) (PreH4 : (i < lst_size_pre)) (PreH5 : (rows_well_formed_113 rows lst_size_pre )) (PreH6 : (problem_113_pre_z rows )) (PreH7 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH9 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH10 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH11 : (0 <= sum)) (PreH12 : (sum < INT_MAX)) (PreH13 : (((Zlength ((decimal_digits_113 (sum)))) + 1 ) < 32)) (PreH14 : ((Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) (PreH15 : (0 <= ch)) (PreH16 : (ch < INT_MAX)) (PreH17 : (0 <= numlen)) (PreH18 : (numlen < INT_MAX)) (PreH19 : (0 <= outlen)) (PreH20 : (outlen < INT_MAX)) (PreH21 : (0 <= k)) (PreH22 : (k < INT_MAX)) (PreH23 : (0 <= t)) (PreH24 : (t < INT_MAX)) (PreH25 : (tpl = (LitMap (template_literal_113)))) (PreH26 : (odd_count_state_113 rows i output_rows )) (PreH27 : ((Zlength (output_ptrs)) = i)) (PreH28 : ((row_at_113 (i) (rows)) = (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH29 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH30 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur rows )
  **  (store_string cur (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.undef_full numbuf 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (0 <= sum) ” 
  &&  “ (sum < INT_MAX) ” 
  &&  “ (((Zlength ((decimal_digits_113 (sum)))) + 1 ) < 32) ”
.

Definition odd_count_partial_solve_wit_6_aux := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (out: Z) (data: Z) (i: Z) (n: Z) (sum: Z) (ch: Z) (numlen: Z) (outlen: Z) (k: Z) (t: Z) (tpl: Z) (cur: Z) (numbuf: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (0 <= i)) (PreH4 : (i < lst_size_pre)) (PreH5 : (rows_well_formed_113 rows lst_size_pre )) (PreH6 : (problem_113_pre_z rows )) (PreH7 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH9 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH10 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH11 : (0 <= sum)) (PreH12 : (sum < INT_MAX)) (PreH13 : (((Zlength ((decimal_digits_113 (sum)))) + 1 ) < 32)) (PreH14 : ((Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) (PreH15 : (0 <= ch)) (PreH16 : (ch < INT_MAX)) (PreH17 : (0 <= numlen)) (PreH18 : (numlen < INT_MAX)) (PreH19 : (0 <= outlen)) (PreH20 : (outlen < INT_MAX)) (PreH21 : (0 <= k)) (PreH22 : (k < INT_MAX)) (PreH23 : (0 <= t)) (PreH24 : (t < INT_MAX)) (PreH25 : (tpl = (LitMap (template_literal_113)))) (PreH26 : (odd_count_state_113 rows i output_rows )) (PreH27 : ((Zlength (output_ptrs)) = i)) (PreH28 : ((row_at_113 (i) (rows)) = (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH29 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH30 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur rows )
  **  (store_string cur (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (0 <= sum) ” 
  &&  “ (sum < INT_MAX) ” 
  &&  “ (((Zlength ((decimal_digits_113 (sum)))) + 1 ) < 32) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum < INT_MAX) ” 
  &&  “ (((Zlength ((decimal_digits_113 (sum)))) + 1 ) < 32) ” 
  &&  “ ((Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))) < INT_MAX) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch < INT_MAX) ” 
  &&  “ (0 <= numlen) ” 
  &&  “ (numlen < INT_MAX) ” 
  &&  “ (0 <= outlen) ” 
  &&  “ (outlen < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ (0 <= t) ” 
  &&  “ (t < INT_MAX) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ” 
  &&  “ ((row_at_113 (i) (rows)) = (c_string ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) ) ” 
  &&  “ ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX) ”
  &&  (CharArray.undef_full numbuf 32 )
  **  (CharArray.full cur ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur rows )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
.

Definition odd_count_partial_solve_wit_6 := odd_count_partial_solve_wit_6_pure -> odd_count_partial_solve_wit_6_aux.

Definition odd_count_partial_solve_wit_7_pure := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (out: Z) (data: Z) (i: Z) (n: Z) (sum: Z) (numlen: Z) (outlen: Z) (ch: Z) (k: Z) (t: Z) (tpl: Z) (cur: Z) (numbuf: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (0 <= i)) (PreH4 : (i < lst_size_pre)) (PreH5 : (rows_well_formed_113 rows lst_size_pre )) (PreH6 : (problem_113_pre_z rows )) (PreH7 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH9 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH10 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH11 : (0 <= sum)) (PreH12 : (sum < INT_MAX)) (PreH13 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH14 : (1 <= numlen)) (PreH15 : ((numlen + 1 ) < 32)) (PreH16 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH17 : (0 < (outlen + 1 ))) (PreH18 : ((outlen + 1 ) < INT_MAX)) (PreH19 : ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))))) (PreH20 : (0 <= ch)) (PreH21 : (ch < INT_MAX)) (PreH22 : (0 <= k)) (PreH23 : (k < INT_MAX)) (PreH24 : (0 <= t)) (PreH25 : (t < INT_MAX)) (PreH26 : (tpl = (LitMap (template_literal_113)))) (PreH27 : (odd_count_state_113 rows i output_rows )) (PreH28 : ((Zlength (output_ptrs)) = i)) (PreH29 : ((row_at_113 (i) (rows)) = (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH30 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH31 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  ((( &( "row_out" ) )) # Ptr  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur rows )
  **  (store_string cur (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((outlen + 1 ) > 0) ” 
  &&  “ ((outlen + 1 ) < INT_MAX) ”
.

Definition odd_count_partial_solve_wit_7_aux := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (out: Z) (data: Z) (i: Z) (n: Z) (sum: Z) (numlen: Z) (outlen: Z) (ch: Z) (k: Z) (t: Z) (tpl: Z) (cur: Z) (numbuf: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (0 <= i)) (PreH4 : (i < lst_size_pre)) (PreH5 : (rows_well_formed_113 rows lst_size_pre )) (PreH6 : (problem_113_pre_z rows )) (PreH7 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH9 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH10 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH11 : (0 <= sum)) (PreH12 : (sum < INT_MAX)) (PreH13 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH14 : (1 <= numlen)) (PreH15 : ((numlen + 1 ) < 32)) (PreH16 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH17 : (0 < (outlen + 1 ))) (PreH18 : ((outlen + 1 ) < INT_MAX)) (PreH19 : ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))))) (PreH20 : (0 <= ch)) (PreH21 : (ch < INT_MAX)) (PreH22 : (0 <= k)) (PreH23 : (k < INT_MAX)) (PreH24 : (0 <= t)) (PreH25 : (t < INT_MAX)) (PreH26 : (tpl = (LitMap (template_literal_113)))) (PreH27 : (odd_count_state_113 rows i output_rows )) (PreH28 : ((Zlength (output_ptrs)) = i)) (PreH29 : ((row_at_113 (i) (rows)) = (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH30 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH31 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) ,
  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur rows )
  **  (store_string cur (row_payload_z_113 ((row_at_113 (i) (rows)))) )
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
  “ ((outlen + 1 ) > 0) ” 
  &&  “ ((outlen + 1 ) < INT_MAX) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 )) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (0 <= numlen) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum < INT_MAX) ” 
  &&  “ (numlen = (Zlength ((decimal_digits_113 (sum))))) ” 
  &&  “ (1 <= numlen) ” 
  &&  “ ((numlen + 1 ) < 32) ” 
  &&  “ (outlen = (56 + (4 * (numlen - 1 ) ) )) ” 
  &&  “ (0 < (outlen + 1 )) ” 
  &&  “ ((outlen + 1 ) < INT_MAX) ” 
  &&  “ ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch < INT_MAX) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ (0 <= t) ” 
  &&  “ (t < INT_MAX) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ” 
  &&  “ ((row_at_113 (i) (rows)) = (c_string ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) ) ” 
  &&  “ ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX) ”
  &&  (CharArray.full cur ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur rows )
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
.

Definition odd_count_partial_solve_wit_7 := odd_count_partial_solve_wit_7_pure -> odd_count_partial_solve_wit_7_aux.

Definition odd_count_partial_solve_wit_8_pure := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (written_prefix: (@list Z)) (out: Z) (data: Z) (i: Z) (n: Z) (sum: Z) (ch: Z) (numlen: Z) (outlen: Z) (k: Z) (t: Z) (tpl: Z) (cur: Z) (numbuf: Z) (row_out: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (0 <= i)) (PreH4 : (i < lst_size_pre)) (PreH5 : (rows_well_formed_113 rows lst_size_pre )) (PreH6 : (problem_113_pre_z rows )) (PreH7 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH9 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH10 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH11 : (0 <= sum)) (PreH12 : (sum < INT_MAX)) (PreH13 : (ch = 105)) (PreH14 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH15 : (1 <= numlen)) (PreH16 : ((numlen + 1 ) < 32)) (PreH17 : (all_ascii (decimal_digits_113 (sum)) )) (PreH18 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH19 : ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))))) (PreH20 : (k <= (outlen + 1 ))) (PreH21 : ((k + numlen ) <= (outlen + 1 ))) (PreH22 : (0 <= t)) (PreH23 : (t < 56)) (PreH24 : (template_len_113 = 56)) (PreH25 : ((StringLength (template_literal_113)) = 56)) (PreH26 : (template_fill_state_113 t (decimal_digits_113 (sum)) k written_prefix )) (PreH27 : (tpl = (LitMap (template_literal_113)))) (PreH28 : (odd_count_state_113 rows i output_rows )) (PreH29 : ((Zlength (output_ptrs)) = i)) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur rows )
  **  (store_string cur (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out)
  **  (CharArray.full row_out k written_prefix )
  **  (CharArray.undef_full (row_out + (k * sizeof(CHAR) ) ) numlen )
  **  (CharArray.undef_full (row_out + ((k + numlen ) * sizeof(CHAR) ) ) (((outlen + 1 ) - k ) - numlen ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (all_ascii (decimal_digits_113 (sum)) ) ” 
  &&  “ ((Zlength ((decimal_digits_113 (sum)))) = numlen) ” 
  &&  “ (0 <= numlen) ” 
  &&  “ (numlen < INT_MAX) ”
.

Definition odd_count_partial_solve_wit_8_aux := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (written_prefix: (@list Z)) (out: Z) (data: Z) (i: Z) (n: Z) (sum: Z) (ch: Z) (numlen: Z) (outlen: Z) (k: Z) (t: Z) (tpl: Z) (cur: Z) (numbuf: Z) (row_out: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (0 <= i)) (PreH4 : (i < lst_size_pre)) (PreH5 : (rows_well_formed_113 rows lst_size_pre )) (PreH6 : (problem_113_pre_z rows )) (PreH7 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH9 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH10 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH11 : (0 <= sum)) (PreH12 : (sum < INT_MAX)) (PreH13 : (ch = 105)) (PreH14 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH15 : (1 <= numlen)) (PreH16 : ((numlen + 1 ) < 32)) (PreH17 : (all_ascii (decimal_digits_113 (sum)) )) (PreH18 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH19 : ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))))) (PreH20 : (k <= (outlen + 1 ))) (PreH21 : ((k + numlen ) <= (outlen + 1 ))) (PreH22 : (0 <= t)) (PreH23 : (t < 56)) (PreH24 : (template_len_113 = 56)) (PreH25 : ((StringLength (template_literal_113)) = 56)) (PreH26 : (template_fill_state_113 t (decimal_digits_113 (sum)) k written_prefix )) (PreH27 : (tpl = (LitMap (template_literal_113)))) (PreH28 : (odd_count_state_113 rows i output_rows )) (PreH29 : ((Zlength (output_ptrs)) = i)) ,
  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur rows )
  **  (store_string cur (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full row_out k written_prefix )
  **  (CharArray.undef_full (row_out + (k * sizeof(CHAR) ) ) numlen )
  **  (CharArray.undef_full (row_out + ((k + numlen ) * sizeof(CHAR) ) ) (((outlen + 1 ) - k ) - numlen ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (all_ascii (decimal_digits_113 (sum)) ) ” 
  &&  “ ((Zlength ((decimal_digits_113 (sum)))) = numlen) ” 
  &&  “ (0 <= numlen) ” 
  &&  “ (numlen < INT_MAX) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 )) ” 
  &&  “ (0 <= k) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum < INT_MAX) ” 
  &&  “ (ch = 105) ” 
  &&  “ (numlen = (Zlength ((decimal_digits_113 (sum))))) ” 
  &&  “ (1 <= numlen) ” 
  &&  “ ((numlen + 1 ) < 32) ” 
  &&  “ (all_ascii (decimal_digits_113 (sum)) ) ” 
  &&  “ (outlen = (56 + (4 * (numlen - 1 ) ) )) ” 
  &&  “ ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (k <= (outlen + 1 )) ” 
  &&  “ ((k + numlen ) <= (outlen + 1 )) ” 
  &&  “ (0 <= t) ” 
  &&  “ (t < 56) ” 
  &&  “ (template_len_113 = 56) ” 
  &&  “ ((StringLength (template_literal_113)) = 56) ” 
  &&  “ (template_fill_state_113 t (decimal_digits_113 (sum)) k written_prefix ) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ”
  &&  (CharArray.undef_full (row_out + (k * sizeof(CHAR) ) ) numlen )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full cur ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur rows )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full row_out k written_prefix )
  **  (CharArray.undef_full (row_out + ((k + numlen ) * sizeof(CHAR) ) ) (((outlen + 1 ) - k ) - numlen ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
.

Definition odd_count_partial_solve_wit_8 := odd_count_partial_solve_wit_8_pure -> odd_count_partial_solve_wit_8_aux.

Definition odd_count_partial_solve_wit_9 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (written_prefix: (@list Z)) (out: Z) (data: Z) (i: Z) (n: Z) (sum: Z) (ch: Z) (numlen: Z) (outlen: Z) (k: Z) (t: Z) (tpl: Z) (cur: Z) (numbuf: Z) (row_out: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (0 <= i)) (PreH4 : (i < lst_size_pre)) (PreH5 : (rows_well_formed_113 rows lst_size_pre )) (PreH6 : (problem_113_pre_z rows )) (PreH7 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH9 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH10 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH11 : (0 <= sum)) (PreH12 : (sum < INT_MAX)) (PreH13 : (ch <> 105)) (PreH14 : (0 <= ch)) (PreH15 : (ch <= 127)) (PreH16 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH17 : (1 <= numlen)) (PreH18 : ((numlen + 1 ) < 32)) (PreH19 : (all_ascii (decimal_digits_113 (sum)) )) (PreH20 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH21 : ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))))) (PreH22 : (k <= (outlen + 1 ))) (PreH23 : ((k + 1 ) <= (outlen + 1 ))) (PreH24 : (0 <= t)) (PreH25 : (t < 56)) (PreH26 : (template_len_113 = 56)) (PreH27 : ((StringLength (template_literal_113)) = 56)) (PreH28 : (template_fill_state_113 t (decimal_digits_113 (sum)) k written_prefix )) (PreH29 : (tpl = (LitMap (template_literal_113)))) (PreH30 : (odd_count_state_113 rows i output_rows )) (PreH31 : ((Zlength (output_ptrs)) = i)) ,
  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur rows )
  **  (store_string cur (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full row_out k written_prefix )
  **  (CharArray.undef_seg row_out k (k + 1 ) )
  **  (CharArray.undef_full (row_out + ((k + 1 ) * sizeof(CHAR) ) ) (((outlen + 1 ) - k ) - 1 ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 )) ” 
  &&  “ (0 <= k) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (0 <= numlen) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum < INT_MAX) ” 
  &&  “ (ch <> 105) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (numlen = (Zlength ((decimal_digits_113 (sum))))) ” 
  &&  “ (1 <= numlen) ” 
  &&  “ ((numlen + 1 ) < 32) ” 
  &&  “ (all_ascii (decimal_digits_113 (sum)) ) ” 
  &&  “ (outlen = (56 + (4 * (numlen - 1 ) ) )) ” 
  &&  “ ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (k <= (outlen + 1 )) ” 
  &&  “ ((k + 1 ) <= (outlen + 1 )) ” 
  &&  “ (0 <= t) ” 
  &&  “ (t < 56) ” 
  &&  “ (template_len_113 = 56) ” 
  &&  “ ((StringLength (template_literal_113)) = 56) ” 
  &&  “ (template_fill_state_113 t (decimal_digits_113 (sum)) k written_prefix ) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ”
  &&  (((row_out + (k * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.full cur ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  (CharArray.undef_missing_i row_out k k (k + 1 ) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur rows )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full row_out k written_prefix )
  **  (CharArray.undef_full (row_out + ((k + 1 ) * sizeof(CHAR) ) ) (((outlen + 1 ) - k ) - 1 ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
.

Definition odd_count_partial_solve_wit_10 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (written_prefix: (@list Z)) (out: Z) (data: Z) (i: Z) (n: Z) (sum: Z) (ch: Z) (numlen: Z) (outlen: Z) (k: Z) (t: Z) (tpl: Z) (cur: Z) (numbuf: Z) (row_out: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (0 <= i)) (PreH4 : (i < lst_size_pre)) (PreH5 : (rows_well_formed_113 rows lst_size_pre )) (PreH6 : (problem_113_pre_z rows )) (PreH7 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH9 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH10 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH11 : (0 <= sum)) (PreH12 : (sum < INT_MAX)) (PreH13 : (0 <= ch)) (PreH14 : (ch < INT_MAX)) (PreH15 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH16 : (1 <= numlen)) (PreH17 : ((numlen + 1 ) < 32)) (PreH18 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH19 : ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))))) (PreH20 : (template_fill_state_113 t (decimal_digits_113 (sum)) k written_prefix )) (PreH21 : (t >= 56)) (PreH22 : (t <= template_len_113)) (PreH23 : ((app (written_prefix) ((cons (0) ((@nil Z))))) = (odd_count_row_113 ((row_at_113 (i) (rows)))))) (PreH24 : ((k + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))))) (PreH25 : (tpl = (LitMap (template_literal_113)))) (PreH26 : (odd_count_state_113 rows i output_rows )) (PreH27 : ((Zlength (output_ptrs)) = i)) ,
  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur rows )
  **  (store_string cur (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full row_out k written_prefix )
  **  (CharArray.undef_seg row_out k (k + 1 ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 )) ” 
  &&  “ (0 <= k) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (0 <= numlen) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum < INT_MAX) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch < INT_MAX) ” 
  &&  “ (numlen = (Zlength ((decimal_digits_113 (sum))))) ” 
  &&  “ (1 <= numlen) ” 
  &&  “ ((numlen + 1 ) < 32) ” 
  &&  “ (outlen = (56 + (4 * (numlen - 1 ) ) )) ” 
  &&  “ ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (template_fill_state_113 t (decimal_digits_113 (sum)) k written_prefix ) ” 
  &&  “ (t >= 56) ” 
  &&  “ (t <= template_len_113) ” 
  &&  “ ((app (written_prefix) ((cons (0) ((@nil Z))))) = (odd_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ ((k + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ”
  &&  (((row_out + (k * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.full cur ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  (CharArray.undef_missing_i row_out k k (k + 1 ) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur rows )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full row_out k written_prefix )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
.

Definition odd_count_partial_solve_wit_11 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (written_prefix: (@list Z)) (out: Z) (data: Z) (i: Z) (n: Z) (sum: Z) (ch: Z) (numlen: Z) (outlen: Z) (k: Z) (t: Z) (tpl: Z) (cur: Z) (numbuf: Z) (row_out: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH2 : (0 <= k)) (PreH3 : (0 <= 1)) (PreH4 : (0 <= numlen)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (0 <= i)) (PreH8 : (i < lst_size_pre)) (PreH9 : (rows_well_formed_113 rows lst_size_pre )) (PreH10 : (problem_113_pre_z rows )) (PreH11 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH12 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH13 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH14 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH15 : (0 <= sum)) (PreH16 : (sum < INT_MAX)) (PreH17 : (0 <= ch)) (PreH18 : (ch < INT_MAX)) (PreH19 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH20 : (1 <= numlen)) (PreH21 : ((numlen + 1 ) < 32)) (PreH22 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH23 : ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))))) (PreH24 : (template_fill_state_113 t (decimal_digits_113 (sum)) k written_prefix )) (PreH25 : (t >= 56)) (PreH26 : (t <= template_len_113)) (PreH27 : ((app (written_prefix) ((cons (0) ((@nil Z))))) = (odd_count_row_113 ((row_at_113 (i) (rows)))))) (PreH28 : ((k + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))))) (PreH29 : (tpl = (LitMap (template_literal_113)))) (PreH30 : (odd_count_state_113 rows i output_rows )) (PreH31 : ((Zlength (output_ptrs)) = i)) ,
  (CharArray.full row_out (k + 1 ) (app (written_prefix) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg row_out (k + 1 ) (k + 1 ) )
  **  (CharArray.full cur ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur rows )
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
  “ (0 <= (k + 1 )) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 )) ” 
  &&  “ (0 <= k) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (0 <= numlen) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum < INT_MAX) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch < INT_MAX) ” 
  &&  “ (numlen = (Zlength ((decimal_digits_113 (sum))))) ” 
  &&  “ (1 <= numlen) ” 
  &&  “ ((numlen + 1 ) < 32) ” 
  &&  “ (outlen = (56 + (4 * (numlen - 1 ) ) )) ” 
  &&  “ ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (template_fill_state_113 t (decimal_digits_113 (sum)) k written_prefix ) ” 
  &&  “ (t >= 56) ” 
  &&  “ (t <= template_len_113) ” 
  &&  “ ((app (written_prefix) ((cons (0) ((@nil Z))))) = (odd_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ ((k + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ”
  &&  (((data + (i * sizeof(PTR) ) )) # Ptr  |->_)
  **  (PtrArray.undef_seg data (i + 1 ) lst_size_pre )
  **  (CharArray.full row_out (k + 1 ) (app (written_prefix) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full cur ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i cur rows )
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
