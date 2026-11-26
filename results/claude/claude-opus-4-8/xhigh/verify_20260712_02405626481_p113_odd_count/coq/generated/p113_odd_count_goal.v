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
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : ((LitMap (template_literal_113)) = (LitMap (template_literal_113)))) (PreH2 : (retval_3 <> 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval <> 0)) (PreH5 : (0 <= lst_size_pre)) (PreH6 : (lst_size_pre <= 100)) (PreH7 : (rows_well_formed_113 rows lst_size_pre )) (PreH8 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH9 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH10 : (problem_113_pre_z rows )) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "tpl" ) )) # Ptr  |-> (LitMap (template_literal_113)))
  **  (CharArray.full (LitMap (template_literal_113)) ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
  **  (CharArray.undef_full retval_3 32 )
  **  ((( &( "numbuf" ) )) # Ptr  |-> retval_3)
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
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (data: Z) (out: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (numlen_v: Z) (ch_v: Z) (sum_v: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (i: Z) (tpl: Z) (row_ptr: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < lst_size_pre)) (PreH5 : (0 <= ((StringLength (template_literal_113)) + 1 ))) (PreH6 : (i < lst_size_pre)) (PreH7 : (tpl = (LitMap (template_literal_113)))) (PreH8 : ((StringLength (template_literal_113)) = 56)) (PreH9 : (0 <= i)) (PreH10 : (i <= lst_size_pre)) (PreH11 : ((Zlength (output_ptrs)) = i)) (PreH12 : (odd_count_state_113 rows i output_rows )) (PreH13 : (rows_well_formed_113 rows lst_size_pre )) (PreH14 : (problem_113_pre_z rows )) (PreH15 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH16 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "sum" ) )) # Int  |-> sum_v)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> numlen_v)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.undef_full numbuf 32 )
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition odd_count_safety_wit_13 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (data: Z) (out: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (numlen_v: Z) (ch_v: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (i: Z) (tpl: Z) (row_ptr: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < lst_size_pre)) (PreH5 : (0 <= ((StringLength (template_literal_113)) + 1 ))) (PreH6 : (i < lst_size_pre)) (PreH7 : (tpl = (LitMap (template_literal_113)))) (PreH8 : ((StringLength (template_literal_113)) = 56)) (PreH9 : (0 <= i)) (PreH10 : (i <= lst_size_pre)) (PreH11 : ((Zlength (output_ptrs)) = i)) (PreH12 : (odd_count_state_113 rows i output_rows )) (PreH13 : (rows_well_formed_113 rows lst_size_pre )) (PreH14 : (problem_113_pre_z rows )) (PreH15 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH16 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  ((( &( "j" ) )) # Int  |->_)
  **  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "sum" ) )) # Int  |-> 0)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> numlen_v)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.undef_full numbuf 32 )
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition odd_count_safety_wit_14 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (data: Z) (out: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (t_v: Z) (k_v: Z) (outlen_v: Z) (numlen_v: Z) (sum: Z) (n: Z) (j: Z) (row_ptr: Z) (i: Z) (tpl: Z) (PreH1 : (j < n)) (PreH2 : (tpl = (LitMap (template_literal_113)))) (PreH3 : ((StringLength (template_literal_113)) = 56)) (PreH4 : (0 <= i)) (PreH5 : (i < lst_size_pre)) (PreH6 : (0 <= j)) (PreH7 : (j <= n)) (PreH8 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH9 : (n < INT_MAX)) (PreH10 : (0 <= sum)) (PreH11 : (sum <= j)) (PreH12 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH13 : ((Zlength (output_ptrs)) = i)) (PreH14 : (odd_count_state_113 rows i output_rows )) (PreH15 : (rows_well_formed_113 rows lst_size_pre )) (PreH16 : (problem_113_pre_z rows )) (PreH17 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH18 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> (Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0))
  **  ((( &( "numlen" ) )) # Int  |-> numlen_v)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.undef_full numbuf 32 )
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (48 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 48) ”
.

Definition odd_count_safety_wit_15 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (data: Z) (out: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (t_v: Z) (k_v: Z) (outlen_v: Z) (numlen_v: Z) (sum: Z) (n: Z) (j: Z) (row_ptr: Z) (i: Z) (tpl: Z) (PreH1 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) >= 48)) (PreH2 : (j < n)) (PreH3 : (tpl = (LitMap (template_literal_113)))) (PreH4 : ((StringLength (template_literal_113)) = 56)) (PreH5 : (0 <= i)) (PreH6 : (i < lst_size_pre)) (PreH7 : (0 <= j)) (PreH8 : (j <= n)) (PreH9 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH10 : (n < INT_MAX)) (PreH11 : (0 <= sum)) (PreH12 : (sum <= j)) (PreH13 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH14 : ((Zlength (output_ptrs)) = i)) (PreH15 : (odd_count_state_113 rows i output_rows )) (PreH16 : (rows_well_formed_113 rows lst_size_pre )) (PreH17 : (problem_113_pre_z rows )) (PreH18 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH19 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> (Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0))
  **  ((( &( "numlen" ) )) # Int  |-> numlen_v)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.undef_full numbuf 32 )
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (57 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 57) ”
.

Definition odd_count_safety_wit_16 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (data: Z) (out: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (t_v: Z) (k_v: Z) (outlen_v: Z) (numlen_v: Z) (sum: Z) (n: Z) (j: Z) (row_ptr: Z) (i: Z) (tpl: Z) (PreH1 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) <= 57)) (PreH2 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) >= 48)) (PreH3 : (j < n)) (PreH4 : (tpl = (LitMap (template_literal_113)))) (PreH5 : ((StringLength (template_literal_113)) = 56)) (PreH6 : (0 <= i)) (PreH7 : (i < lst_size_pre)) (PreH8 : (0 <= j)) (PreH9 : (j <= n)) (PreH10 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH11 : (n < INT_MAX)) (PreH12 : (0 <= sum)) (PreH13 : (sum <= j)) (PreH14 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH15 : ((Zlength (output_ptrs)) = i)) (PreH16 : (odd_count_state_113 rows i output_rows )) (PreH17 : (rows_well_formed_113 rows lst_size_pre )) (PreH18 : (problem_113_pre_z rows )) (PreH19 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH20 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> (Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0))
  **  ((( &( "numlen" ) )) # Int  |-> numlen_v)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.undef_full numbuf 32 )
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) <> (INT_MIN)) \/ (2 <> (-1))) ” 
  &&  “ (2 <> 0) ”
.

Definition odd_count_safety_wit_17 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (data: Z) (out: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (t_v: Z) (k_v: Z) (outlen_v: Z) (numlen_v: Z) (sum: Z) (n: Z) (j: Z) (row_ptr: Z) (i: Z) (tpl: Z) (PreH1 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) <= 57)) (PreH2 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) >= 48)) (PreH3 : (j < n)) (PreH4 : (tpl = (LitMap (template_literal_113)))) (PreH5 : ((StringLength (template_literal_113)) = 56)) (PreH6 : (0 <= i)) (PreH7 : (i < lst_size_pre)) (PreH8 : (0 <= j)) (PreH9 : (j <= n)) (PreH10 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH11 : (n < INT_MAX)) (PreH12 : (0 <= sum)) (PreH13 : (sum <= j)) (PreH14 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH15 : ((Zlength (output_ptrs)) = i)) (PreH16 : (odd_count_state_113 rows i output_rows )) (PreH17 : (rows_well_formed_113 rows lst_size_pre )) (PreH18 : (problem_113_pre_z rows )) (PreH19 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH20 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> (Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0))
  **  ((( &( "numlen" ) )) # Int  |-> numlen_v)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.undef_full numbuf 32 )
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition odd_count_safety_wit_18 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (data: Z) (out: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (t_v: Z) (k_v: Z) (outlen_v: Z) (numlen_v: Z) (sum: Z) (n: Z) (j: Z) (row_ptr: Z) (i: Z) (tpl: Z) (PreH1 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) <= 57)) (PreH2 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) >= 48)) (PreH3 : (j < n)) (PreH4 : (tpl = (LitMap (template_literal_113)))) (PreH5 : ((StringLength (template_literal_113)) = 56)) (PreH6 : (0 <= i)) (PreH7 : (i < lst_size_pre)) (PreH8 : (0 <= j)) (PreH9 : (j <= n)) (PreH10 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH11 : (n < INT_MAX)) (PreH12 : (0 <= sum)) (PreH13 : (sum <= j)) (PreH14 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH15 : ((Zlength (output_ptrs)) = i)) (PreH16 : (odd_count_state_113 rows i output_rows )) (PreH17 : (rows_well_formed_113 rows lst_size_pre )) (PreH18 : (problem_113_pre_z rows )) (PreH19 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH20 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> (Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0))
  **  ((( &( "numlen" ) )) # Int  |-> numlen_v)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.undef_full numbuf 32 )
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition odd_count_safety_wit_19 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (data: Z) (out: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (t_v: Z) (k_v: Z) (outlen_v: Z) (numlen_v: Z) (sum: Z) (n: Z) (j: Z) (row_ptr: Z) (i: Z) (tpl: Z) (PreH1 : (((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) % ( 2 ) ) = 1)) (PreH2 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) <= 57)) (PreH3 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) >= 48)) (PreH4 : (j < n)) (PreH5 : (tpl = (LitMap (template_literal_113)))) (PreH6 : ((StringLength (template_literal_113)) = 56)) (PreH7 : (0 <= i)) (PreH8 : (i < lst_size_pre)) (PreH9 : (0 <= j)) (PreH10 : (j <= n)) (PreH11 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH12 : (n < INT_MAX)) (PreH13 : (0 <= sum)) (PreH14 : (sum <= j)) (PreH15 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH16 : ((Zlength (output_ptrs)) = i)) (PreH17 : (odd_count_state_113 rows i output_rows )) (PreH18 : (rows_well_formed_113 rows lst_size_pre )) (PreH19 : (problem_113_pre_z rows )) (PreH20 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH21 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> (Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0))
  **  ((( &( "numlen" ) )) # Int  |-> numlen_v)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.undef_full numbuf 32 )
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((sum + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (sum + 1 )) ”
.

Definition odd_count_safety_wit_20 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (data: Z) (out: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (t_v: Z) (k_v: Z) (outlen_v: Z) (numlen_v: Z) (sum: Z) (n: Z) (j: Z) (row_ptr: Z) (i: Z) (tpl: Z) (PreH1 : (((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) % ( 2 ) ) = 1)) (PreH2 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) <= 57)) (PreH3 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) >= 48)) (PreH4 : (j < n)) (PreH5 : (tpl = (LitMap (template_literal_113)))) (PreH6 : ((StringLength (template_literal_113)) = 56)) (PreH7 : (0 <= i)) (PreH8 : (i < lst_size_pre)) (PreH9 : (0 <= j)) (PreH10 : (j <= n)) (PreH11 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH12 : (n < INT_MAX)) (PreH13 : (0 <= sum)) (PreH14 : (sum <= j)) (PreH15 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH16 : ((Zlength (output_ptrs)) = i)) (PreH17 : (odd_count_state_113 rows i output_rows )) (PreH18 : (rows_well_formed_113 rows lst_size_pre )) (PreH19 : (problem_113_pre_z rows )) (PreH20 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH21 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> (Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0))
  **  ((( &( "numlen" ) )) # Int  |-> numlen_v)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.undef_full numbuf 32 )
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition odd_count_safety_wit_21 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (data: Z) (out: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (t_v: Z) (k_v: Z) (outlen_v: Z) (numlen_v: Z) (sum: Z) (n: Z) (j: Z) (row_ptr: Z) (i: Z) (tpl: Z) (PreH1 : (((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) % ( 2 ) ) = 1)) (PreH2 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) <= 57)) (PreH3 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) >= 48)) (PreH4 : (j < n)) (PreH5 : (tpl = (LitMap (template_literal_113)))) (PreH6 : ((StringLength (template_literal_113)) = 56)) (PreH7 : (0 <= i)) (PreH8 : (i < lst_size_pre)) (PreH9 : (0 <= j)) (PreH10 : (j <= n)) (PreH11 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH12 : (n < INT_MAX)) (PreH13 : (0 <= sum)) (PreH14 : (sum <= j)) (PreH15 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH16 : ((Zlength (output_ptrs)) = i)) (PreH17 : (odd_count_state_113 rows i output_rows )) (PreH18 : (rows_well_formed_113 rows lst_size_pre )) (PreH19 : (problem_113_pre_z rows )) (PreH20 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH21 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> (sum + 1 ))
  **  ((( &( "ch" ) )) # Int  |-> (Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0))
  **  ((( &( "numlen" ) )) # Int  |-> numlen_v)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.undef_full numbuf 32 )
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition odd_count_safety_wit_22 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (data: Z) (out: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (t_v: Z) (k_v: Z) (outlen_v: Z) (numlen_v: Z) (sum: Z) (n: Z) (j: Z) (row_ptr: Z) (i: Z) (tpl: Z) (PreH1 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) > 57)) (PreH2 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) >= 48)) (PreH3 : (j < n)) (PreH4 : (tpl = (LitMap (template_literal_113)))) (PreH5 : ((StringLength (template_literal_113)) = 56)) (PreH6 : (0 <= i)) (PreH7 : (i < lst_size_pre)) (PreH8 : (0 <= j)) (PreH9 : (j <= n)) (PreH10 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH11 : (n < INT_MAX)) (PreH12 : (0 <= sum)) (PreH13 : (sum <= j)) (PreH14 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH15 : ((Zlength (output_ptrs)) = i)) (PreH16 : (odd_count_state_113 rows i output_rows )) (PreH17 : (rows_well_formed_113 rows lst_size_pre )) (PreH18 : (problem_113_pre_z rows )) (PreH19 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH20 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> (Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0))
  **  ((( &( "numlen" ) )) # Int  |-> numlen_v)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.undef_full numbuf 32 )
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition odd_count_safety_wit_23 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (data: Z) (out: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (t_v: Z) (k_v: Z) (outlen_v: Z) (numlen_v: Z) (sum: Z) (n: Z) (j: Z) (row_ptr: Z) (i: Z) (tpl: Z) (PreH1 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) < 48)) (PreH2 : (j < n)) (PreH3 : (tpl = (LitMap (template_literal_113)))) (PreH4 : ((StringLength (template_literal_113)) = 56)) (PreH5 : (0 <= i)) (PreH6 : (i < lst_size_pre)) (PreH7 : (0 <= j)) (PreH8 : (j <= n)) (PreH9 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH10 : (n < INT_MAX)) (PreH11 : (0 <= sum)) (PreH12 : (sum <= j)) (PreH13 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH14 : ((Zlength (output_ptrs)) = i)) (PreH15 : (odd_count_state_113 rows i output_rows )) (PreH16 : (rows_well_formed_113 rows lst_size_pre )) (PreH17 : (problem_113_pre_z rows )) (PreH18 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH19 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> (Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0))
  **  ((( &( "numlen" ) )) # Int  |-> numlen_v)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.undef_full numbuf 32 )
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition odd_count_safety_wit_24 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (data: Z) (out: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (t_v: Z) (k_v: Z) (outlen_v: Z) (numlen_v: Z) (sum: Z) (n: Z) (j: Z) (row_ptr: Z) (i: Z) (tpl: Z) (PreH1 : (((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) % ( 2 ) ) <> 1)) (PreH2 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) <= 57)) (PreH3 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) >= 48)) (PreH4 : (j < n)) (PreH5 : (tpl = (LitMap (template_literal_113)))) (PreH6 : ((StringLength (template_literal_113)) = 56)) (PreH7 : (0 <= i)) (PreH8 : (i < lst_size_pre)) (PreH9 : (0 <= j)) (PreH10 : (j <= n)) (PreH11 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH12 : (n < INT_MAX)) (PreH13 : (0 <= sum)) (PreH14 : (sum <= j)) (PreH15 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH16 : ((Zlength (output_ptrs)) = i)) (PreH17 : (odd_count_state_113 rows i output_rows )) (PreH18 : (rows_well_formed_113 rows lst_size_pre )) (PreH19 : (problem_113_pre_z rows )) (PreH20 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH21 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> (Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0))
  **  ((( &( "numlen" ) )) # Int  |-> numlen_v)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.undef_full numbuf 32 )
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition odd_count_safety_wit_25 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (data: Z) (out: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (t_v: Z) (k_v: Z) (outlen_v: Z) (ch_v: Z) (sum: Z) (n: Z) (j: Z) (row_ptr: Z) (i: Z) (tpl: Z) (retval: Z) (PreH1 : (retval = (Zlength ((decimal_digits_113 (sum)))))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (0 <= ((StringLength (template_literal_113)) + 1 ))) (PreH4 : (j >= n)) (PreH5 : (tpl = (LitMap (template_literal_113)))) (PreH6 : ((StringLength (template_literal_113)) = 56)) (PreH7 : (0 <= i)) (PreH8 : (i < lst_size_pre)) (PreH9 : (0 <= j)) (PreH10 : (j <= n)) (PreH11 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH12 : (n < INT_MAX)) (PreH13 : (0 <= sum)) (PreH14 : (sum <= j)) (PreH15 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH16 : ((Zlength (output_ptrs)) = i)) (PreH17 : (odd_count_state_113 rows i output_rows )) (PreH18 : (rows_well_formed_113 rows lst_size_pre )) (PreH19 : (problem_113_pre_z rows )) (PreH20 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH21 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  (CharArray.full numbuf retval (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> retval)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((56 + (4 * (retval - 1 ) ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (56 + (4 * (retval - 1 ) ) )) ”
) \/
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (data: Z) (out: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (t_v: Z) (k_v: Z) (outlen_v: Z) (ch_v: Z) (sum: Z) (n: Z) (j: Z) (row_ptr: Z) (i: Z) (tpl: Z) (retval: Z) (PreH1 : (retval = (Zlength ((decimal_digits_113 (sum)))))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (0 <= ((StringLength (template_literal_113)) + 1 ))) (PreH4 : (j >= n)) (PreH5 : (tpl = (LitMap (template_literal_113)))) (PreH6 : ((StringLength (template_literal_113)) = 56)) (PreH7 : (0 <= i)) (PreH8 : (i < lst_size_pre)) (PreH9 : (0 <= j)) (PreH10 : (j <= n)) (PreH11 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH12 : (n < INT_MAX)) (PreH13 : (0 <= sum)) (PreH14 : (sum <= j)) (PreH15 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH16 : ((Zlength (output_ptrs)) = i)) (PreH17 : (odd_count_state_113 rows i output_rows )) (PreH18 : (rows_well_formed_113 rows lst_size_pre )) (PreH19 : (problem_113_pre_z rows )) (PreH20 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH21 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  (CharArray.full numbuf retval (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> retval)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((56 + (4 * (retval - 1 ) ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (56 + (4 * (retval - 1 ) ) )) ”
).

Definition odd_count_safety_wit_25_split_goal_1 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (data: Z) (out: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (t_v: Z) (k_v: Z) (outlen_v: Z) (ch_v: Z) (sum: Z) (n: Z) (j: Z) (row_ptr: Z) (i: Z) (tpl: Z) (retval: Z) (PreH1 : (retval = (Zlength ((decimal_digits_113 (sum)))))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (0 <= ((StringLength (template_literal_113)) + 1 ))) (PreH4 : (j >= n)) (PreH5 : (tpl = (LitMap (template_literal_113)))) (PreH6 : ((StringLength (template_literal_113)) = 56)) (PreH7 : (0 <= i)) (PreH8 : (i < lst_size_pre)) (PreH9 : (0 <= j)) (PreH10 : (j <= n)) (PreH11 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH12 : (n < INT_MAX)) (PreH13 : (0 <= sum)) (PreH14 : (sum <= j)) (PreH15 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH16 : ((Zlength (output_ptrs)) = i)) (PreH17 : (odd_count_state_113 rows i output_rows )) (PreH18 : (rows_well_formed_113 rows lst_size_pre )) (PreH19 : (problem_113_pre_z rows )) (PreH20 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH21 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  (CharArray.full numbuf retval (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> retval)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((56 + (4 * (retval - 1 ) ) ) <= INT_MAX) ”
.

Definition odd_count_safety_wit_25_split_goal_2 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (data: Z) (out: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (t_v: Z) (k_v: Z) (outlen_v: Z) (ch_v: Z) (sum: Z) (n: Z) (j: Z) (row_ptr: Z) (i: Z) (tpl: Z) (retval: Z) (PreH1 : (retval = (Zlength ((decimal_digits_113 (sum)))))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (0 <= ((StringLength (template_literal_113)) + 1 ))) (PreH4 : (j >= n)) (PreH5 : (tpl = (LitMap (template_literal_113)))) (PreH6 : ((StringLength (template_literal_113)) = 56)) (PreH7 : (0 <= i)) (PreH8 : (i < lst_size_pre)) (PreH9 : (0 <= j)) (PreH10 : (j <= n)) (PreH11 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH12 : (n < INT_MAX)) (PreH13 : (0 <= sum)) (PreH14 : (sum <= j)) (PreH15 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH16 : ((Zlength (output_ptrs)) = i)) (PreH17 : (odd_count_state_113 rows i output_rows )) (PreH18 : (rows_well_formed_113 rows lst_size_pre )) (PreH19 : (problem_113_pre_z rows )) (PreH20 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH21 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  (CharArray.full numbuf retval (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> retval)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((INT_MIN) <= (56 + (4 * (retval - 1 ) ) )) ”
.

Definition odd_count_safety_wit_26 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (data: Z) (out: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (t_v: Z) (k_v: Z) (outlen_v: Z) (ch_v: Z) (sum: Z) (n: Z) (j: Z) (row_ptr: Z) (i: Z) (tpl: Z) (retval: Z) (PreH1 : (retval = (Zlength ((decimal_digits_113 (sum)))))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (0 <= ((StringLength (template_literal_113)) + 1 ))) (PreH4 : (j >= n)) (PreH5 : (tpl = (LitMap (template_literal_113)))) (PreH6 : ((StringLength (template_literal_113)) = 56)) (PreH7 : (0 <= i)) (PreH8 : (i < lst_size_pre)) (PreH9 : (0 <= j)) (PreH10 : (j <= n)) (PreH11 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH12 : (n < INT_MAX)) (PreH13 : (0 <= sum)) (PreH14 : (sum <= j)) (PreH15 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH16 : ((Zlength (output_ptrs)) = i)) (PreH17 : (odd_count_state_113 rows i output_rows )) (PreH18 : (rows_well_formed_113 rows lst_size_pre )) (PreH19 : (problem_113_pre_z rows )) (PreH20 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH21 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  (CharArray.full numbuf retval (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> retval)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((4 * (retval - 1 ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (4 * (retval - 1 ) )) ”
) \/
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (data: Z) (out: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (t_v: Z) (k_v: Z) (outlen_v: Z) (ch_v: Z) (sum: Z) (n: Z) (j: Z) (row_ptr: Z) (i: Z) (tpl: Z) (retval: Z) (PreH1 : (retval = (Zlength ((decimal_digits_113 (sum)))))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (0 <= ((StringLength (template_literal_113)) + 1 ))) (PreH4 : (j >= n)) (PreH5 : (tpl = (LitMap (template_literal_113)))) (PreH6 : ((StringLength (template_literal_113)) = 56)) (PreH7 : (0 <= i)) (PreH8 : (i < lst_size_pre)) (PreH9 : (0 <= j)) (PreH10 : (j <= n)) (PreH11 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH12 : (n < INT_MAX)) (PreH13 : (0 <= sum)) (PreH14 : (sum <= j)) (PreH15 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH16 : ((Zlength (output_ptrs)) = i)) (PreH17 : (odd_count_state_113 rows i output_rows )) (PreH18 : (rows_well_formed_113 rows lst_size_pre )) (PreH19 : (problem_113_pre_z rows )) (PreH20 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH21 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  (CharArray.full numbuf retval (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> retval)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((4 * (retval - 1 ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (4 * (retval - 1 ) )) ”
).

Definition odd_count_safety_wit_26_split_goal_1 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (data: Z) (out: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (t_v: Z) (k_v: Z) (outlen_v: Z) (ch_v: Z) (sum: Z) (n: Z) (j: Z) (row_ptr: Z) (i: Z) (tpl: Z) (retval: Z) (PreH1 : (retval = (Zlength ((decimal_digits_113 (sum)))))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (0 <= ((StringLength (template_literal_113)) + 1 ))) (PreH4 : (j >= n)) (PreH5 : (tpl = (LitMap (template_literal_113)))) (PreH6 : ((StringLength (template_literal_113)) = 56)) (PreH7 : (0 <= i)) (PreH8 : (i < lst_size_pre)) (PreH9 : (0 <= j)) (PreH10 : (j <= n)) (PreH11 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH12 : (n < INT_MAX)) (PreH13 : (0 <= sum)) (PreH14 : (sum <= j)) (PreH15 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH16 : ((Zlength (output_ptrs)) = i)) (PreH17 : (odd_count_state_113 rows i output_rows )) (PreH18 : (rows_well_formed_113 rows lst_size_pre )) (PreH19 : (problem_113_pre_z rows )) (PreH20 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH21 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  (CharArray.full numbuf retval (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> retval)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((4 * (retval - 1 ) ) <= INT_MAX) ”
.

Definition odd_count_safety_wit_26_split_goal_2 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (data: Z) (out: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (t_v: Z) (k_v: Z) (outlen_v: Z) (ch_v: Z) (sum: Z) (n: Z) (j: Z) (row_ptr: Z) (i: Z) (tpl: Z) (retval: Z) (PreH1 : (retval = (Zlength ((decimal_digits_113 (sum)))))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (0 <= ((StringLength (template_literal_113)) + 1 ))) (PreH4 : (j >= n)) (PreH5 : (tpl = (LitMap (template_literal_113)))) (PreH6 : ((StringLength (template_literal_113)) = 56)) (PreH7 : (0 <= i)) (PreH8 : (i < lst_size_pre)) (PreH9 : (0 <= j)) (PreH10 : (j <= n)) (PreH11 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH12 : (n < INT_MAX)) (PreH13 : (0 <= sum)) (PreH14 : (sum <= j)) (PreH15 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH16 : ((Zlength (output_ptrs)) = i)) (PreH17 : (odd_count_state_113 rows i output_rows )) (PreH18 : (rows_well_formed_113 rows lst_size_pre )) (PreH19 : (problem_113_pre_z rows )) (PreH20 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH21 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  (CharArray.full numbuf retval (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> retval)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((INT_MIN) <= (4 * (retval - 1 ) )) ”
.

Definition odd_count_safety_wit_27 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (data: Z) (out: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (t_v: Z) (k_v: Z) (outlen_v: Z) (ch_v: Z) (sum: Z) (n: Z) (j: Z) (row_ptr: Z) (i: Z) (tpl: Z) (retval: Z) (PreH1 : (retval = (Zlength ((decimal_digits_113 (sum)))))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (0 <= ((StringLength (template_literal_113)) + 1 ))) (PreH4 : (j >= n)) (PreH5 : (tpl = (LitMap (template_literal_113)))) (PreH6 : ((StringLength (template_literal_113)) = 56)) (PreH7 : (0 <= i)) (PreH8 : (i < lst_size_pre)) (PreH9 : (0 <= j)) (PreH10 : (j <= n)) (PreH11 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH12 : (n < INT_MAX)) (PreH13 : (0 <= sum)) (PreH14 : (sum <= j)) (PreH15 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH16 : ((Zlength (output_ptrs)) = i)) (PreH17 : (odd_count_state_113 rows i output_rows )) (PreH18 : (rows_well_formed_113 rows lst_size_pre )) (PreH19 : (problem_113_pre_z rows )) (PreH20 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH21 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  (CharArray.full numbuf retval (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> retval)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((retval - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (retval - 1 )) ”
) \/
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (data: Z) (out: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (t_v: Z) (k_v: Z) (outlen_v: Z) (ch_v: Z) (sum: Z) (n: Z) (j: Z) (row_ptr: Z) (i: Z) (tpl: Z) (retval: Z) (PreH1 : (retval = (Zlength ((decimal_digits_113 (sum)))))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (0 <= ((StringLength (template_literal_113)) + 1 ))) (PreH4 : (j >= n)) (PreH5 : (tpl = (LitMap (template_literal_113)))) (PreH6 : ((StringLength (template_literal_113)) = 56)) (PreH7 : (0 <= i)) (PreH8 : (i < lst_size_pre)) (PreH9 : (0 <= j)) (PreH10 : (j <= n)) (PreH11 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH12 : (n < INT_MAX)) (PreH13 : (0 <= sum)) (PreH14 : (sum <= j)) (PreH15 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH16 : ((Zlength (output_ptrs)) = i)) (PreH17 : (odd_count_state_113 rows i output_rows )) (PreH18 : (rows_well_formed_113 rows lst_size_pre )) (PreH19 : (problem_113_pre_z rows )) (PreH20 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH21 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  (CharArray.full numbuf retval (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> retval)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((retval - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (retval - 1 )) ”
).

Definition odd_count_safety_wit_27_split_goal_1 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (data: Z) (out: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (t_v: Z) (k_v: Z) (outlen_v: Z) (ch_v: Z) (sum: Z) (n: Z) (j: Z) (row_ptr: Z) (i: Z) (tpl: Z) (retval: Z) (PreH1 : (retval = (Zlength ((decimal_digits_113 (sum)))))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (0 <= ((StringLength (template_literal_113)) + 1 ))) (PreH4 : (j >= n)) (PreH5 : (tpl = (LitMap (template_literal_113)))) (PreH6 : ((StringLength (template_literal_113)) = 56)) (PreH7 : (0 <= i)) (PreH8 : (i < lst_size_pre)) (PreH9 : (0 <= j)) (PreH10 : (j <= n)) (PreH11 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH12 : (n < INT_MAX)) (PreH13 : (0 <= sum)) (PreH14 : (sum <= j)) (PreH15 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH16 : ((Zlength (output_ptrs)) = i)) (PreH17 : (odd_count_state_113 rows i output_rows )) (PreH18 : (rows_well_formed_113 rows lst_size_pre )) (PreH19 : (problem_113_pre_z rows )) (PreH20 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH21 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  (CharArray.full numbuf retval (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> retval)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((retval - 1 ) <= INT_MAX) ”
.

Definition odd_count_safety_wit_27_split_goal_2 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (data: Z) (out: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (t_v: Z) (k_v: Z) (outlen_v: Z) (ch_v: Z) (sum: Z) (n: Z) (j: Z) (row_ptr: Z) (i: Z) (tpl: Z) (retval: Z) (PreH1 : (retval = (Zlength ((decimal_digits_113 (sum)))))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (0 <= ((StringLength (template_literal_113)) + 1 ))) (PreH4 : (j >= n)) (PreH5 : (tpl = (LitMap (template_literal_113)))) (PreH6 : ((StringLength (template_literal_113)) = 56)) (PreH7 : (0 <= i)) (PreH8 : (i < lst_size_pre)) (PreH9 : (0 <= j)) (PreH10 : (j <= n)) (PreH11 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH12 : (n < INT_MAX)) (PreH13 : (0 <= sum)) (PreH14 : (sum <= j)) (PreH15 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH16 : ((Zlength (output_ptrs)) = i)) (PreH17 : (odd_count_state_113 rows i output_rows )) (PreH18 : (rows_well_formed_113 rows lst_size_pre )) (PreH19 : (problem_113_pre_z rows )) (PreH20 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH21 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  (CharArray.full numbuf retval (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> retval)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((INT_MIN) <= (retval - 1 )) ”
.

Definition odd_count_safety_wit_28 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (data: Z) (out: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (t_v: Z) (k_v: Z) (outlen_v: Z) (ch_v: Z) (sum: Z) (n: Z) (j: Z) (row_ptr: Z) (i: Z) (tpl: Z) (retval: Z) (PreH1 : (retval = (Zlength ((decimal_digits_113 (sum)))))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (0 <= ((StringLength (template_literal_113)) + 1 ))) (PreH4 : (j >= n)) (PreH5 : (tpl = (LitMap (template_literal_113)))) (PreH6 : ((StringLength (template_literal_113)) = 56)) (PreH7 : (0 <= i)) (PreH8 : (i < lst_size_pre)) (PreH9 : (0 <= j)) (PreH10 : (j <= n)) (PreH11 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH12 : (n < INT_MAX)) (PreH13 : (0 <= sum)) (PreH14 : (sum <= j)) (PreH15 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH16 : ((Zlength (output_ptrs)) = i)) (PreH17 : (odd_count_state_113 rows i output_rows )) (PreH18 : (rows_well_formed_113 rows lst_size_pre )) (PreH19 : (problem_113_pre_z rows )) (PreH20 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH21 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  (CharArray.full numbuf retval (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> retval)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (56 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 56) ”
.

Definition odd_count_safety_wit_29 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (data: Z) (out: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (t_v: Z) (k_v: Z) (outlen_v: Z) (ch_v: Z) (sum: Z) (n: Z) (j: Z) (row_ptr: Z) (i: Z) (tpl: Z) (retval: Z) (PreH1 : (retval = (Zlength ((decimal_digits_113 (sum)))))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (0 <= ((StringLength (template_literal_113)) + 1 ))) (PreH4 : (j >= n)) (PreH5 : (tpl = (LitMap (template_literal_113)))) (PreH6 : ((StringLength (template_literal_113)) = 56)) (PreH7 : (0 <= i)) (PreH8 : (i < lst_size_pre)) (PreH9 : (0 <= j)) (PreH10 : (j <= n)) (PreH11 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH12 : (n < INT_MAX)) (PreH13 : (0 <= sum)) (PreH14 : (sum <= j)) (PreH15 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH16 : ((Zlength (output_ptrs)) = i)) (PreH17 : (odd_count_state_113 rows i output_rows )) (PreH18 : (rows_well_formed_113 rows lst_size_pre )) (PreH19 : (problem_113_pre_z rows )) (PreH20 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH21 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  (CharArray.full numbuf retval (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> retval)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (4 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 4) ”
.

Definition odd_count_safety_wit_30 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (data: Z) (out: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (t_v: Z) (k_v: Z) (outlen_v: Z) (ch_v: Z) (sum: Z) (n: Z) (j: Z) (row_ptr: Z) (i: Z) (tpl: Z) (retval: Z) (PreH1 : (retval = (Zlength ((decimal_digits_113 (sum)))))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (0 <= ((StringLength (template_literal_113)) + 1 ))) (PreH4 : (j >= n)) (PreH5 : (tpl = (LitMap (template_literal_113)))) (PreH6 : ((StringLength (template_literal_113)) = 56)) (PreH7 : (0 <= i)) (PreH8 : (i < lst_size_pre)) (PreH9 : (0 <= j)) (PreH10 : (j <= n)) (PreH11 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH12 : (n < INT_MAX)) (PreH13 : (0 <= sum)) (PreH14 : (sum <= j)) (PreH15 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH16 : ((Zlength (output_ptrs)) = i)) (PreH17 : (odd_count_state_113 rows i output_rows )) (PreH18 : (rows_well_formed_113 rows lst_size_pre )) (PreH19 : (problem_113_pre_z rows )) (PreH20 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH21 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  (CharArray.full numbuf retval (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> retval)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition odd_count_safety_wit_31 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (data: Z) (out: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (t_v: Z) (k_v: Z) (ch_v: Z) (sum: Z) (n: Z) (j: Z) (row_ptr: Z) (i: Z) (tpl: Z) (retval: Z) (PreH1 : (retval = (Zlength ((decimal_digits_113 (sum)))))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (0 <= ((StringLength (template_literal_113)) + 1 ))) (PreH4 : (j >= n)) (PreH5 : (tpl = (LitMap (template_literal_113)))) (PreH6 : ((StringLength (template_literal_113)) = 56)) (PreH7 : (0 <= i)) (PreH8 : (i < lst_size_pre)) (PreH9 : (0 <= j)) (PreH10 : (j <= n)) (PreH11 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH12 : (n < INT_MAX)) (PreH13 : (0 <= sum)) (PreH14 : (sum <= j)) (PreH15 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH16 : ((Zlength (output_ptrs)) = i)) (PreH17 : (odd_count_state_113 rows i output_rows )) (PreH18 : (rows_well_formed_113 rows lst_size_pre )) (PreH19 : (problem_113_pre_z rows )) (PreH20 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH21 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  ((( &( "row_out" ) )) # Ptr  |->_)
  **  (CharArray.full numbuf retval (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> retval)
  **  ((( &( "outlen" ) )) # Int  |-> (56 + (4 * (retval - 1 ) ) ))
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (((56 + (4 * (retval - 1 ) ) ) + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((56 + (4 * (retval - 1 ) ) ) + 1 )) ”
) \/
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (data: Z) (out: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (t_v: Z) (k_v: Z) (ch_v: Z) (sum: Z) (n: Z) (j: Z) (row_ptr: Z) (i: Z) (tpl: Z) (retval: Z) (PreH1 : (retval = (Zlength ((decimal_digits_113 (sum)))))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (0 <= ((StringLength (template_literal_113)) + 1 ))) (PreH4 : (j >= n)) (PreH5 : (tpl = (LitMap (template_literal_113)))) (PreH6 : ((StringLength (template_literal_113)) = 56)) (PreH7 : (0 <= i)) (PreH8 : (i < lst_size_pre)) (PreH9 : (0 <= j)) (PreH10 : (j <= n)) (PreH11 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH12 : (n < INT_MAX)) (PreH13 : (0 <= sum)) (PreH14 : (sum <= j)) (PreH15 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH16 : ((Zlength (output_ptrs)) = i)) (PreH17 : (odd_count_state_113 rows i output_rows )) (PreH18 : (rows_well_formed_113 rows lst_size_pre )) (PreH19 : (problem_113_pre_z rows )) (PreH20 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH21 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  ((( &( "row_out" ) )) # Ptr  |->_)
  **  (CharArray.full numbuf retval (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> retval)
  **  ((( &( "outlen" ) )) # Int  |-> (56 + (4 * (retval - 1 ) ) ))
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (((56 + (4 * (retval - 1 ) ) ) + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((56 + (4 * (retval - 1 ) ) ) + 1 )) ”
).

Definition odd_count_safety_wit_31_split_goal_1 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (data: Z) (out: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (t_v: Z) (k_v: Z) (ch_v: Z) (sum: Z) (n: Z) (j: Z) (row_ptr: Z) (i: Z) (tpl: Z) (retval: Z) (PreH1 : (retval = (Zlength ((decimal_digits_113 (sum)))))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (0 <= ((StringLength (template_literal_113)) + 1 ))) (PreH4 : (j >= n)) (PreH5 : (tpl = (LitMap (template_literal_113)))) (PreH6 : ((StringLength (template_literal_113)) = 56)) (PreH7 : (0 <= i)) (PreH8 : (i < lst_size_pre)) (PreH9 : (0 <= j)) (PreH10 : (j <= n)) (PreH11 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH12 : (n < INT_MAX)) (PreH13 : (0 <= sum)) (PreH14 : (sum <= j)) (PreH15 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH16 : ((Zlength (output_ptrs)) = i)) (PreH17 : (odd_count_state_113 rows i output_rows )) (PreH18 : (rows_well_formed_113 rows lst_size_pre )) (PreH19 : (problem_113_pre_z rows )) (PreH20 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH21 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  ((( &( "row_out" ) )) # Ptr  |->_)
  **  (CharArray.full numbuf retval (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> retval)
  **  ((( &( "outlen" ) )) # Int  |-> (56 + (4 * (retval - 1 ) ) ))
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (((56 + (4 * (retval - 1 ) ) ) + 1 ) <= INT_MAX) ”
.

Definition odd_count_safety_wit_31_split_goal_2 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (data: Z) (out: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (t_v: Z) (k_v: Z) (ch_v: Z) (sum: Z) (n: Z) (j: Z) (row_ptr: Z) (i: Z) (tpl: Z) (retval: Z) (PreH1 : (retval = (Zlength ((decimal_digits_113 (sum)))))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (0 <= ((StringLength (template_literal_113)) + 1 ))) (PreH4 : (j >= n)) (PreH5 : (tpl = (LitMap (template_literal_113)))) (PreH6 : ((StringLength (template_literal_113)) = 56)) (PreH7 : (0 <= i)) (PreH8 : (i < lst_size_pre)) (PreH9 : (0 <= j)) (PreH10 : (j <= n)) (PreH11 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH12 : (n < INT_MAX)) (PreH13 : (0 <= sum)) (PreH14 : (sum <= j)) (PreH15 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH16 : ((Zlength (output_ptrs)) = i)) (PreH17 : (odd_count_state_113 rows i output_rows )) (PreH18 : (rows_well_formed_113 rows lst_size_pre )) (PreH19 : (problem_113_pre_z rows )) (PreH20 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH21 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  ((( &( "row_out" ) )) # Ptr  |->_)
  **  (CharArray.full numbuf retval (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> retval)
  **  ((( &( "outlen" ) )) # Int  |-> (56 + (4 * (retval - 1 ) ) ))
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((INT_MIN) <= ((56 + (4 * (retval - 1 ) ) ) + 1 )) ”
.

Definition odd_count_safety_wit_32 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (data: Z) (out: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (t_v: Z) (k_v: Z) (ch_v: Z) (sum: Z) (n: Z) (j: Z) (row_ptr: Z) (i: Z) (tpl: Z) (retval: Z) (PreH1 : (retval = (Zlength ((decimal_digits_113 (sum)))))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (0 <= ((StringLength (template_literal_113)) + 1 ))) (PreH4 : (j >= n)) (PreH5 : (tpl = (LitMap (template_literal_113)))) (PreH6 : ((StringLength (template_literal_113)) = 56)) (PreH7 : (0 <= i)) (PreH8 : (i < lst_size_pre)) (PreH9 : (0 <= j)) (PreH10 : (j <= n)) (PreH11 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH12 : (n < INT_MAX)) (PreH13 : (0 <= sum)) (PreH14 : (sum <= j)) (PreH15 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH16 : ((Zlength (output_ptrs)) = i)) (PreH17 : (odd_count_state_113 rows i output_rows )) (PreH18 : (rows_well_formed_113 rows lst_size_pre )) (PreH19 : (problem_113_pre_z rows )) (PreH20 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH21 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  ((( &( "row_out" ) )) # Ptr  |->_)
  **  (CharArray.full numbuf retval (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> retval)
  **  ((( &( "outlen" ) )) # Int  |-> (56 + (4 * (retval - 1 ) ) ))
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition odd_count_safety_wit_33 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (data: Z) (out: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (t_v: Z) (k_v: Z) (ch_v: Z) (sum: Z) (n: Z) (j: Z) (row_ptr: Z) (i: Z) (tpl: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (0 <= 1)) (PreH3 : (0 <= retval)) (PreH4 : (retval = (Zlength ((decimal_digits_113 (sum)))))) (PreH5 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH6 : (0 <= ((StringLength (template_literal_113)) + 1 ))) (PreH7 : (j >= n)) (PreH8 : (tpl = (LitMap (template_literal_113)))) (PreH9 : ((StringLength (template_literal_113)) = 56)) (PreH10 : (0 <= i)) (PreH11 : (i < lst_size_pre)) (PreH12 : (0 <= j)) (PreH13 : (j <= n)) (PreH14 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH15 : (n < INT_MAX)) (PreH16 : (0 <= sum)) (PreH17 : (sum <= j)) (PreH18 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH19 : ((Zlength (output_ptrs)) = i)) (PreH20 : (odd_count_state_113 rows i output_rows )) (PreH21 : (rows_well_formed_113 rows lst_size_pre )) (PreH22 : (problem_113_pre_z rows )) (PreH23 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH24 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  (CharArray.undef_full retval_2 ((56 + (4 * (retval - 1 ) ) ) + 1 ) )
  **  ((( &( "row_out" ) )) # Ptr  |-> retval_2)
  **  (CharArray.full numbuf retval (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> retval)
  **  ((( &( "outlen" ) )) # Int  |-> (56 + (4 * (retval - 1 ) ) ))
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition odd_count_safety_wit_34 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (data: Z) (out: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (t_v: Z) (ch_v: Z) (sum: Z) (n: Z) (j: Z) (row_ptr: Z) (i: Z) (tpl: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (0 <= 1)) (PreH3 : (0 <= retval)) (PreH4 : (retval = (Zlength ((decimal_digits_113 (sum)))))) (PreH5 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH6 : (0 <= ((StringLength (template_literal_113)) + 1 ))) (PreH7 : (j >= n)) (PreH8 : (tpl = (LitMap (template_literal_113)))) (PreH9 : ((StringLength (template_literal_113)) = 56)) (PreH10 : (0 <= i)) (PreH11 : (i < lst_size_pre)) (PreH12 : (0 <= j)) (PreH13 : (j <= n)) (PreH14 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH15 : (n < INT_MAX)) (PreH16 : (0 <= sum)) (PreH17 : (sum <= j)) (PreH18 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH19 : ((Zlength (output_ptrs)) = i)) (PreH20 : (odd_count_state_113 rows i output_rows )) (PreH21 : (rows_well_formed_113 rows lst_size_pre )) (PreH22 : (problem_113_pre_z rows )) (PreH23 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH24 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  (CharArray.undef_full retval_2 ((56 + (4 * (retval - 1 ) ) ) + 1 ) )
  **  ((( &( "row_out" ) )) # Ptr  |-> retval_2)
  **  (CharArray.full numbuf retval (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> retval)
  **  ((( &( "outlen" ) )) # Int  |-> (56 + (4 * (retval - 1 ) ) ))
  **  ((( &( "k" ) )) # Int  |-> 0)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition odd_count_safety_wit_35 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (row_out: Z) (data: Z) (out: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (ch_v: Z) (k: Z) (out_content: (@list Z)) (outlen: Z) (sum: Z) (numlen: Z) (t: Z) (n_v: Z) (row_ptr: Z) (i: Z) (tpl: Z) (PreH1 : (tpl = (LitMap (template_literal_113)))) (PreH2 : (0 <= i)) (PreH3 : (i < lst_size_pre)) (PreH4 : (0 <= t)) (PreH5 : (t <= 56)) (PreH6 : ((StringLength (template_literal_113)) = 56)) (PreH7 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH8 : (outlen = (52 + (4 * numlen ) ))) (PreH9 : (1 <= numlen)) (PreH10 : (numlen < 31)) (PreH11 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH12 : (template_fill_state_113 t (decimal_digits_113 (sum)) k out_content )) (PreH13 : (k <= outlen)) (PreH14 : ((Zlength (output_ptrs)) = i)) (PreH15 : (odd_count_state_113 rows i output_rows )) (PreH16 : (rows_well_formed_113 rows lst_size_pre )) (PreH17 : (problem_113_pre_z rows )) (PreH18 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH19 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out)
  **  (CharArray.full row_out k out_content )
  **  (CharArray.undef_seg row_out k (outlen + 1 ) )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (56 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 56) ”
.

Definition odd_count_safety_wit_36 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (row_out: Z) (data: Z) (out: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (k: Z) (out_content: (@list Z)) (outlen: Z) (sum: Z) (numlen: Z) (t: Z) (n_v: Z) (row_ptr: Z) (i: Z) (tpl: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH2 : (0 <= 1)) (PreH3 : (0 <= numlen)) (PreH4 : (0 <= k)) (PreH5 : (t < 56)) (PreH6 : (tpl = (LitMap (template_literal_113)))) (PreH7 : (0 <= i)) (PreH8 : (i < lst_size_pre)) (PreH9 : (0 <= t)) (PreH10 : (t <= 56)) (PreH11 : ((StringLength (template_literal_113)) = 56)) (PreH12 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH13 : (outlen = (52 + (4 * numlen ) ))) (PreH14 : (1 <= numlen)) (PreH15 : (numlen < 31)) (PreH16 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH17 : (template_fill_state_113 t (decimal_digits_113 (sum)) k out_content )) (PreH18 : (k <= outlen)) (PreH19 : ((Zlength (output_ptrs)) = i)) (PreH20 : (odd_count_state_113 rows i output_rows )) (PreH21 : (rows_well_formed_113 rows lst_size_pre )) (PreH22 : (problem_113_pre_z rows )) (PreH23 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH24 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "ch" ) )) # Int  |-> (Znth t (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0))
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out)
  **  (CharArray.full row_out k out_content )
  **  (CharArray.undef_seg row_out k (outlen + 1 ) )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (105 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 105) ”
.

Definition odd_count_safety_wit_37 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_content: (@list Z)) (row_ptr: Z) (n_v: Z) (tpl: Z) (i: Z) (t: Z) (ch: Z) (numlen: Z) (sum: Z) (outlen: Z) (k: Z) (out: Z) (data: Z) (row_out: Z) (numbuf: Z) (retval: Z) (PreH1 : (retval = (row_out + (k * sizeof(CHAR) ) ))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (0 <= ((StringLength (template_literal_113)) + 1 ))) (PreH4 : (0 <= 1)) (PreH5 : (0 <= k)) (PreH6 : (tpl = (LitMap (template_literal_113)))) (PreH7 : ((StringLength (template_literal_113)) = 56)) (PreH8 : (0 <= i)) (PreH9 : (i < lst_size_pre)) (PreH10 : (0 <= t)) (PreH11 : (t < 56)) (PreH12 : (ch = 105)) (PreH13 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH14 : (outlen = (52 + (4 * numlen ) ))) (PreH15 : (1 <= numlen)) (PreH16 : (numlen < 31)) (PreH17 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH18 : (template_fill_state_113 t (decimal_digits_113 (sum)) k out_content )) (PreH19 : (k <= outlen)) (PreH20 : ((Zlength (output_ptrs)) = i)) (PreH21 : (odd_count_state_113 rows i output_rows )) (PreH22 : (rows_well_formed_113 rows lst_size_pre )) (PreH23 : (problem_113_pre_z rows )) (PreH24 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH25 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  (CharArray.full (row_out + (k * sizeof(CHAR) ) ) numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out)
  **  (CharArray.full row_out k out_content )
  **  (CharArray.undef_seg row_out (k + numlen ) (outlen + 1 ) )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((k + numlen ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + numlen )) ”
.

Definition odd_count_safety_wit_38 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (row_out: Z) (data: Z) (out: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (k: Z) (out_content: (@list Z)) (outlen: Z) (sum: Z) (numlen: Z) (t: Z) (n_v: Z) (row_ptr: Z) (i: Z) (tpl: Z) (PreH1 : (0 <= ((StringLength (template_literal_113)) + 1 ))) (PreH2 : ((Znth t (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0) <> 105)) (PreH3 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH4 : (0 <= 1)) (PreH5 : (0 <= numlen)) (PreH6 : (0 <= k)) (PreH7 : (t < 56)) (PreH8 : (tpl = (LitMap (template_literal_113)))) (PreH9 : (0 <= i)) (PreH10 : (i < lst_size_pre)) (PreH11 : (0 <= t)) (PreH12 : (t <= 56)) (PreH13 : ((StringLength (template_literal_113)) = 56)) (PreH14 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH15 : (outlen = (52 + (4 * numlen ) ))) (PreH16 : (1 <= numlen)) (PreH17 : (numlen < 31)) (PreH18 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH19 : (template_fill_state_113 t (decimal_digits_113 (sum)) k out_content )) (PreH20 : (k <= outlen)) (PreH21 : ((Zlength (output_ptrs)) = i)) (PreH22 : (odd_count_state_113 rows i output_rows )) (PreH23 : (rows_well_formed_113 rows lst_size_pre )) (PreH24 : (problem_113_pre_z rows )) (PreH25 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH26 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  (CharArray.full row_out (k + 1 ) (app (out_content) ((cons ((signed_last_nbits ((Znth t (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0)) (8))) ((@nil Z))))) )
  **  (CharArray.undef_seg row_out (k + 1 ) (outlen + 1 ) )
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "ch" ) )) # Int  |-> (Znth t (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0))
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition odd_count_safety_wit_39 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (row_out: Z) (data: Z) (out: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (k: Z) (out_content: (@list Z)) (outlen: Z) (sum: Z) (numlen: Z) (t: Z) (n_v: Z) (row_ptr: Z) (i: Z) (tpl: Z) (PreH1 : (0 <= ((StringLength (template_literal_113)) + 1 ))) (PreH2 : ((Znth t (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0) <> 105)) (PreH3 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH4 : (0 <= 1)) (PreH5 : (0 <= numlen)) (PreH6 : (0 <= k)) (PreH7 : (t < 56)) (PreH8 : (tpl = (LitMap (template_literal_113)))) (PreH9 : (0 <= i)) (PreH10 : (i < lst_size_pre)) (PreH11 : (0 <= t)) (PreH12 : (t <= 56)) (PreH13 : ((StringLength (template_literal_113)) = 56)) (PreH14 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH15 : (outlen = (52 + (4 * numlen ) ))) (PreH16 : (1 <= numlen)) (PreH17 : (numlen < 31)) (PreH18 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH19 : (template_fill_state_113 t (decimal_digits_113 (sum)) k out_content )) (PreH20 : (k <= outlen)) (PreH21 : ((Zlength (output_ptrs)) = i)) (PreH22 : (odd_count_state_113 rows i output_rows )) (PreH23 : (rows_well_formed_113 rows lst_size_pre )) (PreH24 : (problem_113_pre_z rows )) (PreH25 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH26 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  (CharArray.full row_out (k + 1 ) (app (out_content) ((cons ((signed_last_nbits ((Znth t (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0)) (8))) ((@nil Z))))) )
  **  (CharArray.undef_seg row_out (k + 1 ) (outlen + 1 ) )
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "ch" ) )) # Int  |-> (Znth t (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0))
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition odd_count_safety_wit_40 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_content: (@list Z)) (row_ptr: Z) (n_v: Z) (tpl: Z) (i: Z) (t: Z) (ch: Z) (numlen: Z) (sum: Z) (outlen: Z) (k: Z) (out: Z) (data: Z) (row_out: Z) (numbuf: Z) (retval: Z) (PreH1 : (retval = (row_out + (k * sizeof(CHAR) ) ))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (0 <= ((StringLength (template_literal_113)) + 1 ))) (PreH4 : (0 <= 1)) (PreH5 : (0 <= k)) (PreH6 : (tpl = (LitMap (template_literal_113)))) (PreH7 : ((StringLength (template_literal_113)) = 56)) (PreH8 : (0 <= i)) (PreH9 : (i < lst_size_pre)) (PreH10 : (0 <= t)) (PreH11 : (t < 56)) (PreH12 : (ch = 105)) (PreH13 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH14 : (outlen = (52 + (4 * numlen ) ))) (PreH15 : (1 <= numlen)) (PreH16 : (numlen < 31)) (PreH17 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH18 : (template_fill_state_113 t (decimal_digits_113 (sum)) k out_content )) (PreH19 : (k <= outlen)) (PreH20 : ((Zlength (output_ptrs)) = i)) (PreH21 : (odd_count_state_113 rows i output_rows )) (PreH22 : (rows_well_formed_113 rows lst_size_pre )) (PreH23 : (problem_113_pre_z rows )) (PreH24 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH25 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  (CharArray.full (row_out + (k * sizeof(CHAR) ) ) numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> (k + numlen ))
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out)
  **  (CharArray.full row_out k out_content )
  **  (CharArray.undef_seg row_out (k + numlen ) (outlen + 1 ) )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((t + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (t + 1 )) ”
.

Definition odd_count_safety_wit_41 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_content: (@list Z)) (row_ptr: Z) (n_v: Z) (tpl: Z) (i: Z) (t: Z) (ch: Z) (numlen: Z) (sum: Z) (outlen: Z) (k: Z) (out: Z) (data: Z) (row_out: Z) (numbuf: Z) (retval: Z) (PreH1 : (retval = (row_out + (k * sizeof(CHAR) ) ))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (0 <= ((StringLength (template_literal_113)) + 1 ))) (PreH4 : (0 <= 1)) (PreH5 : (0 <= k)) (PreH6 : (tpl = (LitMap (template_literal_113)))) (PreH7 : ((StringLength (template_literal_113)) = 56)) (PreH8 : (0 <= i)) (PreH9 : (i < lst_size_pre)) (PreH10 : (0 <= t)) (PreH11 : (t < 56)) (PreH12 : (ch = 105)) (PreH13 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH14 : (outlen = (52 + (4 * numlen ) ))) (PreH15 : (1 <= numlen)) (PreH16 : (numlen < 31)) (PreH17 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH18 : (template_fill_state_113 t (decimal_digits_113 (sum)) k out_content )) (PreH19 : (k <= outlen)) (PreH20 : ((Zlength (output_ptrs)) = i)) (PreH21 : (odd_count_state_113 rows i output_rows )) (PreH22 : (rows_well_formed_113 rows lst_size_pre )) (PreH23 : (problem_113_pre_z rows )) (PreH24 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH25 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  (CharArray.full (row_out + (k * sizeof(CHAR) ) ) numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> (k + numlen ))
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out)
  **  (CharArray.full row_out k out_content )
  **  (CharArray.undef_seg row_out (k + numlen ) (outlen + 1 ) )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition odd_count_safety_wit_42 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (row_out: Z) (data: Z) (out: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (k: Z) (out_content: (@list Z)) (outlen: Z) (sum: Z) (numlen: Z) (t: Z) (n_v: Z) (row_ptr: Z) (i: Z) (tpl: Z) (PreH1 : (0 <= ((StringLength (template_literal_113)) + 1 ))) (PreH2 : ((Znth t (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0) <> 105)) (PreH3 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH4 : (0 <= 1)) (PreH5 : (0 <= numlen)) (PreH6 : (0 <= k)) (PreH7 : (t < 56)) (PreH8 : (tpl = (LitMap (template_literal_113)))) (PreH9 : (0 <= i)) (PreH10 : (i < lst_size_pre)) (PreH11 : (0 <= t)) (PreH12 : (t <= 56)) (PreH13 : ((StringLength (template_literal_113)) = 56)) (PreH14 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH15 : (outlen = (52 + (4 * numlen ) ))) (PreH16 : (1 <= numlen)) (PreH17 : (numlen < 31)) (PreH18 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH19 : (template_fill_state_113 t (decimal_digits_113 (sum)) k out_content )) (PreH20 : (k <= outlen)) (PreH21 : ((Zlength (output_ptrs)) = i)) (PreH22 : (odd_count_state_113 rows i output_rows )) (PreH23 : (rows_well_formed_113 rows lst_size_pre )) (PreH24 : (problem_113_pre_z rows )) (PreH25 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH26 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  (CharArray.full row_out (k + 1 ) (app (out_content) ((cons ((signed_last_nbits ((Znth t (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0)) (8))) ((@nil Z))))) )
  **  (CharArray.undef_seg row_out (k + 1 ) (outlen + 1 ) )
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  ((( &( "ch" ) )) # Int  |-> (Znth t (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0))
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((t + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (t + 1 )) ”
.

Definition odd_count_safety_wit_43 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (row_out: Z) (data: Z) (out: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (k: Z) (out_content: (@list Z)) (outlen: Z) (sum: Z) (numlen: Z) (t: Z) (n_v: Z) (row_ptr: Z) (i: Z) (tpl: Z) (PreH1 : (0 <= ((StringLength (template_literal_113)) + 1 ))) (PreH2 : ((Znth t (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0) <> 105)) (PreH3 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH4 : (0 <= 1)) (PreH5 : (0 <= numlen)) (PreH6 : (0 <= k)) (PreH7 : (t < 56)) (PreH8 : (tpl = (LitMap (template_literal_113)))) (PreH9 : (0 <= i)) (PreH10 : (i < lst_size_pre)) (PreH11 : (0 <= t)) (PreH12 : (t <= 56)) (PreH13 : ((StringLength (template_literal_113)) = 56)) (PreH14 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH15 : (outlen = (52 + (4 * numlen ) ))) (PreH16 : (1 <= numlen)) (PreH17 : (numlen < 31)) (PreH18 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH19 : (template_fill_state_113 t (decimal_digits_113 (sum)) k out_content )) (PreH20 : (k <= outlen)) (PreH21 : ((Zlength (output_ptrs)) = i)) (PreH22 : (odd_count_state_113 rows i output_rows )) (PreH23 : (rows_well_formed_113 rows lst_size_pre )) (PreH24 : (problem_113_pre_z rows )) (PreH25 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH26 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  (CharArray.full row_out (k + 1 ) (app (out_content) ((cons ((signed_last_nbits ((Znth t (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0)) (8))) ((@nil Z))))) )
  **  (CharArray.undef_seg row_out (k + 1 ) (outlen + 1 ) )
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> (k + 1 ))
  **  ((( &( "ch" ) )) # Int  |-> (Znth t (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0))
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out)
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition odd_count_safety_wit_44 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (row_out: Z) (data: Z) (out: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (ch_v: Z) (k: Z) (out_content: (@list Z)) (outlen: Z) (sum: Z) (numlen: Z) (t: Z) (n_v: Z) (row_ptr: Z) (i: Z) (tpl: Z) (PreH1 : (t >= 56)) (PreH2 : (tpl = (LitMap (template_literal_113)))) (PreH3 : (0 <= i)) (PreH4 : (i < lst_size_pre)) (PreH5 : (0 <= t)) (PreH6 : (t <= 56)) (PreH7 : ((StringLength (template_literal_113)) = 56)) (PreH8 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH9 : (outlen = (52 + (4 * numlen ) ))) (PreH10 : (1 <= numlen)) (PreH11 : (numlen < 31)) (PreH12 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH13 : (template_fill_state_113 t (decimal_digits_113 (sum)) k out_content )) (PreH14 : (k <= outlen)) (PreH15 : ((Zlength (output_ptrs)) = i)) (PreH16 : (odd_count_state_113 rows i output_rows )) (PreH17 : (rows_well_formed_113 rows lst_size_pre )) (PreH18 : (problem_113_pre_z rows )) (PreH19 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH20 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out)
  **  (CharArray.full row_out k out_content )
  **  (CharArray.undef_seg row_out k (outlen + 1 ) )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition odd_count_safety_wit_45 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (row_out: Z) (data: Z) (out: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (ch_v: Z) (k: Z) (out_content: (@list Z)) (outlen: Z) (sum: Z) (numlen: Z) (t: Z) (n_v: Z) (row_ptr: Z) (i: Z) (tpl: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (0 <= ((StringLength (template_literal_113)) + 1 ))) (PreH4 : (0 <= 1)) (PreH5 : (0 <= numlen)) (PreH6 : (0 <= k)) (PreH7 : (t >= 56)) (PreH8 : (tpl = (LitMap (template_literal_113)))) (PreH9 : (0 <= i)) (PreH10 : (i < lst_size_pre)) (PreH11 : (0 <= t)) (PreH12 : (t <= 56)) (PreH13 : ((StringLength (template_literal_113)) = 56)) (PreH14 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH15 : (outlen = (52 + (4 * numlen ) ))) (PreH16 : (1 <= numlen)) (PreH17 : (numlen < 31)) (PreH18 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH19 : (template_fill_state_113 t (decimal_digits_113 (sum)) k out_content )) (PreH20 : (k <= outlen)) (PreH21 : ((Zlength (output_ptrs)) = i)) (PreH22 : (odd_count_state_113 rows i output_rows )) (PreH23 : (rows_well_formed_113 rows lst_size_pre )) (PreH24 : (problem_113_pre_z rows )) (PreH25 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH26 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  (PtrArray.seg data 0 (i + 1 ) (app (output_ptrs) ((cons (row_out) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (i + 1 ) lst_size_pre )
  **  (CharArray.full row_out (k + 1 ) (app (out_content) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg row_out (k + 1 ) (outlen + 1 ) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition odd_count_entail_wit_1 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : ((LitMap (template_literal_113)) = (LitMap (template_literal_113)))) (PreH2 : (retval_3 <> 0)) (PreH3 : (retval_2 <> 0)) (PreH4 : (retval <> 0)) (PreH5 : (0 <= lst_size_pre)) (PreH6 : (lst_size_pre <= 100)) (PreH7 : (rows_well_formed_113 rows lst_size_pre )) (PreH8 : forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p_3) (rows)))))))) + 1 ) < 32))) (PreH9 : forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_4) (rows)))))) < INT_MAX))) (PreH10 : (problem_113_pre_z rows )) ,
  (CharArray.full (LitMap (template_literal_113)) ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
  **  (CharArray.undef_full retval_3 32 )
  **  (PtrArray.undef_full retval_2 lst_size_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.full lst_pre lst_size_pre rows )
|--
  EX (output_rows: (@list (@list Z)))  (output_ptrs: (@list Z)) ,
  “ ((LitMap (template_literal_113)) = (LitMap (template_literal_113))) ” 
  &&  “ ((StringLength (template_literal_113)) = 56) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ ((Zlength (output_ptrs)) = 0) ” 
  &&  “ (odd_count_state_113 rows 0 output_rows ) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.full lst_pre lst_size_pre rows )
  **  (PtrArray.seg retval_2 0 0 output_ptrs )
  **  (PtrArray.undef_seg retval_2 0 lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.undef_full retval_3 32 )
  **  (CharArray.full (LitMap (template_literal_113)) ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
) \/
(
forall (lst_size_pre: Z) (rows: (@list (@list Z))) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (0 <= lst_size_pre)) (PreH5 : (lst_size_pre <= 100)) (PreH6 : (rows_well_formed_113 rows lst_size_pre )) (PreH7 : forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p_3) (rows)))))))) + 1 ) < 32))) (PreH8 : forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_4) (rows)))))) < INT_MAX))) (PreH9 : (problem_113_pre_z rows )) ,
  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
  **  (CharArray.undef_full retval_3 32 )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ ((StringLength (template_literal_113)) = 56) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ ((Zlength ((@nil Z))) = 0) ” 
  &&  “ (odd_count_state_113 rows 0 output_rows ) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ”
  &&  (odd_count_rows_heap_113 (@nil Z) output_rows )
  **  (CharArray.undef_full retval_3 32 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
).

Definition odd_count_entail_wit_2 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (data: Z) (out: Z) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (i: Z) (tpl: Z) (row_ptr: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < lst_size_pre)) (PreH5 : (0 <= ((StringLength (template_literal_113)) + 1 ))) (PreH6 : (i < lst_size_pre)) (PreH7 : (tpl = (LitMap (template_literal_113)))) (PreH8 : ((StringLength (template_literal_113)) = 56)) (PreH9 : (0 <= i)) (PreH10 : (i <= lst_size_pre)) (PreH11 : ((Zlength (output_ptrs_2)) = i)) (PreH12 : (odd_count_state_113 rows i output_rows_2 )) (PreH13 : (rows_well_formed_113 rows lst_size_pre )) (PreH14 : (problem_113_pre_z rows )) (PreH15 : forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p_3) (rows)))))))) + 1 ) < 32))) (PreH16 : forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_4) (rows)))))) < INT_MAX))) ,
  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs_2 )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.undef_full numbuf 32 )
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  EX (output_rows: (@list (@list Z)))  (output_ptrs: (@list Z)) ,
  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ ((StringLength (template_literal_113)) = 56) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (retval < INT_MAX) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (0))) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
) \/
(
forall (lst_size_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (i: Z) (tpl: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (0 <= i)) (PreH4 : (i < lst_size_pre)) (PreH5 : (0 <= ((StringLength (template_literal_113)) + 1 ))) (PreH6 : (i < lst_size_pre)) (PreH7 : (tpl = (LitMap (template_literal_113)))) (PreH8 : ((StringLength (template_literal_113)) = 56)) (PreH9 : (0 <= i)) (PreH10 : (i <= lst_size_pre)) (PreH11 : ((Zlength (output_ptrs_2)) = i)) (PreH12 : (odd_count_state_113 rows i output_rows_2 )) (PreH13 : (rows_well_formed_113 rows lst_size_pre )) (PreH14 : (problem_113_pre_z rows )) (PreH15 : forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p_3) (rows)))))))) + 1 ) < 32))) (PreH16 : forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_4) (rows)))))) < INT_MAX))) ,
  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ ((StringLength (template_literal_113)) = 56) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (retval < INT_MAX) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (0))) ” 
  &&  “ ((Zlength (output_ptrs_2)) = i) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ”
  &&  (odd_count_rows_heap_113 output_ptrs_2 output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
).

Definition odd_count_entail_wit_3_1 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (data: Z) (out: Z) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (sum: Z) (n: Z) (j: Z) (row_ptr: Z) (i: Z) (tpl: Z) (PreH1 : (((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) % ( 2 ) ) = 1)) (PreH2 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) <= 57)) (PreH3 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) >= 48)) (PreH4 : (j < n)) (PreH5 : (tpl = (LitMap (template_literal_113)))) (PreH6 : ((StringLength (template_literal_113)) = 56)) (PreH7 : (0 <= i)) (PreH8 : (i < lst_size_pre)) (PreH9 : (0 <= j)) (PreH10 : (j <= n)) (PreH11 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH12 : (n < INT_MAX)) (PreH13 : (0 <= sum)) (PreH14 : (sum <= j)) (PreH15 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH16 : ((Zlength (output_ptrs_2)) = i)) (PreH17 : (odd_count_state_113 rows i output_rows_2 )) (PreH18 : (rows_well_formed_113 rows lst_size_pre )) (PreH19 : (problem_113_pre_z rows )) (PreH20 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH21 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (PtrArray.seg data 0 i output_ptrs_2 )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.undef_full numbuf 32 )
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  EX (output_rows: (@list (@list Z)))  (output_ptrs: (@list Z)) ,
  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ ((StringLength (template_literal_113)) = 56) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= n) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= (sum + 1 )) ” 
  &&  “ ((sum + 1 ) <= (j + 1 )) ” 
  &&  “ ((sum + 1 ) = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) ((j + 1 )))) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
) \/
(
forall (lst_size_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (sum: Z) (n: Z) (j: Z) (i: Z) (tpl: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH2 : (((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) % ( 2 ) ) = 1)) (PreH3 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) <= 57)) (PreH4 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) >= 48)) (PreH5 : (j < n)) (PreH6 : (tpl = (LitMap (template_literal_113)))) (PreH7 : ((StringLength (template_literal_113)) = 56)) (PreH8 : (0 <= i)) (PreH9 : (i < lst_size_pre)) (PreH10 : (0 <= j)) (PreH11 : (j <= n)) (PreH12 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH13 : (n < INT_MAX)) (PreH14 : (0 <= sum)) (PreH15 : (sum <= j)) (PreH16 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH17 : ((Zlength (output_ptrs_2)) = i)) (PreH18 : (odd_count_state_113 rows i output_rows_2 )) (PreH19 : (rows_well_formed_113 rows lst_size_pre )) (PreH20 : (problem_113_pre_z rows )) (PreH21 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH22 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ ((StringLength (template_literal_113)) = 56) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= n) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= (sum + 1 )) ” 
  &&  “ ((sum + 1 ) <= (j + 1 )) ” 
  &&  “ ((sum + 1 ) = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) ((j + 1 )))) ” 
  &&  “ ((Zlength (output_ptrs_2)) = i) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ”
  &&  (odd_count_rows_heap_113 output_ptrs_2 output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
).

Definition odd_count_entail_wit_3_2 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (data: Z) (out: Z) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (sum: Z) (n: Z) (j: Z) (row_ptr: Z) (i: Z) (tpl: Z) (PreH1 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) > 57)) (PreH2 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) >= 48)) (PreH3 : (j < n)) (PreH4 : (tpl = (LitMap (template_literal_113)))) (PreH5 : ((StringLength (template_literal_113)) = 56)) (PreH6 : (0 <= i)) (PreH7 : (i < lst_size_pre)) (PreH8 : (0 <= j)) (PreH9 : (j <= n)) (PreH10 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH11 : (n < INT_MAX)) (PreH12 : (0 <= sum)) (PreH13 : (sum <= j)) (PreH14 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH15 : ((Zlength (output_ptrs_2)) = i)) (PreH16 : (odd_count_state_113 rows i output_rows_2 )) (PreH17 : (rows_well_formed_113 rows lst_size_pre )) (PreH18 : (problem_113_pre_z rows )) (PreH19 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH20 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (PtrArray.seg data 0 i output_ptrs_2 )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.undef_full numbuf 32 )
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  EX (output_rows: (@list (@list Z)))  (output_ptrs: (@list Z)) ,
  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ ((StringLength (template_literal_113)) = 56) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= n) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= (j + 1 )) ” 
  &&  “ (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) ((j + 1 )))) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
) \/
(
forall (lst_size_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (sum: Z) (n: Z) (j: Z) (i: Z) (tpl: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH2 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) > 57)) (PreH3 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) >= 48)) (PreH4 : (j < n)) (PreH5 : (tpl = (LitMap (template_literal_113)))) (PreH6 : ((StringLength (template_literal_113)) = 56)) (PreH7 : (0 <= i)) (PreH8 : (i < lst_size_pre)) (PreH9 : (0 <= j)) (PreH10 : (j <= n)) (PreH11 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH12 : (n < INT_MAX)) (PreH13 : (0 <= sum)) (PreH14 : (sum <= j)) (PreH15 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH16 : ((Zlength (output_ptrs_2)) = i)) (PreH17 : (odd_count_state_113 rows i output_rows_2 )) (PreH18 : (rows_well_formed_113 rows lst_size_pre )) (PreH19 : (problem_113_pre_z rows )) (PreH20 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH21 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ ((StringLength (template_literal_113)) = 56) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= n) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= (j + 1 )) ” 
  &&  “ (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) ((j + 1 )))) ” 
  &&  “ ((Zlength (output_ptrs_2)) = i) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ”
  &&  (odd_count_rows_heap_113 output_ptrs_2 output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
).

Definition odd_count_entail_wit_3_3 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (data: Z) (out: Z) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (sum: Z) (n: Z) (j: Z) (row_ptr: Z) (i: Z) (tpl: Z) (PreH1 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) < 48)) (PreH2 : (j < n)) (PreH3 : (tpl = (LitMap (template_literal_113)))) (PreH4 : ((StringLength (template_literal_113)) = 56)) (PreH5 : (0 <= i)) (PreH6 : (i < lst_size_pre)) (PreH7 : (0 <= j)) (PreH8 : (j <= n)) (PreH9 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH10 : (n < INT_MAX)) (PreH11 : (0 <= sum)) (PreH12 : (sum <= j)) (PreH13 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH14 : ((Zlength (output_ptrs_2)) = i)) (PreH15 : (odd_count_state_113 rows i output_rows_2 )) (PreH16 : (rows_well_formed_113 rows lst_size_pre )) (PreH17 : (problem_113_pre_z rows )) (PreH18 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH19 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (PtrArray.seg data 0 i output_ptrs_2 )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.undef_full numbuf 32 )
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  EX (output_rows: (@list (@list Z)))  (output_ptrs: (@list Z)) ,
  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ ((StringLength (template_literal_113)) = 56) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= n) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= (j + 1 )) ” 
  &&  “ (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) ((j + 1 )))) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
) \/
(
forall (lst_size_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (sum: Z) (n: Z) (j: Z) (i: Z) (tpl: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH2 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) < 48)) (PreH3 : (j < n)) (PreH4 : (tpl = (LitMap (template_literal_113)))) (PreH5 : ((StringLength (template_literal_113)) = 56)) (PreH6 : (0 <= i)) (PreH7 : (i < lst_size_pre)) (PreH8 : (0 <= j)) (PreH9 : (j <= n)) (PreH10 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH11 : (n < INT_MAX)) (PreH12 : (0 <= sum)) (PreH13 : (sum <= j)) (PreH14 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH15 : ((Zlength (output_ptrs_2)) = i)) (PreH16 : (odd_count_state_113 rows i output_rows_2 )) (PreH17 : (rows_well_formed_113 rows lst_size_pre )) (PreH18 : (problem_113_pre_z rows )) (PreH19 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH20 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ ((StringLength (template_literal_113)) = 56) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= n) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= (j + 1 )) ” 
  &&  “ (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) ((j + 1 )))) ” 
  &&  “ ((Zlength (output_ptrs_2)) = i) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ”
  &&  (odd_count_rows_heap_113 output_ptrs_2 output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
).

Definition odd_count_entail_wit_3_4 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (data: Z) (out: Z) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (sum: Z) (n: Z) (j: Z) (row_ptr: Z) (i: Z) (tpl: Z) (PreH1 : (((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) % ( 2 ) ) <> 1)) (PreH2 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) <= 57)) (PreH3 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) >= 48)) (PreH4 : (j < n)) (PreH5 : (tpl = (LitMap (template_literal_113)))) (PreH6 : ((StringLength (template_literal_113)) = 56)) (PreH7 : (0 <= i)) (PreH8 : (i < lst_size_pre)) (PreH9 : (0 <= j)) (PreH10 : (j <= n)) (PreH11 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH12 : (n < INT_MAX)) (PreH13 : (0 <= sum)) (PreH14 : (sum <= j)) (PreH15 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH16 : ((Zlength (output_ptrs_2)) = i)) (PreH17 : (odd_count_state_113 rows i output_rows_2 )) (PreH18 : (rows_well_formed_113 rows lst_size_pre )) (PreH19 : (problem_113_pre_z rows )) (PreH20 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH21 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (PtrArray.seg data 0 i output_ptrs_2 )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.undef_full numbuf 32 )
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  EX (output_rows: (@list (@list Z)))  (output_ptrs: (@list Z)) ,
  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ ((StringLength (template_literal_113)) = 56) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= n) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= (j + 1 )) ” 
  &&  “ (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) ((j + 1 )))) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
) \/
(
forall (lst_size_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (sum: Z) (n: Z) (j: Z) (i: Z) (tpl: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH2 : (((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) % ( 2 ) ) <> 1)) (PreH3 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) <= 57)) (PreH4 : ((Znth j (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) 0) >= 48)) (PreH5 : (j < n)) (PreH6 : (tpl = (LitMap (template_literal_113)))) (PreH7 : ((StringLength (template_literal_113)) = 56)) (PreH8 : (0 <= i)) (PreH9 : (i < lst_size_pre)) (PreH10 : (0 <= j)) (PreH11 : (j <= n)) (PreH12 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH13 : (n < INT_MAX)) (PreH14 : (0 <= sum)) (PreH15 : (sum <= j)) (PreH16 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH17 : ((Zlength (output_ptrs_2)) = i)) (PreH18 : (odd_count_state_113 rows i output_rows_2 )) (PreH19 : (rows_well_formed_113 rows lst_size_pre )) (PreH20 : (problem_113_pre_z rows )) (PreH21 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH22 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ ((StringLength (template_literal_113)) = 56) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= n) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= (j + 1 )) ” 
  &&  “ (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) ((j + 1 )))) ” 
  &&  “ ((Zlength (output_ptrs_2)) = i) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ”
  &&  (odd_count_rows_heap_113 output_ptrs_2 output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
).

Definition odd_count_entail_wit_4 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (data: Z) (out: Z) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (sum: Z) (n: Z) (j: Z) (row_ptr: Z) (i: Z) (tpl: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (0 <= 1)) (PreH3 : (0 <= retval)) (PreH4 : (retval = (Zlength ((decimal_digits_113 (sum)))))) (PreH5 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH6 : (0 <= ((StringLength (template_literal_113)) + 1 ))) (PreH7 : (j >= n)) (PreH8 : (tpl = (LitMap (template_literal_113)))) (PreH9 : ((StringLength (template_literal_113)) = 56)) (PreH10 : (0 <= i)) (PreH11 : (i < lst_size_pre)) (PreH12 : (0 <= j)) (PreH13 : (j <= n)) (PreH14 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH15 : (n < INT_MAX)) (PreH16 : (0 <= sum)) (PreH17 : (sum <= j)) (PreH18 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH19 : ((Zlength (output_ptrs_2)) = i)) (PreH20 : (odd_count_state_113 rows i output_rows_2 )) (PreH21 : (rows_well_formed_113 rows lst_size_pre )) (PreH22 : (problem_113_pre_z rows )) (PreH23 : forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p_3) (rows)))))))) + 1 ) < 32))) (PreH24 : forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_4) (rows)))))) < INT_MAX))) ,
  (CharArray.undef_full retval_2 ((56 + (4 * (retval - 1 ) ) ) + 1 ) )
  **  (CharArray.full numbuf retval (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (PtrArray.seg data 0 i output_ptrs_2 )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  EX (output_rows: (@list (@list Z)))  (output_ptrs: (@list Z))  (out_content: (@list Z)) ,
  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 56) ” 
  &&  “ ((StringLength (template_literal_113)) = 56) ” 
  &&  “ (retval = (Zlength ((decimal_digits_113 (sum))))) ” 
  &&  “ ((56 + (4 * (retval - 1 ) ) ) = (52 + (4 * retval ) )) ” 
  &&  “ (1 <= retval) ” 
  &&  “ (retval < 31) ” 
  &&  “ (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (template_fill_state_113 0 (decimal_digits_113 (sum)) 0 out_content ) ” 
  &&  “ (0 <= (56 + (4 * (retval - 1 ) ) )) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.full retval_2 0 out_content )
  **  (CharArray.undef_seg retval_2 0 ((56 + (4 * (retval - 1 ) ) ) + 1 ) )
  **  (CharArray.full numbuf retval (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
) \/
(
forall (lst_size_pre: Z) (rows: (@list (@list Z))) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (sum: Z) (n: Z) (j: Z) (i: Z) (tpl: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (0 <= 1)) (PreH3 : (0 <= retval)) (PreH4 : (retval = (Zlength ((decimal_digits_113 (sum)))))) (PreH5 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH6 : (0 <= ((StringLength (template_literal_113)) + 1 ))) (PreH7 : (j >= n)) (PreH8 : (tpl = (LitMap (template_literal_113)))) (PreH9 : ((StringLength (template_literal_113)) = 56)) (PreH10 : (0 <= i)) (PreH11 : (i < lst_size_pre)) (PreH12 : (0 <= j)) (PreH13 : (j <= n)) (PreH14 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH15 : (n < INT_MAX)) (PreH16 : (0 <= sum)) (PreH17 : (sum <= j)) (PreH18 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH19 : ((Zlength (output_ptrs_2)) = i)) (PreH20 : (odd_count_state_113 rows i output_rows_2 )) (PreH21 : (rows_well_formed_113 rows lst_size_pre )) (PreH22 : (problem_113_pre_z rows )) (PreH23 : forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p_3) (rows)))))))) + 1 ) < 32))) (PreH24 : forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_4) (rows)))))) < INT_MAX))) ,
  (CharArray.undef_full retval_2 ((56 + (4 * (retval - 1 ) ) ) + 1 ) )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 56) ” 
  &&  “ ((StringLength (template_literal_113)) = 56) ” 
  &&  “ (retval = (Zlength ((decimal_digits_113 (sum))))) ” 
  &&  “ ((56 + (4 * (retval - 1 ) ) ) = (52 + (4 * retval ) )) ” 
  &&  “ (1 <= retval) ” 
  &&  “ (retval < 31) ” 
  &&  “ (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (template_fill_state_113 0 (decimal_digits_113 (sum)) 0 (@nil Z) ) ” 
  &&  “ (0 <= (56 + (4 * (retval - 1 ) ) )) ” 
  &&  “ ((Zlength (output_ptrs_2)) = i) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ”
  &&  (CharArray.undef_full retval_2 ((56 + (4 * (retval - 1 ) ) ) + 1 ) )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
).

Definition odd_count_entail_wit_5 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (row_out: Z) (data: Z) (out: Z) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (k: Z) (out_content_2: (@list Z)) (outlen: Z) (sum: Z) (numlen: Z) (t: Z) (row_ptr: Z) (i: Z) (tpl: Z) (PreH1 : ((Znth t (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0) = 105)) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (0 <= 1)) (PreH4 : (0 <= numlen)) (PreH5 : (0 <= k)) (PreH6 : (t < 56)) (PreH7 : (tpl = (LitMap (template_literal_113)))) (PreH8 : (0 <= i)) (PreH9 : (i < lst_size_pre)) (PreH10 : (0 <= t)) (PreH11 : (t <= 56)) (PreH12 : ((StringLength (template_literal_113)) = 56)) (PreH13 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH14 : (outlen = (52 + (4 * numlen ) ))) (PreH15 : (1 <= numlen)) (PreH16 : (numlen < 31)) (PreH17 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH18 : (template_fill_state_113 t (decimal_digits_113 (sum)) k out_content_2 )) (PreH19 : (k <= outlen)) (PreH20 : ((Zlength (output_ptrs_2)) = i)) (PreH21 : (odd_count_state_113 rows i output_rows_2 )) (PreH22 : (rows_well_formed_113 rows lst_size_pre )) (PreH23 : (problem_113_pre_z rows )) (PreH24 : forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p_3) (rows)))))))) + 1 ) < 32))) (PreH25 : forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_4) (rows)))))) < INT_MAX))) ,
  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (PtrArray.seg data 0 i output_ptrs_2 )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.full row_out k out_content_2 )
  **  (CharArray.undef_seg row_out k (outlen + 1 ) )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  EX (output_rows: (@list (@list Z)))  (output_ptrs: (@list Z))  (out_content: (@list Z)) ,
  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ ((StringLength (template_literal_113)) = 56) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= t) ” 
  &&  “ (t < 56) ” 
  &&  “ ((Znth t (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0) = 105) ” 
  &&  “ (numlen = (Zlength ((decimal_digits_113 (sum))))) ” 
  &&  “ (outlen = (52 + (4 * numlen ) )) ” 
  &&  “ (1 <= numlen) ” 
  &&  “ (numlen < 31) ” 
  &&  “ (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (template_fill_state_113 t (decimal_digits_113 (sum)) k out_content ) ” 
  &&  “ (k <= outlen) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.full row_out k out_content )
  **  (CharArray.undef_full (row_out + (k * sizeof(CHAR) ) ) numlen )
  **  (CharArray.undef_seg row_out (k + numlen ) (outlen + 1 ) )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
) \/
(
forall (lst_size_pre: Z) (rows: (@list (@list Z))) (row_out: Z) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (k: Z) (out_content_2: (@list Z)) (outlen: Z) (sum: Z) (numlen: Z) (t: Z) (i: Z) (tpl: Z) (PreH1 : ((Znth t (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0) = 105)) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (0 <= 1)) (PreH4 : (0 <= numlen)) (PreH5 : (0 <= k)) (PreH6 : (t < 56)) (PreH7 : (tpl = (LitMap (template_literal_113)))) (PreH8 : (0 <= i)) (PreH9 : (i < lst_size_pre)) (PreH10 : (0 <= t)) (PreH11 : (t <= 56)) (PreH12 : ((StringLength (template_literal_113)) = 56)) (PreH13 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH14 : (outlen = (52 + (4 * numlen ) ))) (PreH15 : (1 <= numlen)) (PreH16 : (numlen < 31)) (PreH17 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH18 : (template_fill_state_113 t (decimal_digits_113 (sum)) k out_content_2 )) (PreH19 : (k <= outlen)) (PreH20 : ((Zlength (output_ptrs_2)) = i)) (PreH21 : (odd_count_state_113 rows i output_rows_2 )) (PreH22 : (rows_well_formed_113 rows lst_size_pre )) (PreH23 : (problem_113_pre_z rows )) (PreH24 : forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p_3) (rows)))))))) + 1 ) < 32))) (PreH25 : forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_4) (rows)))))) < INT_MAX))) ,
  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.undef_seg row_out k (outlen + 1 ) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ ((StringLength (template_literal_113)) = 56) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= t) ” 
  &&  “ (t < 56) ” 
  &&  “ ((Znth t (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0) = 105) ” 
  &&  “ (numlen = (Zlength ((decimal_digits_113 (sum))))) ” 
  &&  “ (outlen = (52 + (4 * numlen ) )) ” 
  &&  “ (1 <= numlen) ” 
  &&  “ (numlen < 31) ” 
  &&  “ (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (template_fill_state_113 t (decimal_digits_113 (sum)) k out_content_2 ) ” 
  &&  “ (k <= outlen) ” 
  &&  “ ((Zlength (output_ptrs_2)) = i) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ”
  &&  (odd_count_rows_heap_113 output_ptrs_2 output_rows )
  **  (CharArray.undef_full (row_out + (k * sizeof(CHAR) ) ) numlen )
  **  (CharArray.undef_seg row_out (k + numlen ) (outlen + 1 ) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
).

Definition odd_count_entail_wit_6_1 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out_content_2: (@list Z)) (row_ptr: Z) (tpl: Z) (i: Z) (t: Z) (ch: Z) (numlen: Z) (sum: Z) (outlen: Z) (k: Z) (out: Z) (data: Z) (row_out: Z) (numbuf: Z) (retval: Z) (PreH1 : (retval = (row_out + (k * sizeof(CHAR) ) ))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (0 <= ((StringLength (template_literal_113)) + 1 ))) (PreH4 : (0 <= 1)) (PreH5 : (0 <= k)) (PreH6 : (tpl = (LitMap (template_literal_113)))) (PreH7 : ((StringLength (template_literal_113)) = 56)) (PreH8 : (0 <= i)) (PreH9 : (i < lst_size_pre)) (PreH10 : (0 <= t)) (PreH11 : (t < 56)) (PreH12 : (ch = 105)) (PreH13 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH14 : (outlen = (52 + (4 * numlen ) ))) (PreH15 : (1 <= numlen)) (PreH16 : (numlen < 31)) (PreH17 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH18 : (template_fill_state_113 t (decimal_digits_113 (sum)) k out_content_2 )) (PreH19 : (k <= outlen)) (PreH20 : ((Zlength (output_ptrs_2)) = i)) (PreH21 : (odd_count_state_113 rows i output_rows_2 )) (PreH22 : (rows_well_formed_113 rows lst_size_pre )) (PreH23 : (problem_113_pre_z rows )) (PreH24 : forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p_3) (rows)))))))) + 1 ) < 32))) (PreH25 : forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_4) (rows)))))) < INT_MAX))) ,
  (CharArray.full (row_out + (k * sizeof(CHAR) ) ) numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (PtrArray.seg data 0 i output_ptrs_2 )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.full row_out k out_content_2 )
  **  (CharArray.undef_seg row_out (k + numlen ) (outlen + 1 ) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  EX (output_rows: (@list (@list Z)))  (output_ptrs: (@list Z))  (out_content: (@list Z)) ,
  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= (t + 1 )) ” 
  &&  “ ((t + 1 ) <= 56) ” 
  &&  “ ((StringLength (template_literal_113)) = 56) ” 
  &&  “ (numlen = (Zlength ((decimal_digits_113 (sum))))) ” 
  &&  “ (outlen = (52 + (4 * numlen ) )) ” 
  &&  “ (1 <= numlen) ” 
  &&  “ (numlen < 31) ” 
  &&  “ (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (template_fill_state_113 (t + 1 ) (decimal_digits_113 (sum)) (k + numlen ) out_content ) ” 
  &&  “ ((k + numlen ) <= outlen) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.full row_out (k + numlen ) out_content )
  **  (CharArray.undef_seg row_out (k + numlen ) (outlen + 1 ) )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
) \/
(
forall (lst_size_pre: Z) (rows: (@list (@list Z))) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (out_content_2: (@list Z)) (tpl: Z) (i: Z) (t: Z) (ch: Z) (numlen: Z) (sum: Z) (outlen: Z) (k: Z) (row_out: Z) (retval: Z) (PreH1 : (0 <= numlen)) (PreH2 : (retval = (row_out + (k * sizeof(CHAR) ) ))) (PreH3 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH4 : (0 <= ((StringLength (template_literal_113)) + 1 ))) (PreH5 : (0 <= 1)) (PreH6 : (0 <= k)) (PreH7 : (tpl = (LitMap (template_literal_113)))) (PreH8 : ((StringLength (template_literal_113)) = 56)) (PreH9 : (0 <= i)) (PreH10 : (i < lst_size_pre)) (PreH11 : (0 <= t)) (PreH12 : (t < 56)) (PreH13 : (ch = 105)) (PreH14 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH15 : (outlen = (52 + (4 * numlen ) ))) (PreH16 : (1 <= numlen)) (PreH17 : (numlen < 31)) (PreH18 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH19 : (template_fill_state_113 t (decimal_digits_113 (sum)) k out_content_2 )) (PreH20 : (k <= outlen)) (PreH21 : ((Zlength (output_ptrs_2)) = i)) (PreH22 : (odd_count_state_113 rows i output_rows_2 )) (PreH23 : (rows_well_formed_113 rows lst_size_pre )) (PreH24 : (problem_113_pre_z rows )) (PreH25 : forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p_3) (rows)))))))) + 1 ) < 32))) (PreH26 : forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_4) (rows)))))) < INT_MAX))) ,
  (CharArray.full (row_out + (k * sizeof(CHAR) ) ) numlen (decimal_digits_113 (sum)) )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.full row_out k out_content_2 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  EX (output_rows: (@list (@list Z)))  (out_content: (@list Z)) ,
  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= (t + 1 )) ” 
  &&  “ ((t + 1 ) <= 56) ” 
  &&  “ ((StringLength (template_literal_113)) = 56) ” 
  &&  “ (numlen = (Zlength ((decimal_digits_113 (sum))))) ” 
  &&  “ (outlen = (52 + (4 * numlen ) )) ” 
  &&  “ (1 <= numlen) ” 
  &&  “ (numlen < 31) ” 
  &&  “ (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (template_fill_state_113 (t + 1 ) (decimal_digits_113 (sum)) (k + numlen ) out_content ) ” 
  &&  “ ((k + numlen ) <= outlen) ” 
  &&  “ ((Zlength (output_ptrs_2)) = i) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ”
  &&  (odd_count_rows_heap_113 output_ptrs_2 output_rows )
  **  (CharArray.full row_out (k + numlen ) out_content )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
).

Definition odd_count_entail_wit_6_2 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (row_out: Z) (data: Z) (out: Z) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (k: Z) (out_content_2: (@list Z)) (outlen: Z) (sum: Z) (numlen: Z) (t: Z) (row_ptr: Z) (i: Z) (tpl: Z) (PreH1 : (0 <= ((StringLength (template_literal_113)) + 1 ))) (PreH2 : ((Znth t (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0) <> 105)) (PreH3 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH4 : (0 <= 1)) (PreH5 : (0 <= numlen)) (PreH6 : (0 <= k)) (PreH7 : (t < 56)) (PreH8 : (tpl = (LitMap (template_literal_113)))) (PreH9 : (0 <= i)) (PreH10 : (i < lst_size_pre)) (PreH11 : (0 <= t)) (PreH12 : (t <= 56)) (PreH13 : ((StringLength (template_literal_113)) = 56)) (PreH14 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH15 : (outlen = (52 + (4 * numlen ) ))) (PreH16 : (1 <= numlen)) (PreH17 : (numlen < 31)) (PreH18 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH19 : (template_fill_state_113 t (decimal_digits_113 (sum)) k out_content_2 )) (PreH20 : (k <= outlen)) (PreH21 : ((Zlength (output_ptrs_2)) = i)) (PreH22 : (odd_count_state_113 rows i output_rows_2 )) (PreH23 : (rows_well_formed_113 rows lst_size_pre )) (PreH24 : (problem_113_pre_z rows )) (PreH25 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH26 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  (CharArray.full row_out (k + 1 ) (app (out_content_2) ((cons ((signed_last_nbits ((Znth t (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0)) (8))) ((@nil Z))))) )
  **  (CharArray.undef_seg row_out (k + 1 ) (outlen + 1 ) )
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (PtrArray.seg data 0 i output_ptrs_2 )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  EX (output_rows: (@list (@list Z)))  (output_ptrs: (@list Z))  (out_content: (@list Z)) ,
  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= (t + 1 )) ” 
  &&  “ ((t + 1 ) <= 56) ” 
  &&  “ ((StringLength (template_literal_113)) = 56) ” 
  &&  “ (numlen = (Zlength ((decimal_digits_113 (sum))))) ” 
  &&  “ (outlen = (52 + (4 * numlen ) )) ” 
  &&  “ (1 <= numlen) ” 
  &&  “ (numlen < 31) ” 
  &&  “ (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (template_fill_state_113 (t + 1 ) (decimal_digits_113 (sum)) (k + 1 ) out_content ) ” 
  &&  “ ((k + 1 ) <= outlen) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.full row_out (k + 1 ) out_content )
  **  (CharArray.undef_seg row_out (k + 1 ) (outlen + 1 ) )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
) \/
(
forall (lst_size_pre: Z) (rows: (@list (@list Z))) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (k: Z) (out_content_2: (@list Z)) (outlen: Z) (sum: Z) (numlen: Z) (t: Z) (i: Z) (tpl: Z) (PreH1 : (0 <= ((StringLength (template_literal_113)) + 1 ))) (PreH2 : ((Znth t (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0) <> 105)) (PreH3 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH4 : (0 <= 1)) (PreH5 : (0 <= numlen)) (PreH6 : (0 <= k)) (PreH7 : (t < 56)) (PreH8 : (tpl = (LitMap (template_literal_113)))) (PreH9 : (0 <= i)) (PreH10 : (i < lst_size_pre)) (PreH11 : (0 <= t)) (PreH12 : (t <= 56)) (PreH13 : ((StringLength (template_literal_113)) = 56)) (PreH14 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH15 : (outlen = (52 + (4 * numlen ) ))) (PreH16 : (1 <= numlen)) (PreH17 : (numlen < 31)) (PreH18 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH19 : (template_fill_state_113 t (decimal_digits_113 (sum)) k out_content_2 )) (PreH20 : (k <= outlen)) (PreH21 : ((Zlength (output_ptrs_2)) = i)) (PreH22 : (odd_count_state_113 rows i output_rows_2 )) (PreH23 : (rows_well_formed_113 rows lst_size_pre )) (PreH24 : (problem_113_pre_z rows )) (PreH25 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH26 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= (t + 1 )) ” 
  &&  “ ((t + 1 ) <= 56) ” 
  &&  “ ((StringLength (template_literal_113)) = 56) ” 
  &&  “ (numlen = (Zlength ((decimal_digits_113 (sum))))) ” 
  &&  “ (outlen = (52 + (4 * numlen ) )) ” 
  &&  “ (1 <= numlen) ” 
  &&  “ (numlen < 31) ” 
  &&  “ (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (template_fill_state_113 (t + 1 ) (decimal_digits_113 (sum)) (k + 1 ) (app (out_content_2) ((cons ((signed_last_nbits ((Znth t (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0)) (8))) ((@nil Z))))) ) ” 
  &&  “ ((k + 1 ) <= outlen) ” 
  &&  “ ((Zlength (output_ptrs_2)) = i) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ”
  &&  (odd_count_rows_heap_113 output_ptrs_2 output_rows )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
).

Definition odd_count_entail_wit_7 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (row_out: Z) (data: Z) (out: Z) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (k: Z) (out_content: (@list Z)) (outlen: Z) (sum: Z) (numlen: Z) (t: Z) (row_ptr: Z) (i: Z) (tpl: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (0 <= ((StringLength (template_literal_113)) + 1 ))) (PreH4 : (0 <= 1)) (PreH5 : (0 <= numlen)) (PreH6 : (0 <= k)) (PreH7 : (t >= 56)) (PreH8 : (tpl = (LitMap (template_literal_113)))) (PreH9 : (0 <= i)) (PreH10 : (i < lst_size_pre)) (PreH11 : (0 <= t)) (PreH12 : (t <= 56)) (PreH13 : ((StringLength (template_literal_113)) = 56)) (PreH14 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH15 : (outlen = (52 + (4 * numlen ) ))) (PreH16 : (1 <= numlen)) (PreH17 : (numlen < 31)) (PreH18 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH19 : (template_fill_state_113 t (decimal_digits_113 (sum)) k out_content )) (PreH20 : (k <= outlen)) (PreH21 : ((Zlength (output_ptrs_2)) = i)) (PreH22 : (odd_count_state_113 rows i output_rows_2 )) (PreH23 : (rows_well_formed_113 rows lst_size_pre )) (PreH24 : (problem_113_pre_z rows )) (PreH25 : forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p_3) (rows)))))))) + 1 ) < 32))) (PreH26 : forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_4) (rows)))))) < INT_MAX))) ,
  (PtrArray.seg data 0 (i + 1 ) (app (output_ptrs_2) ((cons (row_out) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (i + 1 ) lst_size_pre )
  **  (CharArray.full row_out (k + 1 ) (app (out_content) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg row_out (k + 1 ) (outlen + 1 ) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  EX (output_rows: (@list (@list Z)))  (output_ptrs: (@list Z)) ,
  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ ((StringLength (template_literal_113)) = 56) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= lst_size_pre) ” 
  &&  “ ((Zlength (output_ptrs)) = (i + 1 )) ” 
  &&  “ (odd_count_state_113 rows (i + 1 ) output_rows ) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.full lst_pre lst_size_pre rows )
  **  (PtrArray.seg data 0 (i + 1 ) output_ptrs )
  **  (PtrArray.undef_seg data (i + 1 ) lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
) \/
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (row_out: Z) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (k: Z) (out_content: (@list Z)) (outlen: Z) (sum: Z) (numlen: Z) (t: Z) (row_ptr: Z) (i: Z) (tpl: Z) (PreH1 : (0 <= (k + 1 ))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (0 <= ((StringLength (template_literal_113)) + 1 ))) (PreH4 : (0 <= 1)) (PreH5 : (0 <= numlen)) (PreH6 : (0 <= k)) (PreH7 : (t >= 56)) (PreH8 : (tpl = (LitMap (template_literal_113)))) (PreH9 : (0 <= i)) (PreH10 : (i < lst_size_pre)) (PreH11 : (0 <= t)) (PreH12 : (t <= 56)) (PreH13 : ((StringLength (template_literal_113)) = 56)) (PreH14 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH15 : (outlen = (52 + (4 * numlen ) ))) (PreH16 : (1 <= numlen)) (PreH17 : (numlen < 31)) (PreH18 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH19 : (template_fill_state_113 t (decimal_digits_113 (sum)) k out_content )) (PreH20 : (k <= outlen)) (PreH21 : ((Zlength (output_ptrs_2)) = i)) (PreH22 : (odd_count_state_113 rows i output_rows_2 )) (PreH23 : (rows_well_formed_113 rows lst_size_pre )) (PreH24 : (problem_113_pre_z rows )) (PreH25 : forall (p_3: Z) , (((0 <= p_3) /\ (p_3 < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p_3) (rows)))))))) + 1 ) < 32))) (PreH26 : forall (p_4: Z) , (((0 <= p_4) /\ (p_4 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_4) (rows)))))) < INT_MAX))) ,
  (CharArray.full row_out (k + 1 ) (app (out_content) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg row_out (k + 1 ) (outlen + 1 ) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ ((StringLength (template_literal_113)) = 56) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= lst_size_pre) ” 
  &&  “ ((Zlength ((app (output_ptrs_2) ((cons (row_out) ((@nil Z))))))) = (i + 1 )) ” 
  &&  “ (odd_count_state_113 rows (i + 1 ) output_rows ) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ”
  &&  (CharPtrArray2.full lst_pre lst_size_pre rows )
  **  (odd_count_rows_heap_113 (app (output_ptrs_2) ((cons (row_out) ((@nil Z))))) output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
).

Definition odd_count_return_wit_1 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (data_2: Z) (out: Z) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (i: Z) (tpl: Z) (PreH1 : (i >= lst_size_pre)) (PreH2 : (tpl = (LitMap (template_literal_113)))) (PreH3 : ((StringLength (template_literal_113)) = 56)) (PreH4 : (0 <= i)) (PreH5 : (i <= lst_size_pre)) (PreH6 : ((Zlength (output_ptrs_2)) = i)) (PreH7 : (odd_count_state_113 rows i output_rows_2 )) (PreH8 : (rows_well_formed_113 rows lst_size_pre )) (PreH9 : (problem_113_pre_z rows )) (PreH10 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH11 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.full lst_pre lst_size_pre rows )
  **  (PtrArray.seg data_2 0 i output_ptrs_2 )
  **  (PtrArray.undef_seg data_2 i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.undef_full numbuf 32 )
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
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
forall (lst_size_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (data_2: Z) (out: Z) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (i: Z) (tpl: Z) (PreH1 : (0 <= ((StringLength (template_literal_113)) + 1 ))) (PreH2 : (i >= lst_size_pre)) (PreH3 : (tpl = (LitMap (template_literal_113)))) (PreH4 : ((StringLength (template_literal_113)) = 56)) (PreH5 : (0 <= i)) (PreH6 : (i <= lst_size_pre)) (PreH7 : ((Zlength (output_ptrs_2)) = i)) (PreH8 : (odd_count_state_113 rows i output_rows_2 )) (PreH9 : (rows_well_formed_113 rows lst_size_pre )) (PreH10 : (problem_113_pre_z rows )) (PreH11 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH12 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  (PtrArray.seg data_2 0 i output_ptrs_2 )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.undef_full numbuf 32 )
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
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

Definition odd_count_partial_solve_wit_4_pure := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (0 <= lst_size_pre)) (PreH5 : (lst_size_pre <= 100)) (PreH6 : (rows_well_formed_113 rows lst_size_pre )) (PreH7 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH9 : (problem_113_pre_z rows )) ,
  (CharArray.undef_full retval_3 32 )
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
  “ ((LitMap (template_literal_113)) = (LitMap (template_literal_113))) ” 
  &&  “ (((LitMap (("the number of odd elements in the string i of the input."%string))) + (0 * sizeof(CHAR) ) ) = (LitMap (template_literal_113))) ” 
  &&  “ (((LitMap (("the number of odd elements in the string i of the input."%string))) + (0 * sizeof(CHAR) ) ) = (LitMap (template_literal_113))) ”
) \/
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (lst_size_pre <= INT_MAX)) (PreH2 : (0 <= INT_MAX)) (PreH3 : (lst_size_pre >= INT_MIN)) (PreH4 : (0 >= INT_MIN)) (PreH5 : (retval_3 <> 0)) (PreH6 : (retval_2 <> 0)) (PreH7 : (retval <> 0)) (PreH8 : (0 <= lst_size_pre)) (PreH9 : (lst_size_pre <= 100)) (PreH10 : (rows_well_formed_113 rows lst_size_pre )) (PreH11 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH12 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH13 : (problem_113_pre_z rows )) ,
  (CharArray.undef_full retval_3 32 )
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
  “ (((LitMap (("the number of odd elements in the string i of the input."%string))) + (0 * sizeof(CHAR) ) ) = (LitMap (template_literal_113))) ” 
  &&  “ (((LitMap (("the number of odd elements in the string i of the input."%string))) + (0 * sizeof(CHAR) ) ) = (LitMap (template_literal_113))) ”
).

Definition odd_count_partial_solve_wit_4_pure_split_goal_1 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (lst_size_pre <= INT_MAX)) (PreH2 : (0 <= INT_MAX)) (PreH3 : (lst_size_pre >= INT_MIN)) (PreH4 : (0 >= INT_MIN)) (PreH5 : (retval_3 <> 0)) (PreH6 : (retval_2 <> 0)) (PreH7 : (retval <> 0)) (PreH8 : (0 <= lst_size_pre)) (PreH9 : (lst_size_pre <= 100)) (PreH10 : (rows_well_formed_113 rows lst_size_pre )) (PreH11 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH12 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH13 : (problem_113_pre_z rows )) ,
  (CharArray.undef_full retval_3 32 )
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
  “ (((LitMap (("the number of odd elements in the string i of the input."%string))) + (0 * sizeof(CHAR) ) ) = (LitMap (template_literal_113))) ”
.

Definition odd_count_partial_solve_wit_4_pure_split_goal_2 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (lst_size_pre <= INT_MAX)) (PreH2 : (0 <= INT_MAX)) (PreH3 : (lst_size_pre >= INT_MIN)) (PreH4 : (0 >= INT_MIN)) (PreH5 : (retval_3 <> 0)) (PreH6 : (retval_2 <> 0)) (PreH7 : (retval <> 0)) (PreH8 : (0 <= lst_size_pre)) (PreH9 : (lst_size_pre <= 100)) (PreH10 : (rows_well_formed_113 rows lst_size_pre )) (PreH11 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH12 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH13 : (problem_113_pre_z rows )) ,
  (CharArray.undef_full retval_3 32 )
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
  “ (((LitMap (("the number of odd elements in the string i of the input."%string))) + (0 * sizeof(CHAR) ) ) = (LitMap (template_literal_113))) ”
.

Definition odd_count_partial_solve_wit_4_aux := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (0 <= lst_size_pre)) (PreH5 : (lst_size_pre <= 100)) (PreH6 : (rows_well_formed_113 rows lst_size_pre )) (PreH7 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH9 : (problem_113_pre_z rows )) ,
  (CharArray.undef_full retval_3 32 )
  **  (GlobalStrings LitMap )
  **  ((( &( "tpl" ) )) # Ptr  |-> ((LitMap (("the number of odd elements in the string i of the input."%string))) + (0 * sizeof(CHAR) ) ))
  **  (PtrArray.undef_full retval_2 lst_size_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.full lst_pre lst_size_pre rows )
|--
  “ ((LitMap (template_literal_113)) = (LitMap (template_literal_113))) ” 
  &&  “ (((LitMap (("the number of odd elements in the string i of the input."%string))) + (0 * sizeof(CHAR) ) ) = (LitMap (template_literal_113))) ” 
  &&  “ (((LitMap (("the number of odd elements in the string i of the input."%string))) + (0 * sizeof(CHAR) ) ) = (LitMap (template_literal_113))) ” 
  &&  “ (retval_3 <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= lst_size_pre) ” 
  &&  “ (lst_size_pre <= 100) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ” 
  &&  “ (problem_113_pre_z rows ) ”
  &&  ((( &( "tpl" ) )) # Ptr  |-> (LitMap (template_literal_113)))
  **  (GlobalStrings LitMap )
  **  (CharArray.undef_full retval_3 32 )
  **  (PtrArray.undef_full retval_2 lst_size_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.full lst_pre lst_size_pre rows )
.

Definition odd_count_partial_solve_wit_4 := odd_count_partial_solve_wit_4_pure -> odd_count_partial_solve_wit_4_aux.

Definition odd_count_partial_solve_wit_5_pure := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (data: Z) (out: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (numlen_v: Z) (ch_v: Z) (sum_v: Z) (n_v: Z) (cur_v: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (i: Z) (tpl: Z) (PreH1 : (i < lst_size_pre)) (PreH2 : (tpl = (LitMap (template_literal_113)))) (PreH3 : ((StringLength (template_literal_113)) = 56)) (PreH4 : (0 <= i)) (PreH5 : (i <= lst_size_pre)) (PreH6 : ((Zlength (output_ptrs)) = i)) (PreH7 : (odd_count_state_113 rows i output_rows )) (PreH8 : (rows_well_formed_113 rows lst_size_pre )) (PreH9 : (problem_113_pre_z rows )) (PreH10 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH11 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "sum" ) )) # Int  |-> sum_v)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> numlen_v)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.full lst_pre lst_size_pre rows )
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.undef_full numbuf 32 )
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ”
.

Definition odd_count_partial_solve_wit_5_aux := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (data: Z) (out: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (i: Z) (tpl: Z) (PreH1 : (i < lst_size_pre)) (PreH2 : (tpl = (LitMap (template_literal_113)))) (PreH3 : ((StringLength (template_literal_113)) = 56)) (PreH4 : (0 <= i)) (PreH5 : (i <= lst_size_pre)) (PreH6 : ((Zlength (output_ptrs)) = i)) (PreH7 : (odd_count_state_113 rows i output_rows )) (PreH8 : (rows_well_formed_113 rows lst_size_pre )) (PreH9 : (problem_113_pre_z rows )) (PreH10 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH11 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.full lst_pre lst_size_pre rows )
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= ((StringLength (template_literal_113)) + 1 )) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ ((StringLength (template_literal_113)) = 56) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ”
  &&  (CharPtrArray2.full lst_pre lst_size_pre rows )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
.

Definition odd_count_partial_solve_wit_5 := odd_count_partial_solve_wit_5_pure -> odd_count_partial_solve_wit_5_aux.

Definition odd_count_partial_solve_wit_6_pure := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (data: Z) (out: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (numlen_v: Z) (ch_v: Z) (sum_v: Z) (n_v: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (i: Z) (tpl: Z) (row_ptr: Z) (PreH1 : (0 <= i)) (PreH2 : (i < lst_size_pre)) (PreH3 : (0 <= ((StringLength (template_literal_113)) + 1 ))) (PreH4 : (i < lst_size_pre)) (PreH5 : (tpl = (LitMap (template_literal_113)))) (PreH6 : ((StringLength (template_literal_113)) = 56)) (PreH7 : (0 <= i)) (PreH8 : (i <= lst_size_pre)) (PreH9 : ((Zlength (output_ptrs)) = i)) (PreH10 : (odd_count_state_113 rows i output_rows )) (PreH11 : (rows_well_formed_113 rows lst_size_pre )) (PreH12 : (problem_113_pre_z rows )) (PreH13 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH14 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "sum" ) )) # Int  |-> sum_v)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> numlen_v)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.undef_full numbuf 32 )
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX) ” 
  &&  “ (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) ) ”
) \/
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (data: Z) (out: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (numlen_v: Z) (ch_v: Z) (sum_v: Z) (n_v: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (i: Z) (tpl: Z) (row_ptr: Z) (PreH1 : (t_v <= INT_MAX)) (PreH2 : (k_v <= INT_MAX)) (PreH3 : (outlen_v <= INT_MAX)) (PreH4 : (numlen_v <= INT_MAX)) (PreH5 : (ch_v <= INT_MAX)) (PreH6 : (sum_v <= INT_MAX)) (PreH7 : (n_v <= INT_MAX)) (PreH8 : (lst_size_pre <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (t_v >= INT_MIN)) (PreH11 : (k_v >= INT_MIN)) (PreH12 : (outlen_v >= INT_MIN)) (PreH13 : (numlen_v >= INT_MIN)) (PreH14 : (ch_v >= INT_MIN)) (PreH15 : (sum_v >= INT_MIN)) (PreH16 : (n_v >= INT_MIN)) (PreH17 : (lst_size_pre >= INT_MIN)) (PreH18 : (i >= INT_MIN)) (PreH19 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH20 : (0 <= i)) (PreH21 : (i < lst_size_pre)) (PreH22 : (0 <= ((StringLength (template_literal_113)) + 1 ))) (PreH23 : (i < lst_size_pre)) (PreH24 : (tpl = (LitMap (template_literal_113)))) (PreH25 : ((StringLength (template_literal_113)) = 56)) (PreH26 : (0 <= i)) (PreH27 : (i <= lst_size_pre)) (PreH28 : ((Zlength (output_ptrs)) = i)) (PreH29 : (odd_count_state_113 rows i output_rows )) (PreH30 : (rows_well_formed_113 rows lst_size_pre )) (PreH31 : (problem_113_pre_z rows )) (PreH32 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH33 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "sum" ) )) # Int  |-> sum_v)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> numlen_v)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.undef_full numbuf 32 )
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) ) ” 
  &&  “ ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX) ”
).

Definition odd_count_partial_solve_wit_6_pure_split_goal_1 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (data: Z) (out: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (numlen_v: Z) (ch_v: Z) (sum_v: Z) (n_v: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (i: Z) (tpl: Z) (row_ptr: Z) (PreH1 : (t_v <= INT_MAX)) (PreH2 : (k_v <= INT_MAX)) (PreH3 : (outlen_v <= INT_MAX)) (PreH4 : (numlen_v <= INT_MAX)) (PreH5 : (ch_v <= INT_MAX)) (PreH6 : (sum_v <= INT_MAX)) (PreH7 : (n_v <= INT_MAX)) (PreH8 : (lst_size_pre <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (t_v >= INT_MIN)) (PreH11 : (k_v >= INT_MIN)) (PreH12 : (outlen_v >= INT_MIN)) (PreH13 : (numlen_v >= INT_MIN)) (PreH14 : (ch_v >= INT_MIN)) (PreH15 : (sum_v >= INT_MIN)) (PreH16 : (n_v >= INT_MIN)) (PreH17 : (lst_size_pre >= INT_MIN)) (PreH18 : (i >= INT_MIN)) (PreH19 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH20 : (0 <= i)) (PreH21 : (i < lst_size_pre)) (PreH22 : (0 <= ((StringLength (template_literal_113)) + 1 ))) (PreH23 : (i < lst_size_pre)) (PreH24 : (tpl = (LitMap (template_literal_113)))) (PreH25 : ((StringLength (template_literal_113)) = 56)) (PreH26 : (0 <= i)) (PreH27 : (i <= lst_size_pre)) (PreH28 : ((Zlength (output_ptrs)) = i)) (PreH29 : (odd_count_state_113 rows i output_rows )) (PreH30 : (rows_well_formed_113 rows lst_size_pre )) (PreH31 : (problem_113_pre_z rows )) (PreH32 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH33 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "sum" ) )) # Int  |-> sum_v)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> numlen_v)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.undef_full numbuf 32 )
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) ) ”
.

Definition odd_count_partial_solve_wit_6_pure_split_goal_2 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (data: Z) (out: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (numlen_v: Z) (ch_v: Z) (sum_v: Z) (n_v: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (i: Z) (tpl: Z) (row_ptr: Z) (PreH1 : (t_v <= INT_MAX)) (PreH2 : (k_v <= INT_MAX)) (PreH3 : (outlen_v <= INT_MAX)) (PreH4 : (numlen_v <= INT_MAX)) (PreH5 : (ch_v <= INT_MAX)) (PreH6 : (sum_v <= INT_MAX)) (PreH7 : (n_v <= INT_MAX)) (PreH8 : (lst_size_pre <= INT_MAX)) (PreH9 : (i <= INT_MAX)) (PreH10 : (t_v >= INT_MIN)) (PreH11 : (k_v >= INT_MIN)) (PreH12 : (outlen_v >= INT_MIN)) (PreH13 : (numlen_v >= INT_MIN)) (PreH14 : (ch_v >= INT_MIN)) (PreH15 : (sum_v >= INT_MIN)) (PreH16 : (n_v >= INT_MIN)) (PreH17 : (lst_size_pre >= INT_MIN)) (PreH18 : (i >= INT_MIN)) (PreH19 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH20 : (0 <= i)) (PreH21 : (i < lst_size_pre)) (PreH22 : (0 <= ((StringLength (template_literal_113)) + 1 ))) (PreH23 : (i < lst_size_pre)) (PreH24 : (tpl = (LitMap (template_literal_113)))) (PreH25 : ((StringLength (template_literal_113)) = 56)) (PreH26 : (0 <= i)) (PreH27 : (i <= lst_size_pre)) (PreH28 : ((Zlength (output_ptrs)) = i)) (PreH29 : (odd_count_state_113 rows i output_rows )) (PreH30 : (rows_well_formed_113 rows lst_size_pre )) (PreH31 : (problem_113_pre_z rows )) (PreH32 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH33 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "sum" ) )) # Int  |-> sum_v)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> numlen_v)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.undef_full numbuf 32 )
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX) ”
.

Definition odd_count_partial_solve_wit_6_aux := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (data: Z) (out: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (i: Z) (tpl: Z) (row_ptr: Z) (PreH1 : (0 <= i)) (PreH2 : (i < lst_size_pre)) (PreH3 : (0 <= ((StringLength (template_literal_113)) + 1 ))) (PreH4 : (i < lst_size_pre)) (PreH5 : (tpl = (LitMap (template_literal_113)))) (PreH6 : ((StringLength (template_literal_113)) = 56)) (PreH7 : (0 <= i)) (PreH8 : (i <= lst_size_pre)) (PreH9 : ((Zlength (output_ptrs)) = i)) (PreH10 : (odd_count_state_113 rows i output_rows )) (PreH11 : (rows_well_formed_113 rows lst_size_pre )) (PreH12 : (problem_113_pre_z rows )) (PreH13 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH14 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX) ” 
  &&  “ (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) ) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= ((StringLength (template_literal_113)) + 1 )) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ ((StringLength (template_literal_113)) = 56) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size_pre) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ”
  &&  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
.

Definition odd_count_partial_solve_wit_6 := odd_count_partial_solve_wit_6_pure -> odd_count_partial_solve_wit_6_aux.

Definition odd_count_partial_solve_wit_7_pure := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (data: Z) (out: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (t_v: Z) (k_v: Z) (outlen_v: Z) (numlen_v: Z) (ch_v: Z) (sum: Z) (n: Z) (j: Z) (row_ptr: Z) (i: Z) (tpl: Z) (PreH1 : (j >= n)) (PreH2 : (tpl = (LitMap (template_literal_113)))) (PreH3 : ((StringLength (template_literal_113)) = 56)) (PreH4 : (0 <= i)) (PreH5 : (i < lst_size_pre)) (PreH6 : (0 <= j)) (PreH7 : (j <= n)) (PreH8 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH9 : (n < INT_MAX)) (PreH10 : (0 <= sum)) (PreH11 : (sum <= j)) (PreH12 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH13 : ((Zlength (output_ptrs)) = i)) (PreH14 : (odd_count_state_113 rows i output_rows )) (PreH15 : (rows_well_formed_113 rows lst_size_pre )) (PreH16 : (problem_113_pre_z rows )) (PreH17 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH18 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> numlen_v)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.undef_full numbuf 32 )
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (0 <= sum) ” 
  &&  “ (sum < INT_MAX) ” 
  &&  “ (((Zlength ((decimal_digits_113 (sum)))) + 1 ) < 32) ” 
  &&  “ (((Zlength ((decimal_digits_113 ((odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 ((Zlength (output_ptrs))) (rows))))) (j)))))) + 1 ) < 32) ”
) \/
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (data: Z) (out: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (t_v: Z) (k_v: Z) (outlen_v: Z) (numlen_v: Z) (ch_v: Z) (sum: Z) (n: Z) (j: Z) (row_ptr: Z) (i: Z) (tpl: Z) (PreH1 : (t_v <= INT_MAX)) (PreH2 : (k_v <= INT_MAX)) (PreH3 : (outlen_v <= INT_MAX)) (PreH4 : (numlen_v <= INT_MAX)) (PreH5 : (ch_v <= INT_MAX)) (PreH6 : (sum <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (lst_size_pre <= INT_MAX)) (PreH10 : (t_v >= INT_MIN)) (PreH11 : (k_v >= INT_MIN)) (PreH12 : (outlen_v >= INT_MIN)) (PreH13 : (numlen_v >= INT_MIN)) (PreH14 : (ch_v >= INT_MIN)) (PreH15 : (sum >= INT_MIN)) (PreH16 : (n >= INT_MIN)) (PreH17 : (i >= INT_MIN)) (PreH18 : (lst_size_pre >= INT_MIN)) (PreH19 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH20 : (0 <= ((StringLength (template_literal_113)) + 1 ))) (PreH21 : (j >= n)) (PreH22 : (tpl = (LitMap (template_literal_113)))) (PreH23 : ((StringLength (template_literal_113)) = 56)) (PreH24 : (0 <= i)) (PreH25 : (i < lst_size_pre)) (PreH26 : (0 <= j)) (PreH27 : (j <= n)) (PreH28 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH29 : (n < INT_MAX)) (PreH30 : (0 <= sum)) (PreH31 : (sum <= j)) (PreH32 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH33 : ((Zlength (output_ptrs)) = i)) (PreH34 : (odd_count_state_113 rows i output_rows )) (PreH35 : (rows_well_formed_113 rows lst_size_pre )) (PreH36 : (problem_113_pre_z rows )) (PreH37 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH38 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> numlen_v)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.undef_full numbuf 32 )
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (((Zlength ((decimal_digits_113 ((odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 ((Zlength (output_ptrs))) (rows))))) (j)))))) + 1 ) < 32) ” 
  &&  “ (((Zlength ((decimal_digits_113 (sum)))) + 1 ) < 32) ”
).

Definition odd_count_partial_solve_wit_7_pure_split_goal_1 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (data: Z) (out: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (t_v: Z) (k_v: Z) (outlen_v: Z) (numlen_v: Z) (ch_v: Z) (sum: Z) (n: Z) (j: Z) (row_ptr: Z) (i: Z) (tpl: Z) (PreH1 : (t_v <= INT_MAX)) (PreH2 : (k_v <= INT_MAX)) (PreH3 : (outlen_v <= INT_MAX)) (PreH4 : (numlen_v <= INT_MAX)) (PreH5 : (ch_v <= INT_MAX)) (PreH6 : (sum <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (lst_size_pre <= INT_MAX)) (PreH10 : (t_v >= INT_MIN)) (PreH11 : (k_v >= INT_MIN)) (PreH12 : (outlen_v >= INT_MIN)) (PreH13 : (numlen_v >= INT_MIN)) (PreH14 : (ch_v >= INT_MIN)) (PreH15 : (sum >= INT_MIN)) (PreH16 : (n >= INT_MIN)) (PreH17 : (i >= INT_MIN)) (PreH18 : (lst_size_pre >= INT_MIN)) (PreH19 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH20 : (0 <= ((StringLength (template_literal_113)) + 1 ))) (PreH21 : (j >= n)) (PreH22 : (tpl = (LitMap (template_literal_113)))) (PreH23 : ((StringLength (template_literal_113)) = 56)) (PreH24 : (0 <= i)) (PreH25 : (i < lst_size_pre)) (PreH26 : (0 <= j)) (PreH27 : (j <= n)) (PreH28 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH29 : (n < INT_MAX)) (PreH30 : (0 <= sum)) (PreH31 : (sum <= j)) (PreH32 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH33 : ((Zlength (output_ptrs)) = i)) (PreH34 : (odd_count_state_113 rows i output_rows )) (PreH35 : (rows_well_formed_113 rows lst_size_pre )) (PreH36 : (problem_113_pre_z rows )) (PreH37 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH38 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> numlen_v)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.undef_full numbuf 32 )
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (((Zlength ((decimal_digits_113 ((odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 ((Zlength (output_ptrs))) (rows))))) (j)))))) + 1 ) < 32) ”
.

Definition odd_count_partial_solve_wit_7_pure_split_goal_2 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (data: Z) (out: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (t_v: Z) (k_v: Z) (outlen_v: Z) (numlen_v: Z) (ch_v: Z) (sum: Z) (n: Z) (j: Z) (row_ptr: Z) (i: Z) (tpl: Z) (PreH1 : (t_v <= INT_MAX)) (PreH2 : (k_v <= INT_MAX)) (PreH3 : (outlen_v <= INT_MAX)) (PreH4 : (numlen_v <= INT_MAX)) (PreH5 : (ch_v <= INT_MAX)) (PreH6 : (sum <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (lst_size_pre <= INT_MAX)) (PreH10 : (t_v >= INT_MIN)) (PreH11 : (k_v >= INT_MIN)) (PreH12 : (outlen_v >= INT_MIN)) (PreH13 : (numlen_v >= INT_MIN)) (PreH14 : (ch_v >= INT_MIN)) (PreH15 : (sum >= INT_MIN)) (PreH16 : (n >= INT_MIN)) (PreH17 : (i >= INT_MIN)) (PreH18 : (lst_size_pre >= INT_MIN)) (PreH19 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH20 : (0 <= ((StringLength (template_literal_113)) + 1 ))) (PreH21 : (j >= n)) (PreH22 : (tpl = (LitMap (template_literal_113)))) (PreH23 : ((StringLength (template_literal_113)) = 56)) (PreH24 : (0 <= i)) (PreH25 : (i < lst_size_pre)) (PreH26 : (0 <= j)) (PreH27 : (j <= n)) (PreH28 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH29 : (n < INT_MAX)) (PreH30 : (0 <= sum)) (PreH31 : (sum <= j)) (PreH32 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH33 : ((Zlength (output_ptrs)) = i)) (PreH34 : (odd_count_state_113 rows i output_rows )) (PreH35 : (rows_well_formed_113 rows lst_size_pre )) (PreH36 : (problem_113_pre_z rows )) (PreH37 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH38 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> numlen_v)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.undef_full numbuf 32 )
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (((Zlength ((decimal_digits_113 (sum)))) + 1 ) < 32) ”
.

Definition odd_count_partial_solve_wit_7_aux := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (data: Z) (out: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (sum: Z) (n: Z) (j: Z) (row_ptr: Z) (i: Z) (tpl: Z) (PreH1 : (j >= n)) (PreH2 : (tpl = (LitMap (template_literal_113)))) (PreH3 : ((StringLength (template_literal_113)) = 56)) (PreH4 : (0 <= i)) (PreH5 : (i < lst_size_pre)) (PreH6 : (0 <= j)) (PreH7 : (j <= n)) (PreH8 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH9 : (n < INT_MAX)) (PreH10 : (0 <= sum)) (PreH11 : (sum <= j)) (PreH12 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH13 : ((Zlength (output_ptrs)) = i)) (PreH14 : (odd_count_state_113 rows i output_rows )) (PreH15 : (rows_well_formed_113 rows lst_size_pre )) (PreH16 : (problem_113_pre_z rows )) (PreH17 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH18 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (0 <= sum) ” 
  &&  “ (sum < INT_MAX) ” 
  &&  “ (((Zlength ((decimal_digits_113 (sum)))) + 1 ) < 32) ” 
  &&  “ (((Zlength ((decimal_digits_113 ((odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 ((Zlength (output_ptrs))) (rows))))) (j)))))) + 1 ) < 32) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 )) ” 
  &&  “ (0 <= ((StringLength (template_literal_113)) + 1 )) ” 
  &&  “ (j >= n) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ ((StringLength (template_literal_113)) = 56) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= n) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= j) ” 
  &&  “ (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j))) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ”
  &&  (CharArray.undef_full numbuf 32 )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
.

Definition odd_count_partial_solve_wit_7 := odd_count_partial_solve_wit_7_pure -> odd_count_partial_solve_wit_7_aux.

Definition odd_count_partial_solve_wit_8_pure := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (data: Z) (out: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (t_v: Z) (k_v: Z) (ch_v: Z) (sum: Z) (n: Z) (j: Z) (row_ptr: Z) (i: Z) (tpl: Z) (retval: Z) (PreH1 : (retval = (Zlength ((decimal_digits_113 (sum)))))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (0 <= ((StringLength (template_literal_113)) + 1 ))) (PreH4 : (j >= n)) (PreH5 : (tpl = (LitMap (template_literal_113)))) (PreH6 : ((StringLength (template_literal_113)) = 56)) (PreH7 : (0 <= i)) (PreH8 : (i < lst_size_pre)) (PreH9 : (0 <= j)) (PreH10 : (j <= n)) (PreH11 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH12 : (n < INT_MAX)) (PreH13 : (0 <= sum)) (PreH14 : (sum <= j)) (PreH15 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH16 : ((Zlength (output_ptrs)) = i)) (PreH17 : (odd_count_state_113 rows i output_rows )) (PreH18 : (rows_well_formed_113 rows lst_size_pre )) (PreH19 : (problem_113_pre_z rows )) (PreH20 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH21 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  ((( &( "row_out" ) )) # Ptr  |->_)
  **  (CharArray.full numbuf retval (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> retval)
  **  ((( &( "outlen" ) )) # Int  |-> (56 + (4 * (retval - 1 ) ) ))
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (((56 + (4 * (retval - 1 ) ) ) + 1 ) > 0) ” 
  &&  “ (((56 + (4 * (retval - 1 ) ) ) + 1 ) < INT_MAX) ”
) \/
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (data: Z) (out: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (t_v: Z) (k_v: Z) (ch_v: Z) (sum: Z) (n: Z) (j: Z) (row_ptr: Z) (i: Z) (tpl: Z) (retval: Z) (PreH1 : (t_v <= INT_MAX)) (PreH2 : (k_v <= INT_MAX)) (PreH3 : ((56 + (4 * (retval - 1 ) ) ) <= INT_MAX)) (PreH4 : (retval <= INT_MAX)) (PreH5 : (ch_v <= INT_MAX)) (PreH6 : (sum <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (lst_size_pre <= INT_MAX)) (PreH10 : (t_v >= INT_MIN)) (PreH11 : (k_v >= INT_MIN)) (PreH12 : ((56 + (4 * (retval - 1 ) ) ) >= INT_MIN)) (PreH13 : (retval >= INT_MIN)) (PreH14 : (ch_v >= INT_MIN)) (PreH15 : (sum >= INT_MIN)) (PreH16 : (n >= INT_MIN)) (PreH17 : (i >= INT_MIN)) (PreH18 : (lst_size_pre >= INT_MIN)) (PreH19 : (0 <= 1)) (PreH20 : (0 <= retval)) (PreH21 : (retval = (Zlength ((decimal_digits_113 (sum)))))) (PreH22 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH23 : (0 <= ((StringLength (template_literal_113)) + 1 ))) (PreH24 : (j >= n)) (PreH25 : (tpl = (LitMap (template_literal_113)))) (PreH26 : ((StringLength (template_literal_113)) = 56)) (PreH27 : (0 <= i)) (PreH28 : (i < lst_size_pre)) (PreH29 : (0 <= j)) (PreH30 : (j <= n)) (PreH31 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH32 : (n < INT_MAX)) (PreH33 : (0 <= sum)) (PreH34 : (sum <= j)) (PreH35 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH36 : ((Zlength (output_ptrs)) = i)) (PreH37 : (odd_count_state_113 rows i output_rows )) (PreH38 : (rows_well_formed_113 rows lst_size_pre )) (PreH39 : (problem_113_pre_z rows )) (PreH40 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH41 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  ((( &( "row_out" ) )) # Ptr  |->_)
  **  (CharArray.full numbuf retval (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> retval)
  **  ((( &( "outlen" ) )) # Int  |-> (56 + (4 * (retval - 1 ) ) ))
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (((56 + (4 * (retval - 1 ) ) ) + 1 ) < INT_MAX) ”
).

Definition odd_count_partial_solve_wit_8_pure_split_goal_1 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (data: Z) (out: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (t_v: Z) (k_v: Z) (ch_v: Z) (sum: Z) (n: Z) (j: Z) (row_ptr: Z) (i: Z) (tpl: Z) (retval: Z) (PreH1 : (t_v <= INT_MAX)) (PreH2 : (k_v <= INT_MAX)) (PreH3 : ((56 + (4 * (retval - 1 ) ) ) <= INT_MAX)) (PreH4 : (retval <= INT_MAX)) (PreH5 : (ch_v <= INT_MAX)) (PreH6 : (sum <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (lst_size_pre <= INT_MAX)) (PreH10 : (t_v >= INT_MIN)) (PreH11 : (k_v >= INT_MIN)) (PreH12 : ((56 + (4 * (retval - 1 ) ) ) >= INT_MIN)) (PreH13 : (retval >= INT_MIN)) (PreH14 : (ch_v >= INT_MIN)) (PreH15 : (sum >= INT_MIN)) (PreH16 : (n >= INT_MIN)) (PreH17 : (i >= INT_MIN)) (PreH18 : (lst_size_pre >= INT_MIN)) (PreH19 : (0 <= 1)) (PreH20 : (0 <= retval)) (PreH21 : (retval = (Zlength ((decimal_digits_113 (sum)))))) (PreH22 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH23 : (0 <= ((StringLength (template_literal_113)) + 1 ))) (PreH24 : (j >= n)) (PreH25 : (tpl = (LitMap (template_literal_113)))) (PreH26 : ((StringLength (template_literal_113)) = 56)) (PreH27 : (0 <= i)) (PreH28 : (i < lst_size_pre)) (PreH29 : (0 <= j)) (PreH30 : (j <= n)) (PreH31 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH32 : (n < INT_MAX)) (PreH33 : (0 <= sum)) (PreH34 : (sum <= j)) (PreH35 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH36 : ((Zlength (output_ptrs)) = i)) (PreH37 : (odd_count_state_113 rows i output_rows )) (PreH38 : (rows_well_formed_113 rows lst_size_pre )) (PreH39 : (problem_113_pre_z rows )) (PreH40 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH41 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  ((( &( "row_out" ) )) # Ptr  |->_)
  **  (CharArray.full numbuf retval (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> retval)
  **  ((( &( "outlen" ) )) # Int  |-> (56 + (4 * (retval - 1 ) ) ))
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (((56 + (4 * (retval - 1 ) ) ) + 1 ) < INT_MAX) ”
.

Definition odd_count_partial_solve_wit_8_aux := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (data: Z) (out: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (sum: Z) (n: Z) (j: Z) (row_ptr: Z) (i: Z) (tpl: Z) (retval: Z) (PreH1 : (retval = (Zlength ((decimal_digits_113 (sum)))))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (0 <= ((StringLength (template_literal_113)) + 1 ))) (PreH4 : (j >= n)) (PreH5 : (tpl = (LitMap (template_literal_113)))) (PreH6 : ((StringLength (template_literal_113)) = 56)) (PreH7 : (0 <= i)) (PreH8 : (i < lst_size_pre)) (PreH9 : (0 <= j)) (PreH10 : (j <= n)) (PreH11 : (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH12 : (n < INT_MAX)) (PreH13 : (0 <= sum)) (PreH14 : (sum <= j)) (PreH15 : (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j)))) (PreH16 : ((Zlength (output_ptrs)) = i)) (PreH17 : (odd_count_state_113 rows i output_rows )) (PreH18 : (rows_well_formed_113 rows lst_size_pre )) (PreH19 : (problem_113_pre_z rows )) (PreH20 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH21 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  (CharArray.full numbuf retval (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (((56 + (4 * (retval - 1 ) ) ) + 1 ) > 0) ” 
  &&  “ (((56 + (4 * (retval - 1 ) ) ) + 1 ) < INT_MAX) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval = (Zlength ((decimal_digits_113 (sum))))) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 )) ” 
  &&  “ (0 <= ((StringLength (template_literal_113)) + 1 )) ” 
  &&  “ (j >= n) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ ((StringLength (template_literal_113)) = 56) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= n) ” 
  &&  “ (n = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (0 <= sum) ” 
  &&  “ (sum <= j) ” 
  &&  “ (sum = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (j))) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ”
  &&  (CharArray.full numbuf retval (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
.

Definition odd_count_partial_solve_wit_8 := odd_count_partial_solve_wit_8_pure -> odd_count_partial_solve_wit_8_aux.

Definition odd_count_partial_solve_wit_9 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (row_out: Z) (data: Z) (out: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (k: Z) (out_content: (@list Z)) (outlen: Z) (sum: Z) (numlen: Z) (t: Z) (row_ptr: Z) (i: Z) (tpl: Z) (PreH1 : (t < 56)) (PreH2 : (tpl = (LitMap (template_literal_113)))) (PreH3 : (0 <= i)) (PreH4 : (i < lst_size_pre)) (PreH5 : (0 <= t)) (PreH6 : (t <= 56)) (PreH7 : ((StringLength (template_literal_113)) = 56)) (PreH8 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH9 : (outlen = (52 + (4 * numlen ) ))) (PreH10 : (1 <= numlen)) (PreH11 : (numlen < 31)) (PreH12 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH13 : (template_fill_state_113 t (decimal_digits_113 (sum)) k out_content )) (PreH14 : (k <= outlen)) (PreH15 : ((Zlength (output_ptrs)) = i)) (PreH16 : (odd_count_state_113 rows i output_rows )) (PreH17 : (rows_well_formed_113 rows lst_size_pre )) (PreH18 : (problem_113_pre_z rows )) (PreH19 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH20 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.full row_out k out_content )
  **  (CharArray.undef_seg row_out k (outlen + 1 ) )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 )) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (0 <= numlen) ” 
  &&  “ (0 <= k) ” 
  &&  “ (t < 56) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= t) ” 
  &&  “ (t <= 56) ” 
  &&  “ ((StringLength (template_literal_113)) = 56) ” 
  &&  “ (numlen = (Zlength ((decimal_digits_113 (sum))))) ” 
  &&  “ (outlen = (52 + (4 * numlen ) )) ” 
  &&  “ (1 <= numlen) ” 
  &&  “ (numlen < 31) ” 
  &&  “ (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (template_fill_state_113 t (decimal_digits_113 (sum)) k out_content ) ” 
  &&  “ (k <= outlen) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ”
  &&  (((tpl + (t * sizeof(CHAR) ) )) # Char  |-> (Znth t (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0))
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  (CharArray.missing_i tpl t 0 ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.full row_out k out_content )
  **  (CharArray.undef_seg row_out k (outlen + 1 ) )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
.

Definition odd_count_partial_solve_wit_10_pure := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_content: (@list Z)) (row_ptr: Z) (n_v: Z) (tpl: Z) (i: Z) (t: Z) (ch: Z) (numlen: Z) (sum: Z) (outlen: Z) (k: Z) (out: Z) (data: Z) (row_out: Z) (numbuf: Z) (PreH1 : (tpl = (LitMap (template_literal_113)))) (PreH2 : ((StringLength (template_literal_113)) = 56)) (PreH3 : (0 <= i)) (PreH4 : (i < lst_size_pre)) (PreH5 : (0 <= t)) (PreH6 : (t < 56)) (PreH7 : (ch = 105)) (PreH8 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH9 : (outlen = (52 + (4 * numlen ) ))) (PreH10 : (1 <= numlen)) (PreH11 : (numlen < 31)) (PreH12 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH13 : (template_fill_state_113 t (decimal_digits_113 (sum)) k out_content )) (PreH14 : (k <= outlen)) (PreH15 : ((Zlength (output_ptrs)) = i)) (PreH16 : (odd_count_state_113 rows i output_rows )) (PreH17 : (rows_well_formed_113 rows lst_size_pre )) (PreH18 : (problem_113_pre_z rows )) (PreH19 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH20 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out)
  **  (CharArray.full row_out k out_content )
  **  (CharArray.undef_full (row_out + (k * sizeof(CHAR) ) ) numlen )
  **  (CharArray.undef_seg row_out (k + numlen ) (outlen + 1 ) )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (all_ascii (decimal_digits_113 (sum)) ) ” 
  &&  “ ((Zlength ((decimal_digits_113 (sum)))) = numlen) ” 
  &&  “ (0 <= numlen) ” 
  &&  “ (numlen < INT_MAX) ” 
  &&  “ (all_ascii (decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 ((Zlength (output_ptrs))) (rows)))))) ) ”
) \/
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_content: (@list Z)) (row_ptr: Z) (n_v: Z) (tpl: Z) (i: Z) (t: Z) (ch: Z) (numlen: Z) (sum: Z) (outlen: Z) (k: Z) (out: Z) (data: Z) (row_out: Z) (numbuf: Z) (PreH1 : (k <= INT_MAX)) (PreH2 : (outlen <= INT_MAX)) (PreH3 : (sum <= INT_MAX)) (PreH4 : (numlen <= INT_MAX)) (PreH5 : (ch <= INT_MAX)) (PreH6 : (t <= INT_MAX)) (PreH7 : (n_v <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (lst_size_pre <= INT_MAX)) (PreH10 : (k >= INT_MIN)) (PreH11 : (outlen >= INT_MIN)) (PreH12 : (sum >= INT_MIN)) (PreH13 : (numlen >= INT_MIN)) (PreH14 : (ch >= INT_MIN)) (PreH15 : (t >= INT_MIN)) (PreH16 : (n_v >= INT_MIN)) (PreH17 : (i >= INT_MIN)) (PreH18 : (lst_size_pre >= INT_MIN)) (PreH19 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH20 : (0 <= ((StringLength (template_literal_113)) + 1 ))) (PreH21 : (0 <= 1)) (PreH22 : (0 <= numlen)) (PreH23 : (0 <= k)) (PreH24 : (tpl = (LitMap (template_literal_113)))) (PreH25 : ((StringLength (template_literal_113)) = 56)) (PreH26 : (0 <= i)) (PreH27 : (i < lst_size_pre)) (PreH28 : (0 <= t)) (PreH29 : (t < 56)) (PreH30 : (ch = 105)) (PreH31 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH32 : (outlen = (52 + (4 * numlen ) ))) (PreH33 : (1 <= numlen)) (PreH34 : (numlen < 31)) (PreH35 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH36 : (template_fill_state_113 t (decimal_digits_113 (sum)) k out_content )) (PreH37 : (k <= outlen)) (PreH38 : ((Zlength (output_ptrs)) = i)) (PreH39 : (odd_count_state_113 rows i output_rows )) (PreH40 : (rows_well_formed_113 rows lst_size_pre )) (PreH41 : (problem_113_pre_z rows )) (PreH42 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH43 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out)
  **  (CharArray.full row_out k out_content )
  **  (CharArray.undef_full (row_out + (k * sizeof(CHAR) ) ) numlen )
  **  (CharArray.undef_seg row_out (k + numlen ) (outlen + 1 ) )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (all_ascii (decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 ((Zlength (output_ptrs))) (rows)))))) ) ” 
  &&  “ (all_ascii (decimal_digits_113 (sum)) ) ”
).

Definition odd_count_partial_solve_wit_10_pure_split_goal_1 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_content: (@list Z)) (row_ptr: Z) (n_v: Z) (tpl: Z) (i: Z) (t: Z) (ch: Z) (numlen: Z) (sum: Z) (outlen: Z) (k: Z) (out: Z) (data: Z) (row_out: Z) (numbuf: Z) (PreH1 : (k <= INT_MAX)) (PreH2 : (outlen <= INT_MAX)) (PreH3 : (sum <= INT_MAX)) (PreH4 : (numlen <= INT_MAX)) (PreH5 : (ch <= INT_MAX)) (PreH6 : (t <= INT_MAX)) (PreH7 : (n_v <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (lst_size_pre <= INT_MAX)) (PreH10 : (k >= INT_MIN)) (PreH11 : (outlen >= INT_MIN)) (PreH12 : (sum >= INT_MIN)) (PreH13 : (numlen >= INT_MIN)) (PreH14 : (ch >= INT_MIN)) (PreH15 : (t >= INT_MIN)) (PreH16 : (n_v >= INT_MIN)) (PreH17 : (i >= INT_MIN)) (PreH18 : (lst_size_pre >= INT_MIN)) (PreH19 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH20 : (0 <= ((StringLength (template_literal_113)) + 1 ))) (PreH21 : (0 <= 1)) (PreH22 : (0 <= numlen)) (PreH23 : (0 <= k)) (PreH24 : (tpl = (LitMap (template_literal_113)))) (PreH25 : ((StringLength (template_literal_113)) = 56)) (PreH26 : (0 <= i)) (PreH27 : (i < lst_size_pre)) (PreH28 : (0 <= t)) (PreH29 : (t < 56)) (PreH30 : (ch = 105)) (PreH31 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH32 : (outlen = (52 + (4 * numlen ) ))) (PreH33 : (1 <= numlen)) (PreH34 : (numlen < 31)) (PreH35 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH36 : (template_fill_state_113 t (decimal_digits_113 (sum)) k out_content )) (PreH37 : (k <= outlen)) (PreH38 : ((Zlength (output_ptrs)) = i)) (PreH39 : (odd_count_state_113 rows i output_rows )) (PreH40 : (rows_well_formed_113 rows lst_size_pre )) (PreH41 : (problem_113_pre_z rows )) (PreH42 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH43 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out)
  **  (CharArray.full row_out k out_content )
  **  (CharArray.undef_full (row_out + (k * sizeof(CHAR) ) ) numlen )
  **  (CharArray.undef_seg row_out (k + numlen ) (outlen + 1 ) )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (all_ascii (decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 ((Zlength (output_ptrs))) (rows)))))) ) ”
.

Definition odd_count_partial_solve_wit_10_pure_split_goal_2 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_content: (@list Z)) (row_ptr: Z) (n_v: Z) (tpl: Z) (i: Z) (t: Z) (ch: Z) (numlen: Z) (sum: Z) (outlen: Z) (k: Z) (out: Z) (data: Z) (row_out: Z) (numbuf: Z) (PreH1 : (k <= INT_MAX)) (PreH2 : (outlen <= INT_MAX)) (PreH3 : (sum <= INT_MAX)) (PreH4 : (numlen <= INT_MAX)) (PreH5 : (ch <= INT_MAX)) (PreH6 : (t <= INT_MAX)) (PreH7 : (n_v <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (lst_size_pre <= INT_MAX)) (PreH10 : (k >= INT_MIN)) (PreH11 : (outlen >= INT_MIN)) (PreH12 : (sum >= INT_MIN)) (PreH13 : (numlen >= INT_MIN)) (PreH14 : (ch >= INT_MIN)) (PreH15 : (t >= INT_MIN)) (PreH16 : (n_v >= INT_MIN)) (PreH17 : (i >= INT_MIN)) (PreH18 : (lst_size_pre >= INT_MIN)) (PreH19 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH20 : (0 <= ((StringLength (template_literal_113)) + 1 ))) (PreH21 : (0 <= 1)) (PreH22 : (0 <= numlen)) (PreH23 : (0 <= k)) (PreH24 : (tpl = (LitMap (template_literal_113)))) (PreH25 : ((StringLength (template_literal_113)) = 56)) (PreH26 : (0 <= i)) (PreH27 : (i < lst_size_pre)) (PreH28 : (0 <= t)) (PreH29 : (t < 56)) (PreH30 : (ch = 105)) (PreH31 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH32 : (outlen = (52 + (4 * numlen ) ))) (PreH33 : (1 <= numlen)) (PreH34 : (numlen < 31)) (PreH35 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH36 : (template_fill_state_113 t (decimal_digits_113 (sum)) k out_content )) (PreH37 : (k <= outlen)) (PreH38 : ((Zlength (output_ptrs)) = i)) (PreH39 : (odd_count_state_113 rows i output_rows )) (PreH40 : (rows_well_formed_113 rows lst_size_pre )) (PreH41 : (problem_113_pre_z rows )) (PreH42 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH43 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out)
  **  (CharArray.full row_out k out_content )
  **  (CharArray.undef_full (row_out + (k * sizeof(CHAR) ) ) numlen )
  **  (CharArray.undef_seg row_out (k + numlen ) (outlen + 1 ) )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (all_ascii (decimal_digits_113 (sum)) ) ”
.

Definition odd_count_partial_solve_wit_10_aux := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (out_content: (@list Z)) (row_ptr: Z) (tpl: Z) (i: Z) (t: Z) (ch: Z) (numlen: Z) (sum: Z) (outlen: Z) (k: Z) (out: Z) (data: Z) (row_out: Z) (numbuf: Z) (PreH1 : (tpl = (LitMap (template_literal_113)))) (PreH2 : ((StringLength (template_literal_113)) = 56)) (PreH3 : (0 <= i)) (PreH4 : (i < lst_size_pre)) (PreH5 : (0 <= t)) (PreH6 : (t < 56)) (PreH7 : (ch = 105)) (PreH8 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH9 : (outlen = (52 + (4 * numlen ) ))) (PreH10 : (1 <= numlen)) (PreH11 : (numlen < 31)) (PreH12 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH13 : (template_fill_state_113 t (decimal_digits_113 (sum)) k out_content )) (PreH14 : (k <= outlen)) (PreH15 : ((Zlength (output_ptrs)) = i)) (PreH16 : (odd_count_state_113 rows i output_rows )) (PreH17 : (rows_well_formed_113 rows lst_size_pre )) (PreH18 : (problem_113_pre_z rows )) (PreH19 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH20 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.full row_out k out_content )
  **  (CharArray.undef_full (row_out + (k * sizeof(CHAR) ) ) numlen )
  **  (CharArray.undef_seg row_out (k + numlen ) (outlen + 1 ) )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (all_ascii (decimal_digits_113 (sum)) ) ” 
  &&  “ ((Zlength ((decimal_digits_113 (sum)))) = numlen) ” 
  &&  “ (0 <= numlen) ” 
  &&  “ (numlen < INT_MAX) ” 
  &&  “ (all_ascii (decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 ((Zlength (output_ptrs))) (rows)))))) ) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 )) ” 
  &&  “ (0 <= ((StringLength (template_literal_113)) + 1 )) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (0 <= k) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ ((StringLength (template_literal_113)) = 56) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= t) ” 
  &&  “ (t < 56) ” 
  &&  “ (ch = 105) ” 
  &&  “ (numlen = (Zlength ((decimal_digits_113 (sum))))) ” 
  &&  “ (outlen = (52 + (4 * numlen ) )) ” 
  &&  “ (1 <= numlen) ” 
  &&  “ (numlen < 31) ” 
  &&  “ (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (template_fill_state_113 t (decimal_digits_113 (sum)) k out_content ) ” 
  &&  “ (k <= outlen) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ”
  &&  (CharArray.undef_full (row_out + (k * sizeof(CHAR) ) ) numlen )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.full row_out k out_content )
  **  (CharArray.undef_seg row_out (k + numlen ) (outlen + 1 ) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
.

Definition odd_count_partial_solve_wit_10 := odd_count_partial_solve_wit_10_pure -> odd_count_partial_solve_wit_10_aux.

Definition odd_count_partial_solve_wit_11 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (row_out: Z) (data: Z) (out: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (k: Z) (out_content: (@list Z)) (outlen: Z) (sum: Z) (numlen: Z) (t: Z) (row_ptr: Z) (i: Z) (tpl: Z) (PreH1 : ((Znth t (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0) <> 105)) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (0 <= 1)) (PreH4 : (0 <= numlen)) (PreH5 : (0 <= k)) (PreH6 : (t < 56)) (PreH7 : (tpl = (LitMap (template_literal_113)))) (PreH8 : (0 <= i)) (PreH9 : (i < lst_size_pre)) (PreH10 : (0 <= t)) (PreH11 : (t <= 56)) (PreH12 : ((StringLength (template_literal_113)) = 56)) (PreH13 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH14 : (outlen = (52 + (4 * numlen ) ))) (PreH15 : (1 <= numlen)) (PreH16 : (numlen < 31)) (PreH17 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH18 : (template_fill_state_113 t (decimal_digits_113 (sum)) k out_content )) (PreH19 : (k <= outlen)) (PreH20 : ((Zlength (output_ptrs)) = i)) (PreH21 : (odd_count_state_113 rows i output_rows )) (PreH22 : (rows_well_formed_113 rows lst_size_pre )) (PreH23 : (problem_113_pre_z rows )) (PreH24 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH25 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.full row_out k out_content )
  **  (CharArray.undef_seg row_out k (outlen + 1 ) )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (0 <= ((StringLength (template_literal_113)) + 1 )) ” 
  &&  “ ((Znth t (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0) <> 105) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 )) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (0 <= numlen) ” 
  &&  “ (0 <= k) ” 
  &&  “ (t < 56) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= t) ” 
  &&  “ (t <= 56) ” 
  &&  “ ((StringLength (template_literal_113)) = 56) ” 
  &&  “ (numlen = (Zlength ((decimal_digits_113 (sum))))) ” 
  &&  “ (outlen = (52 + (4 * numlen ) )) ” 
  &&  “ (1 <= numlen) ” 
  &&  “ (numlen < 31) ” 
  &&  “ (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (template_fill_state_113 t (decimal_digits_113 (sum)) k out_content ) ” 
  &&  “ (k <= outlen) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ”
  &&  (((row_out + (k * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i row_out k k (outlen + 1 ) )
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.full row_out k out_content )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
.

Definition odd_count_partial_solve_wit_12 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (row_out: Z) (data: Z) (out: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (k: Z) (out_content: (@list Z)) (outlen: Z) (sum: Z) (numlen: Z) (t: Z) (row_ptr: Z) (i: Z) (tpl: Z) (PreH1 : (t >= 56)) (PreH2 : (tpl = (LitMap (template_literal_113)))) (PreH3 : (0 <= i)) (PreH4 : (i < lst_size_pre)) (PreH5 : (0 <= t)) (PreH6 : (t <= 56)) (PreH7 : ((StringLength (template_literal_113)) = 56)) (PreH8 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH9 : (outlen = (52 + (4 * numlen ) ))) (PreH10 : (1 <= numlen)) (PreH11 : (numlen < 31)) (PreH12 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH13 : (template_fill_state_113 t (decimal_digits_113 (sum)) k out_content )) (PreH14 : (k <= outlen)) (PreH15 : ((Zlength (output_ptrs)) = i)) (PreH16 : (odd_count_state_113 rows i output_rows )) (PreH17 : (rows_well_formed_113 rows lst_size_pre )) (PreH18 : (problem_113_pre_z rows )) (PreH19 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH20 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.full row_out k out_content )
  **  (CharArray.undef_seg row_out k (outlen + 1 ) )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 )) ” 
  &&  “ (0 <= ((StringLength (template_literal_113)) + 1 )) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (0 <= numlen) ” 
  &&  “ (0 <= k) ” 
  &&  “ (t >= 56) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= t) ” 
  &&  “ (t <= 56) ” 
  &&  “ ((StringLength (template_literal_113)) = 56) ” 
  &&  “ (numlen = (Zlength ((decimal_digits_113 (sum))))) ” 
  &&  “ (outlen = (52 + (4 * numlen ) )) ” 
  &&  “ (1 <= numlen) ” 
  &&  “ (numlen < 31) ” 
  &&  “ (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (template_fill_state_113 t (decimal_digits_113 (sum)) k out_content ) ” 
  &&  “ (k <= outlen) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ”
  &&  (((row_out + (k * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  (CharArray.undef_missing_i row_out k k (outlen + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.full row_out k out_content )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
.

Definition odd_count_partial_solve_wit_13 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (row_out: Z) (data: Z) (out: Z) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (k: Z) (out_content: (@list Z)) (outlen: Z) (sum: Z) (numlen: Z) (t: Z) (row_ptr: Z) (i: Z) (tpl: Z) (PreH1 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH2 : (0 <= ((StringLength (template_literal_113)) + 1 ))) (PreH3 : (0 <= 1)) (PreH4 : (0 <= numlen)) (PreH5 : (0 <= k)) (PreH6 : (t >= 56)) (PreH7 : (tpl = (LitMap (template_literal_113)))) (PreH8 : (0 <= i)) (PreH9 : (i < lst_size_pre)) (PreH10 : (0 <= t)) (PreH11 : (t <= 56)) (PreH12 : ((StringLength (template_literal_113)) = 56)) (PreH13 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH14 : (outlen = (52 + (4 * numlen ) ))) (PreH15 : (1 <= numlen)) (PreH16 : (numlen < 31)) (PreH17 : (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows)))))) (PreH18 : (template_fill_state_113 t (decimal_digits_113 (sum)) k out_content )) (PreH19 : (k <= outlen)) (PreH20 : ((Zlength (output_ptrs)) = i)) (PreH21 : (odd_count_state_113 rows i output_rows )) (PreH22 : (rows_well_formed_113 rows lst_size_pre )) (PreH23 : (problem_113_pre_z rows )) (PreH24 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH25 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) ,
  (CharArray.full row_out (k + 1 ) (app (out_content) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg row_out (k + 1 ) (outlen + 1 ) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (0 <= (k + 1 )) ” 
  &&  “ (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 )) ” 
  &&  “ (0 <= ((StringLength (template_literal_113)) + 1 )) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (0 <= numlen) ” 
  &&  “ (0 <= k) ” 
  &&  “ (t >= 56) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (0 <= t) ” 
  &&  “ (t <= 56) ” 
  &&  “ ((StringLength (template_literal_113)) = 56) ” 
  &&  “ (numlen = (Zlength ((decimal_digits_113 (sum))))) ” 
  &&  “ (outlen = (52 + (4 * numlen ) )) ” 
  &&  “ (1 <= numlen) ” 
  &&  “ (numlen < 31) ” 
  &&  “ (sum = (odd_digit_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (template_fill_state_113 t (decimal_digits_113 (sum)) k out_content ) ” 
  &&  “ (k <= outlen) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32)) ” 
  &&  “ forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX)) ”
  &&  (((data + (i * sizeof(PTR) ) )) # Ptr  |->_)
  **  (PtrArray.undef_seg data (i + 1 ) lst_size_pre )
  **  (CharArray.full row_out (k + 1 ) (app (out_content) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg row_out (k + 1 ) (outlen + 1 ) )
  **  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
.

Definition odd_count_which_implies_wit_1 := 
(
forall (tpl: Z) (PreH1 : (tpl = (LitMap (template_literal_113)))) ,
  (GlobalStrings LitMap )
|--
  “ (tpl = (LitMap (template_literal_113))) ”
  &&  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
) \/
(
forall (tpl: Z) (PreH1 : (tpl = (LitMap (template_literal_113)))) ,
  (GlobalStrings LitMap )
|--
  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
).

Definition odd_count_which_implies_wit_1_split_goal_spatial := 
forall (tpl: Z) (PreH1 : (tpl = (LitMap (template_literal_113)))) ,
  (GlobalStrings LitMap )
|--
  (CharArray.full tpl ((StringLength (template_literal_113)) + 1 ) (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
.

Definition odd_count_which_implies_wit_2 := 
(
forall (rows: (@list (@list Z))) (lst_size: Z) (lst: Z) (i: Z) (PreH1 : (rows_well_formed_113 rows lst_size )) (PreH2 : (0 <= i)) (PreH3 : (i < lst_size)) ,
  (CharPtrArray2.full lst lst_size rows )
|--
  EX (row_ptr: Z) ,
  “ (0 <= i) ” 
  &&  “ (i < lst_size) ”
  &&  (CharPtrArray2.missing_i lst lst_size i row_ptr rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
) \/
(
forall (rows: (@list (@list Z))) (lst_size: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (rows_well_formed_113 rows lst_size )) (PreH3 : (0 <= i)) (PreH4 : (i < lst_size)) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  (CharArray.full row_ptr_2 ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
).

Definition odd_count_which_implies_wit_2_split_goal_spatial := 
forall (rows: (@list (@list Z))) (lst_size: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (rows_well_formed_113 rows lst_size )) (PreH3 : (0 <= i)) (PreH4 : (i < lst_size)) ,
  (CharArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
|--
  (CharArray.full row_ptr_2 ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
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
Axiom proof_of_odd_count_entail_wit_3_1 : odd_count_entail_wit_3_1.
Axiom proof_of_odd_count_entail_wit_3_2 : odd_count_entail_wit_3_2.
Axiom proof_of_odd_count_entail_wit_3_3 : odd_count_entail_wit_3_3.
Axiom proof_of_odd_count_entail_wit_3_4 : odd_count_entail_wit_3_4.
Axiom proof_of_odd_count_entail_wit_4 : odd_count_entail_wit_4.
Axiom proof_of_odd_count_entail_wit_5 : odd_count_entail_wit_5.
Axiom proof_of_odd_count_entail_wit_6_1 : odd_count_entail_wit_6_1.
Axiom proof_of_odd_count_entail_wit_6_2 : odd_count_entail_wit_6_2.
Axiom proof_of_odd_count_entail_wit_7 : odd_count_entail_wit_7.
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
Axiom proof_of_odd_count_partial_solve_wit_8_pure : odd_count_partial_solve_wit_8_pure.
Axiom proof_of_odd_count_partial_solve_wit_8 : odd_count_partial_solve_wit_8.
Axiom proof_of_odd_count_partial_solve_wit_9 : odd_count_partial_solve_wit_9.
Axiom proof_of_odd_count_partial_solve_wit_10_pure : odd_count_partial_solve_wit_10_pure.
Axiom proof_of_odd_count_partial_solve_wit_10 : odd_count_partial_solve_wit_10.
Axiom proof_of_odd_count_partial_solve_wit_11 : odd_count_partial_solve_wit_11.
Axiom proof_of_odd_count_partial_solve_wit_12 : odd_count_partial_solve_wit_12.
Axiom proof_of_odd_count_partial_solve_wit_13 : odd_count_partial_solve_wit_13.
Axiom proof_of_odd_count_which_implies_wit_1 : odd_count_which_implies_wit_1.
Axiom proof_of_odd_count_which_implies_wit_2 : odd_count_which_implies_wit_2.

End VC_Correct.
