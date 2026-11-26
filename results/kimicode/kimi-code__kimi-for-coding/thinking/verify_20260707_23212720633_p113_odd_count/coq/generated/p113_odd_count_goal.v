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
forall (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (out: Z) (data: Z) (cur: Z) (n: Z) (sum: Z) (ch: Z) (numlen: Z) (outlen: Z) (k: Z) (t: Z) (tpl: Z) (lst_size: Z) (lst: Z) (numbuf: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (cur = 0)) (PreH4 : (n = 0)) (PreH5 : (sum = 0)) (PreH6 : (ch = 0)) (PreH7 : (numlen = 0)) (PreH8 : (outlen = 0)) (PreH9 : (k = 0)) (PreH10 : (t = 0)) (PreH11 : (tpl = (LitMap (template_literal_113)))) (PreH12 : (output_rows = (@nil (@list Z)))) (PreH13 : (output_ptrs = (@nil Z))) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (CharPtrArray2.full lst lst_size rows )
  **  (PtrArray.undef_seg data 0 lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.undef_full numbuf 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition odd_count_safety_wit_12 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (payload: (@list Z)) (row_ptr: Z) (cur_v: Z) (sum_v: Z) (ch_v: Z) (numlen_v: Z) (outlen_v: Z) (k_v: Z) (t_v: Z) (out: Z) (data: Z) (i: Z) (numbuf: Z) (tpl: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (row_ptr = cur_v)) (PreH6 : (0 <= i)) (PreH7 : (i < lst_size_pre)) (PreH8 : (payload = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH9 : ((row_at_113 (i) (rows)) = (c_string (payload)))) (PreH10 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH11 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) (PreH12 : (odd_count_state_113 rows i output_rows )) (PreH13 : (problem_113_pre_z rows )) (PreH14 : (rows_well_formed_113 rows lst_size_pre )) (PreH15 : ((Zlength (output_rows)) = i)) (PreH16 : ((Zlength (output_ptrs)) = i)) ,
  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "sum" ) )) # Int  |-> sum_v)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> numlen_v)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.undef_full numbuf 32 )
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition odd_count_safety_wit_13 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (payload: (@list Z)) (row_ptr: Z) (cur_v: Z) (ch_v: Z) (numlen_v: Z) (outlen_v: Z) (k_v: Z) (t_v: Z) (out: Z) (data: Z) (i: Z) (numbuf: Z) (tpl: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (row_ptr = cur_v)) (PreH6 : (0 <= i)) (PreH7 : (i < lst_size_pre)) (PreH8 : (payload = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH9 : ((row_at_113 (i) (rows)) = (c_string (payload)))) (PreH10 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH11 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) (PreH12 : (odd_count_state_113 rows i output_rows )) (PreH13 : (problem_113_pre_z rows )) (PreH14 : (rows_well_formed_113 rows lst_size_pre )) (PreH15 : ((Zlength (output_rows)) = i)) (PreH16 : ((Zlength (output_ptrs)) = i)) ,
  ((( &( "j" ) )) # Int  |->_)
  **  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "sum" ) )) # Int  |-> 0)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> numlen_v)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.undef_full numbuf 32 )
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition odd_count_safety_wit_14 := 
forall (rows: (@list (@list Z))) (tpl: Z) (numbuf: Z) (lst: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (lst_size: Z) (i: Z) (payload: (@list Z)) (j_v: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (numlen_v: Z) (sum_v: Z) (n_v: Z) (cur_v: Z) (data: Z) (out: Z) (PreH1 : (j_v < n_v)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (payload = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH5 : (n_v = (Zlength (payload)))) (PreH6 : (0 <= j_v)) (PreH7 : (j_v <= n_v)) (PreH8 : (sum_v = (odd_digit_count_prefix_113 (payload) (j_v)))) (PreH9 : (valid_string payload )) (PreH10 : ((string_length (payload)) < INT_MAX)) (PreH11 : (0 <= i)) (PreH12 : (i < lst_size)) (PreH13 : (odd_count_state_113 rows i output_rows )) (PreH14 : (problem_113_pre_z rows )) (PreH15 : (rows_well_formed_113 rows lst_size )) (PreH16 : ((Zlength (output_rows)) = i)) (PreH17 : ((Zlength (output_ptrs)) = i)) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "sum" ) )) # Int  |-> sum_v)
  **  ((( &( "ch" ) )) # Int  |-> (Znth j_v (c_string (payload)) 0))
  **  ((( &( "numlen" ) )) # Int  |-> numlen_v)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "j" ) )) # Int  |-> j_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (CharPtrArray2.missing_i lst lst_size i cur_v rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
  **  (store_string cur_v payload )
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.undef_full numbuf 32 )
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (48 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 48) ”
.

Definition odd_count_safety_wit_15 := 
forall (rows: (@list (@list Z))) (tpl: Z) (numbuf: Z) (lst: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (lst_size: Z) (i: Z) (payload: (@list Z)) (j_v: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (numlen_v: Z) (sum_v: Z) (n_v: Z) (cur_v: Z) (data: Z) (out: Z) (PreH1 : ((Znth j_v (c_string (payload)) 0) >= 48)) (PreH2 : (j_v < n_v)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (payload = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH6 : (n_v = (Zlength (payload)))) (PreH7 : (0 <= j_v)) (PreH8 : (j_v <= n_v)) (PreH9 : (sum_v = (odd_digit_count_prefix_113 (payload) (j_v)))) (PreH10 : (valid_string payload )) (PreH11 : ((string_length (payload)) < INT_MAX)) (PreH12 : (0 <= i)) (PreH13 : (i < lst_size)) (PreH14 : (odd_count_state_113 rows i output_rows )) (PreH15 : (problem_113_pre_z rows )) (PreH16 : (rows_well_formed_113 rows lst_size )) (PreH17 : ((Zlength (output_rows)) = i)) (PreH18 : ((Zlength (output_ptrs)) = i)) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "sum" ) )) # Int  |-> sum_v)
  **  ((( &( "ch" ) )) # Int  |-> (Znth j_v (c_string (payload)) 0))
  **  ((( &( "numlen" ) )) # Int  |-> numlen_v)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "j" ) )) # Int  |-> j_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (CharPtrArray2.missing_i lst lst_size i cur_v rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
  **  (store_string cur_v payload )
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.undef_full numbuf 32 )
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (57 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 57) ”
.

Definition odd_count_safety_wit_16 := 
forall (rows: (@list (@list Z))) (tpl: Z) (numbuf: Z) (lst: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (lst_size: Z) (i: Z) (payload: (@list Z)) (j_v: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (numlen_v: Z) (sum_v: Z) (n_v: Z) (cur_v: Z) (data: Z) (out: Z) (PreH1 : ((Znth j_v (c_string (payload)) 0) <= 57)) (PreH2 : ((Znth j_v (c_string (payload)) 0) >= 48)) (PreH3 : (j_v < n_v)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (payload = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH7 : (n_v = (Zlength (payload)))) (PreH8 : (0 <= j_v)) (PreH9 : (j_v <= n_v)) (PreH10 : (sum_v = (odd_digit_count_prefix_113 (payload) (j_v)))) (PreH11 : (valid_string payload )) (PreH12 : ((string_length (payload)) < INT_MAX)) (PreH13 : (0 <= i)) (PreH14 : (i < lst_size)) (PreH15 : (odd_count_state_113 rows i output_rows )) (PreH16 : (problem_113_pre_z rows )) (PreH17 : (rows_well_formed_113 rows lst_size )) (PreH18 : ((Zlength (output_rows)) = i)) (PreH19 : ((Zlength (output_ptrs)) = i)) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "sum" ) )) # Int  |-> sum_v)
  **  ((( &( "ch" ) )) # Int  |-> (Znth j_v (c_string (payload)) 0))
  **  ((( &( "numlen" ) )) # Int  |-> numlen_v)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "j" ) )) # Int  |-> j_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (CharPtrArray2.missing_i lst lst_size i cur_v rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
  **  (store_string cur_v payload )
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.undef_full numbuf 32 )
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (((Znth j_v (c_string (payload)) 0) <> (INT_MIN)) \/ (2 <> (-1))) ” 
  &&  “ (2 <> 0) ”
.

Definition odd_count_safety_wit_17 := 
forall (rows: (@list (@list Z))) (tpl: Z) (numbuf: Z) (lst: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (lst_size: Z) (i: Z) (payload: (@list Z)) (j_v: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (numlen_v: Z) (sum_v: Z) (n_v: Z) (cur_v: Z) (data: Z) (out: Z) (PreH1 : ((Znth j_v (c_string (payload)) 0) <= 57)) (PreH2 : ((Znth j_v (c_string (payload)) 0) >= 48)) (PreH3 : (j_v < n_v)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (payload = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH7 : (n_v = (Zlength (payload)))) (PreH8 : (0 <= j_v)) (PreH9 : (j_v <= n_v)) (PreH10 : (sum_v = (odd_digit_count_prefix_113 (payload) (j_v)))) (PreH11 : (valid_string payload )) (PreH12 : ((string_length (payload)) < INT_MAX)) (PreH13 : (0 <= i)) (PreH14 : (i < lst_size)) (PreH15 : (odd_count_state_113 rows i output_rows )) (PreH16 : (problem_113_pre_z rows )) (PreH17 : (rows_well_formed_113 rows lst_size )) (PreH18 : ((Zlength (output_rows)) = i)) (PreH19 : ((Zlength (output_ptrs)) = i)) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "sum" ) )) # Int  |-> sum_v)
  **  ((( &( "ch" ) )) # Int  |-> (Znth j_v (c_string (payload)) 0))
  **  ((( &( "numlen" ) )) # Int  |-> numlen_v)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "j" ) )) # Int  |-> j_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (CharPtrArray2.missing_i lst lst_size i cur_v rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
  **  (store_string cur_v payload )
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.undef_full numbuf 32 )
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition odd_count_safety_wit_18 := 
forall (rows: (@list (@list Z))) (tpl: Z) (numbuf: Z) (lst: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (lst_size: Z) (i: Z) (payload: (@list Z)) (j_v: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (numlen_v: Z) (sum_v: Z) (n_v: Z) (cur_v: Z) (data: Z) (out: Z) (PreH1 : ((Znth j_v (c_string (payload)) 0) <= 57)) (PreH2 : ((Znth j_v (c_string (payload)) 0) >= 48)) (PreH3 : (j_v < n_v)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (payload = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH7 : (n_v = (Zlength (payload)))) (PreH8 : (0 <= j_v)) (PreH9 : (j_v <= n_v)) (PreH10 : (sum_v = (odd_digit_count_prefix_113 (payload) (j_v)))) (PreH11 : (valid_string payload )) (PreH12 : ((string_length (payload)) < INT_MAX)) (PreH13 : (0 <= i)) (PreH14 : (i < lst_size)) (PreH15 : (odd_count_state_113 rows i output_rows )) (PreH16 : (problem_113_pre_z rows )) (PreH17 : (rows_well_formed_113 rows lst_size )) (PreH18 : ((Zlength (output_rows)) = i)) (PreH19 : ((Zlength (output_ptrs)) = i)) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "sum" ) )) # Int  |-> sum_v)
  **  ((( &( "ch" ) )) # Int  |-> (Znth j_v (c_string (payload)) 0))
  **  ((( &( "numlen" ) )) # Int  |-> numlen_v)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "j" ) )) # Int  |-> j_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (CharPtrArray2.missing_i lst lst_size i cur_v rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
  **  (store_string cur_v payload )
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.undef_full numbuf 32 )
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition odd_count_safety_wit_19 := 
(
forall (rows: (@list (@list Z))) (tpl: Z) (numbuf: Z) (lst: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (lst_size: Z) (i: Z) (payload: (@list Z)) (j_v: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (numlen_v: Z) (sum_v: Z) (n_v: Z) (cur_v: Z) (data: Z) (out: Z) (PreH1 : (((Znth j_v (c_string (payload)) 0) % ( 2 ) ) = 1)) (PreH2 : ((Znth j_v (c_string (payload)) 0) <= 57)) (PreH3 : ((Znth j_v (c_string (payload)) 0) >= 48)) (PreH4 : (j_v < n_v)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (payload = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH8 : (n_v = (Zlength (payload)))) (PreH9 : (0 <= j_v)) (PreH10 : (j_v <= n_v)) (PreH11 : (sum_v = (odd_digit_count_prefix_113 (payload) (j_v)))) (PreH12 : (valid_string payload )) (PreH13 : ((string_length (payload)) < INT_MAX)) (PreH14 : (0 <= i)) (PreH15 : (i < lst_size)) (PreH16 : (odd_count_state_113 rows i output_rows )) (PreH17 : (problem_113_pre_z rows )) (PreH18 : (rows_well_formed_113 rows lst_size )) (PreH19 : ((Zlength (output_rows)) = i)) (PreH20 : ((Zlength (output_ptrs)) = i)) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "sum" ) )) # Int  |-> sum_v)
  **  ((( &( "ch" ) )) # Int  |-> (Znth j_v (c_string (payload)) 0))
  **  ((( &( "numlen" ) )) # Int  |-> numlen_v)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "j" ) )) # Int  |-> j_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (CharPtrArray2.missing_i lst lst_size i cur_v rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
  **  (store_string cur_v payload )
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.undef_full numbuf 32 )
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((sum_v + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (sum_v + 1 )) ”
) \/
(
forall (rows: (@list (@list Z))) (tpl: Z) (numbuf: Z) (lst: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (lst_size: Z) (i: Z) (payload: (@list Z)) (j_v: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (numlen_v: Z) (sum_v: Z) (n_v: Z) (cur_v: Z) (data: Z) (out: Z) (PreH1 : (((Znth j_v (c_string (payload)) 0) % ( 2 ) ) = 1)) (PreH2 : ((Znth j_v (c_string (payload)) 0) <= 57)) (PreH3 : ((Znth j_v (c_string (payload)) 0) >= 48)) (PreH4 : (j_v < n_v)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (payload = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH8 : (n_v = (Zlength (payload)))) (PreH9 : (0 <= j_v)) (PreH10 : (j_v <= n_v)) (PreH11 : (sum_v = (odd_digit_count_prefix_113 (payload) (j_v)))) (PreH12 : (valid_string payload )) (PreH13 : ((string_length (payload)) < INT_MAX)) (PreH14 : (0 <= i)) (PreH15 : (i < lst_size)) (PreH16 : (odd_count_state_113 rows i output_rows )) (PreH17 : (problem_113_pre_z rows )) (PreH18 : (rows_well_formed_113 rows lst_size )) (PreH19 : ((Zlength (output_rows)) = i)) (PreH20 : ((Zlength (output_ptrs)) = i)) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "sum" ) )) # Int  |-> sum_v)
  **  ((( &( "ch" ) )) # Int  |-> (Znth j_v (c_string (payload)) 0))
  **  ((( &( "numlen" ) )) # Int  |-> numlen_v)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "j" ) )) # Int  |-> j_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (CharPtrArray2.missing_i lst lst_size i cur_v rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
  **  (store_string cur_v payload )
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.undef_full numbuf 32 )
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((sum_v + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (sum_v + 1 )) ”
).

Definition odd_count_safety_wit_19_split_goal_1 := 
forall (rows: (@list (@list Z))) (tpl: Z) (numbuf: Z) (lst: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (lst_size: Z) (i: Z) (payload: (@list Z)) (j_v: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (numlen_v: Z) (sum_v: Z) (n_v: Z) (cur_v: Z) (data: Z) (out: Z) (PreH1 : (((Znth j_v (c_string (payload)) 0) % ( 2 ) ) = 1)) (PreH2 : ((Znth j_v (c_string (payload)) 0) <= 57)) (PreH3 : ((Znth j_v (c_string (payload)) 0) >= 48)) (PreH4 : (j_v < n_v)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (payload = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH8 : (n_v = (Zlength (payload)))) (PreH9 : (0 <= j_v)) (PreH10 : (j_v <= n_v)) (PreH11 : (sum_v = (odd_digit_count_prefix_113 (payload) (j_v)))) (PreH12 : (valid_string payload )) (PreH13 : ((string_length (payload)) < INT_MAX)) (PreH14 : (0 <= i)) (PreH15 : (i < lst_size)) (PreH16 : (odd_count_state_113 rows i output_rows )) (PreH17 : (problem_113_pre_z rows )) (PreH18 : (rows_well_formed_113 rows lst_size )) (PreH19 : ((Zlength (output_rows)) = i)) (PreH20 : ((Zlength (output_ptrs)) = i)) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "sum" ) )) # Int  |-> sum_v)
  **  ((( &( "ch" ) )) # Int  |-> (Znth j_v (c_string (payload)) 0))
  **  ((( &( "numlen" ) )) # Int  |-> numlen_v)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "j" ) )) # Int  |-> j_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (CharPtrArray2.missing_i lst lst_size i cur_v rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
  **  (store_string cur_v payload )
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.undef_full numbuf 32 )
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((sum_v + 1 ) <= INT_MAX) ”
.

Definition odd_count_safety_wit_19_split_goal_2 := 
forall (rows: (@list (@list Z))) (tpl: Z) (numbuf: Z) (lst: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (lst_size: Z) (i: Z) (payload: (@list Z)) (j_v: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (numlen_v: Z) (sum_v: Z) (n_v: Z) (cur_v: Z) (data: Z) (out: Z) (PreH1 : (((Znth j_v (c_string (payload)) 0) % ( 2 ) ) = 1)) (PreH2 : ((Znth j_v (c_string (payload)) 0) <= 57)) (PreH3 : ((Znth j_v (c_string (payload)) 0) >= 48)) (PreH4 : (j_v < n_v)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (payload = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH8 : (n_v = (Zlength (payload)))) (PreH9 : (0 <= j_v)) (PreH10 : (j_v <= n_v)) (PreH11 : (sum_v = (odd_digit_count_prefix_113 (payload) (j_v)))) (PreH12 : (valid_string payload )) (PreH13 : ((string_length (payload)) < INT_MAX)) (PreH14 : (0 <= i)) (PreH15 : (i < lst_size)) (PreH16 : (odd_count_state_113 rows i output_rows )) (PreH17 : (problem_113_pre_z rows )) (PreH18 : (rows_well_formed_113 rows lst_size )) (PreH19 : ((Zlength (output_rows)) = i)) (PreH20 : ((Zlength (output_ptrs)) = i)) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "sum" ) )) # Int  |-> sum_v)
  **  ((( &( "ch" ) )) # Int  |-> (Znth j_v (c_string (payload)) 0))
  **  ((( &( "numlen" ) )) # Int  |-> numlen_v)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "j" ) )) # Int  |-> j_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (CharPtrArray2.missing_i lst lst_size i cur_v rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
  **  (store_string cur_v payload )
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.undef_full numbuf 32 )
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((INT_MIN) <= (sum_v + 1 )) ”
.

Definition odd_count_safety_wit_20 := 
forall (rows: (@list (@list Z))) (tpl: Z) (numbuf: Z) (lst: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (lst_size: Z) (i: Z) (payload: (@list Z)) (j_v: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (numlen_v: Z) (sum_v: Z) (n_v: Z) (cur_v: Z) (data: Z) (out: Z) (PreH1 : (((Znth j_v (c_string (payload)) 0) % ( 2 ) ) = 1)) (PreH2 : ((Znth j_v (c_string (payload)) 0) <= 57)) (PreH3 : ((Znth j_v (c_string (payload)) 0) >= 48)) (PreH4 : (j_v < n_v)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (payload = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH8 : (n_v = (Zlength (payload)))) (PreH9 : (0 <= j_v)) (PreH10 : (j_v <= n_v)) (PreH11 : (sum_v = (odd_digit_count_prefix_113 (payload) (j_v)))) (PreH12 : (valid_string payload )) (PreH13 : ((string_length (payload)) < INT_MAX)) (PreH14 : (0 <= i)) (PreH15 : (i < lst_size)) (PreH16 : (odd_count_state_113 rows i output_rows )) (PreH17 : (problem_113_pre_z rows )) (PreH18 : (rows_well_formed_113 rows lst_size )) (PreH19 : ((Zlength (output_rows)) = i)) (PreH20 : ((Zlength (output_ptrs)) = i)) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "sum" ) )) # Int  |-> sum_v)
  **  ((( &( "ch" ) )) # Int  |-> (Znth j_v (c_string (payload)) 0))
  **  ((( &( "numlen" ) )) # Int  |-> numlen_v)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "j" ) )) # Int  |-> j_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (CharPtrArray2.missing_i lst lst_size i cur_v rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
  **  (store_string cur_v payload )
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.undef_full numbuf 32 )
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition odd_count_safety_wit_21 := 
forall (rows: (@list (@list Z))) (tpl: Z) (numbuf: Z) (lst: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (lst_size: Z) (i: Z) (payload: (@list Z)) (j_v: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (numlen_v: Z) (sum_v: Z) (n_v: Z) (cur_v: Z) (data: Z) (out: Z) (PreH1 : (((Znth j_v (c_string (payload)) 0) % ( 2 ) ) = 1)) (PreH2 : ((Znth j_v (c_string (payload)) 0) <= 57)) (PreH3 : ((Znth j_v (c_string (payload)) 0) >= 48)) (PreH4 : (j_v < n_v)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (payload = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH8 : (n_v = (Zlength (payload)))) (PreH9 : (0 <= j_v)) (PreH10 : (j_v <= n_v)) (PreH11 : (sum_v = (odd_digit_count_prefix_113 (payload) (j_v)))) (PreH12 : (valid_string payload )) (PreH13 : ((string_length (payload)) < INT_MAX)) (PreH14 : (0 <= i)) (PreH15 : (i < lst_size)) (PreH16 : (odd_count_state_113 rows i output_rows )) (PreH17 : (problem_113_pre_z rows )) (PreH18 : (rows_well_formed_113 rows lst_size )) (PreH19 : ((Zlength (output_rows)) = i)) (PreH20 : ((Zlength (output_ptrs)) = i)) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "sum" ) )) # Int  |-> (sum_v + 1 ))
  **  ((( &( "ch" ) )) # Int  |-> (Znth j_v (c_string (payload)) 0))
  **  ((( &( "numlen" ) )) # Int  |-> numlen_v)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "j" ) )) # Int  |-> j_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (CharPtrArray2.missing_i lst lst_size i cur_v rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
  **  (store_string cur_v payload )
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.undef_full numbuf 32 )
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((j_v + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j_v + 1 )) ”
.

Definition odd_count_safety_wit_22 := 
forall (rows: (@list (@list Z))) (tpl: Z) (numbuf: Z) (lst: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (lst_size: Z) (i: Z) (payload: (@list Z)) (j_v: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (numlen_v: Z) (sum_v: Z) (n_v: Z) (cur_v: Z) (data: Z) (out: Z) (PreH1 : ((Znth j_v (c_string (payload)) 0) > 57)) (PreH2 : ((Znth j_v (c_string (payload)) 0) >= 48)) (PreH3 : (j_v < n_v)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (payload = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH7 : (n_v = (Zlength (payload)))) (PreH8 : (0 <= j_v)) (PreH9 : (j_v <= n_v)) (PreH10 : (sum_v = (odd_digit_count_prefix_113 (payload) (j_v)))) (PreH11 : (valid_string payload )) (PreH12 : ((string_length (payload)) < INT_MAX)) (PreH13 : (0 <= i)) (PreH14 : (i < lst_size)) (PreH15 : (odd_count_state_113 rows i output_rows )) (PreH16 : (problem_113_pre_z rows )) (PreH17 : (rows_well_formed_113 rows lst_size )) (PreH18 : ((Zlength (output_rows)) = i)) (PreH19 : ((Zlength (output_ptrs)) = i)) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "sum" ) )) # Int  |-> sum_v)
  **  ((( &( "ch" ) )) # Int  |-> (Znth j_v (c_string (payload)) 0))
  **  ((( &( "numlen" ) )) # Int  |-> numlen_v)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "j" ) )) # Int  |-> j_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (CharPtrArray2.missing_i lst lst_size i cur_v rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
  **  (store_string cur_v payload )
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.undef_full numbuf 32 )
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((j_v + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j_v + 1 )) ”
.

Definition odd_count_safety_wit_23 := 
forall (rows: (@list (@list Z))) (tpl: Z) (numbuf: Z) (lst: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (lst_size: Z) (i: Z) (payload: (@list Z)) (j_v: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (numlen_v: Z) (sum_v: Z) (n_v: Z) (cur_v: Z) (data: Z) (out: Z) (PreH1 : ((Znth j_v (c_string (payload)) 0) < 48)) (PreH2 : (j_v < n_v)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (payload = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH6 : (n_v = (Zlength (payload)))) (PreH7 : (0 <= j_v)) (PreH8 : (j_v <= n_v)) (PreH9 : (sum_v = (odd_digit_count_prefix_113 (payload) (j_v)))) (PreH10 : (valid_string payload )) (PreH11 : ((string_length (payload)) < INT_MAX)) (PreH12 : (0 <= i)) (PreH13 : (i < lst_size)) (PreH14 : (odd_count_state_113 rows i output_rows )) (PreH15 : (problem_113_pre_z rows )) (PreH16 : (rows_well_formed_113 rows lst_size )) (PreH17 : ((Zlength (output_rows)) = i)) (PreH18 : ((Zlength (output_ptrs)) = i)) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "sum" ) )) # Int  |-> sum_v)
  **  ((( &( "ch" ) )) # Int  |-> (Znth j_v (c_string (payload)) 0))
  **  ((( &( "numlen" ) )) # Int  |-> numlen_v)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "j" ) )) # Int  |-> j_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (CharPtrArray2.missing_i lst lst_size i cur_v rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
  **  (store_string cur_v payload )
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.undef_full numbuf 32 )
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((j_v + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j_v + 1 )) ”
.

Definition odd_count_safety_wit_24 := 
forall (rows: (@list (@list Z))) (tpl: Z) (numbuf: Z) (lst: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (lst_size: Z) (i: Z) (payload: (@list Z)) (j_v: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (numlen_v: Z) (sum_v: Z) (n_v: Z) (cur_v: Z) (data: Z) (out: Z) (PreH1 : (((Znth j_v (c_string (payload)) 0) % ( 2 ) ) <> 1)) (PreH2 : ((Znth j_v (c_string (payload)) 0) <= 57)) (PreH3 : ((Znth j_v (c_string (payload)) 0) >= 48)) (PreH4 : (j_v < n_v)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (payload = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH8 : (n_v = (Zlength (payload)))) (PreH9 : (0 <= j_v)) (PreH10 : (j_v <= n_v)) (PreH11 : (sum_v = (odd_digit_count_prefix_113 (payload) (j_v)))) (PreH12 : (valid_string payload )) (PreH13 : ((string_length (payload)) < INT_MAX)) (PreH14 : (0 <= i)) (PreH15 : (i < lst_size)) (PreH16 : (odd_count_state_113 rows i output_rows )) (PreH17 : (problem_113_pre_z rows )) (PreH18 : (rows_well_formed_113 rows lst_size )) (PreH19 : ((Zlength (output_rows)) = i)) (PreH20 : ((Zlength (output_ptrs)) = i)) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "sum" ) )) # Int  |-> sum_v)
  **  ((( &( "ch" ) )) # Int  |-> (Znth j_v (c_string (payload)) 0))
  **  ((( &( "numlen" ) )) # Int  |-> numlen_v)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "j" ) )) # Int  |-> j_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (CharPtrArray2.missing_i lst lst_size i cur_v rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
  **  (store_string cur_v payload )
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.undef_full numbuf 32 )
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((j_v + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j_v + 1 )) ”
.

Definition odd_count_safety_wit_25 := 
(
forall (rows: (@list (@list Z))) (tpl: Z) (numbuf: Z) (lst: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (lst_size: Z) (i: Z) (payload: (@list Z)) (j_v: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (ch_v: Z) (sum_v: Z) (n_v: Z) (cur_v: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (retval = (Zlength ((decimal_digits_113 (sum_v)))))) (PreH2 : (0 <= ((string_length (payload)) + 1 ))) (PreH3 : (j_v >= n_v)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (payload = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH7 : (n_v = (Zlength (payload)))) (PreH8 : (0 <= j_v)) (PreH9 : (j_v <= n_v)) (PreH10 : (sum_v = (odd_digit_count_prefix_113 (payload) (j_v)))) (PreH11 : (valid_string payload )) (PreH12 : ((string_length (payload)) < INT_MAX)) (PreH13 : (0 <= i)) (PreH14 : (i < lst_size)) (PreH15 : (odd_count_state_113 rows i output_rows )) (PreH16 : (problem_113_pre_z rows )) (PreH17 : (rows_well_formed_113 rows lst_size )) (PreH18 : ((Zlength (output_rows)) = i)) (PreH19 : ((Zlength (output_ptrs)) = i)) ,
  (CharArray.full numbuf retval (decimal_digits_113 (sum_v)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full cur_v ((string_length (payload)) + 1 ) (c_string (payload)) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "sum" ) )) # Int  |-> sum_v)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> retval)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (CharPtrArray2.missing_i lst lst_size i cur_v rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((56 + (4 * (retval - 1 ) ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (56 + (4 * (retval - 1 ) ) )) ”
) \/
(
forall (rows: (@list (@list Z))) (tpl: Z) (numbuf: Z) (lst: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (lst_size: Z) (i: Z) (payload: (@list Z)) (j_v: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (ch_v: Z) (sum_v: Z) (n_v: Z) (cur_v: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (retval = (Zlength ((decimal_digits_113 (sum_v)))))) (PreH2 : (0 <= ((string_length (payload)) + 1 ))) (PreH3 : (j_v >= n_v)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (payload = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH7 : (n_v = (Zlength (payload)))) (PreH8 : (0 <= j_v)) (PreH9 : (j_v <= n_v)) (PreH10 : (sum_v = (odd_digit_count_prefix_113 (payload) (j_v)))) (PreH11 : (valid_string payload )) (PreH12 : ((string_length (payload)) < INT_MAX)) (PreH13 : (0 <= i)) (PreH14 : (i < lst_size)) (PreH15 : (odd_count_state_113 rows i output_rows )) (PreH16 : (problem_113_pre_z rows )) (PreH17 : (rows_well_formed_113 rows lst_size )) (PreH18 : ((Zlength (output_rows)) = i)) (PreH19 : ((Zlength (output_ptrs)) = i)) ,
  (CharArray.full numbuf retval (decimal_digits_113 (sum_v)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full cur_v ((string_length (payload)) + 1 ) (c_string (payload)) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "sum" ) )) # Int  |-> sum_v)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> retval)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (CharPtrArray2.missing_i lst lst_size i cur_v rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((56 + (4 * (retval - 1 ) ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (56 + (4 * (retval - 1 ) ) )) ”
).

Definition odd_count_safety_wit_25_split_goal_1 := 
forall (rows: (@list (@list Z))) (tpl: Z) (numbuf: Z) (lst: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (lst_size: Z) (i: Z) (payload: (@list Z)) (j_v: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (ch_v: Z) (sum_v: Z) (n_v: Z) (cur_v: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (retval = (Zlength ((decimal_digits_113 (sum_v)))))) (PreH2 : (0 <= ((string_length (payload)) + 1 ))) (PreH3 : (j_v >= n_v)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (payload = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH7 : (n_v = (Zlength (payload)))) (PreH8 : (0 <= j_v)) (PreH9 : (j_v <= n_v)) (PreH10 : (sum_v = (odd_digit_count_prefix_113 (payload) (j_v)))) (PreH11 : (valid_string payload )) (PreH12 : ((string_length (payload)) < INT_MAX)) (PreH13 : (0 <= i)) (PreH14 : (i < lst_size)) (PreH15 : (odd_count_state_113 rows i output_rows )) (PreH16 : (problem_113_pre_z rows )) (PreH17 : (rows_well_formed_113 rows lst_size )) (PreH18 : ((Zlength (output_rows)) = i)) (PreH19 : ((Zlength (output_ptrs)) = i)) ,
  (CharArray.full numbuf retval (decimal_digits_113 (sum_v)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full cur_v ((string_length (payload)) + 1 ) (c_string (payload)) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "sum" ) )) # Int  |-> sum_v)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> retval)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (CharPtrArray2.missing_i lst lst_size i cur_v rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((56 + (4 * (retval - 1 ) ) ) <= INT_MAX) ”
.

Definition odd_count_safety_wit_25_split_goal_2 := 
forall (rows: (@list (@list Z))) (tpl: Z) (numbuf: Z) (lst: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (lst_size: Z) (i: Z) (payload: (@list Z)) (j_v: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (ch_v: Z) (sum_v: Z) (n_v: Z) (cur_v: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (retval = (Zlength ((decimal_digits_113 (sum_v)))))) (PreH2 : (0 <= ((string_length (payload)) + 1 ))) (PreH3 : (j_v >= n_v)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (payload = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH7 : (n_v = (Zlength (payload)))) (PreH8 : (0 <= j_v)) (PreH9 : (j_v <= n_v)) (PreH10 : (sum_v = (odd_digit_count_prefix_113 (payload) (j_v)))) (PreH11 : (valid_string payload )) (PreH12 : ((string_length (payload)) < INT_MAX)) (PreH13 : (0 <= i)) (PreH14 : (i < lst_size)) (PreH15 : (odd_count_state_113 rows i output_rows )) (PreH16 : (problem_113_pre_z rows )) (PreH17 : (rows_well_formed_113 rows lst_size )) (PreH18 : ((Zlength (output_rows)) = i)) (PreH19 : ((Zlength (output_ptrs)) = i)) ,
  (CharArray.full numbuf retval (decimal_digits_113 (sum_v)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full cur_v ((string_length (payload)) + 1 ) (c_string (payload)) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "sum" ) )) # Int  |-> sum_v)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> retval)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (CharPtrArray2.missing_i lst lst_size i cur_v rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((INT_MIN) <= (56 + (4 * (retval - 1 ) ) )) ”
.

Definition odd_count_safety_wit_26 := 
(
forall (rows: (@list (@list Z))) (tpl: Z) (numbuf: Z) (lst: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (lst_size: Z) (i: Z) (payload: (@list Z)) (j_v: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (ch_v: Z) (sum_v: Z) (n_v: Z) (cur_v: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (retval = (Zlength ((decimal_digits_113 (sum_v)))))) (PreH2 : (0 <= ((string_length (payload)) + 1 ))) (PreH3 : (j_v >= n_v)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (payload = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH7 : (n_v = (Zlength (payload)))) (PreH8 : (0 <= j_v)) (PreH9 : (j_v <= n_v)) (PreH10 : (sum_v = (odd_digit_count_prefix_113 (payload) (j_v)))) (PreH11 : (valid_string payload )) (PreH12 : ((string_length (payload)) < INT_MAX)) (PreH13 : (0 <= i)) (PreH14 : (i < lst_size)) (PreH15 : (odd_count_state_113 rows i output_rows )) (PreH16 : (problem_113_pre_z rows )) (PreH17 : (rows_well_formed_113 rows lst_size )) (PreH18 : ((Zlength (output_rows)) = i)) (PreH19 : ((Zlength (output_ptrs)) = i)) ,
  (CharArray.full numbuf retval (decimal_digits_113 (sum_v)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full cur_v ((string_length (payload)) + 1 ) (c_string (payload)) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "sum" ) )) # Int  |-> sum_v)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> retval)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (CharPtrArray2.missing_i lst lst_size i cur_v rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((4 * (retval - 1 ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (4 * (retval - 1 ) )) ”
) \/
(
forall (rows: (@list (@list Z))) (tpl: Z) (numbuf: Z) (lst: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (lst_size: Z) (i: Z) (payload: (@list Z)) (j_v: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (ch_v: Z) (sum_v: Z) (n_v: Z) (cur_v: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (retval = (Zlength ((decimal_digits_113 (sum_v)))))) (PreH2 : (0 <= ((string_length (payload)) + 1 ))) (PreH3 : (j_v >= n_v)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (payload = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH7 : (n_v = (Zlength (payload)))) (PreH8 : (0 <= j_v)) (PreH9 : (j_v <= n_v)) (PreH10 : (sum_v = (odd_digit_count_prefix_113 (payload) (j_v)))) (PreH11 : (valid_string payload )) (PreH12 : ((string_length (payload)) < INT_MAX)) (PreH13 : (0 <= i)) (PreH14 : (i < lst_size)) (PreH15 : (odd_count_state_113 rows i output_rows )) (PreH16 : (problem_113_pre_z rows )) (PreH17 : (rows_well_formed_113 rows lst_size )) (PreH18 : ((Zlength (output_rows)) = i)) (PreH19 : ((Zlength (output_ptrs)) = i)) ,
  (CharArray.full numbuf retval (decimal_digits_113 (sum_v)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full cur_v ((string_length (payload)) + 1 ) (c_string (payload)) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "sum" ) )) # Int  |-> sum_v)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> retval)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (CharPtrArray2.missing_i lst lst_size i cur_v rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((4 * (retval - 1 ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (4 * (retval - 1 ) )) ”
).

Definition odd_count_safety_wit_26_split_goal_1 := 
forall (rows: (@list (@list Z))) (tpl: Z) (numbuf: Z) (lst: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (lst_size: Z) (i: Z) (payload: (@list Z)) (j_v: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (ch_v: Z) (sum_v: Z) (n_v: Z) (cur_v: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (retval = (Zlength ((decimal_digits_113 (sum_v)))))) (PreH2 : (0 <= ((string_length (payload)) + 1 ))) (PreH3 : (j_v >= n_v)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (payload = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH7 : (n_v = (Zlength (payload)))) (PreH8 : (0 <= j_v)) (PreH9 : (j_v <= n_v)) (PreH10 : (sum_v = (odd_digit_count_prefix_113 (payload) (j_v)))) (PreH11 : (valid_string payload )) (PreH12 : ((string_length (payload)) < INT_MAX)) (PreH13 : (0 <= i)) (PreH14 : (i < lst_size)) (PreH15 : (odd_count_state_113 rows i output_rows )) (PreH16 : (problem_113_pre_z rows )) (PreH17 : (rows_well_formed_113 rows lst_size )) (PreH18 : ((Zlength (output_rows)) = i)) (PreH19 : ((Zlength (output_ptrs)) = i)) ,
  (CharArray.full numbuf retval (decimal_digits_113 (sum_v)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full cur_v ((string_length (payload)) + 1 ) (c_string (payload)) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "sum" ) )) # Int  |-> sum_v)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> retval)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (CharPtrArray2.missing_i lst lst_size i cur_v rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((4 * (retval - 1 ) ) <= INT_MAX) ”
.

Definition odd_count_safety_wit_26_split_goal_2 := 
forall (rows: (@list (@list Z))) (tpl: Z) (numbuf: Z) (lst: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (lst_size: Z) (i: Z) (payload: (@list Z)) (j_v: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (ch_v: Z) (sum_v: Z) (n_v: Z) (cur_v: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (retval = (Zlength ((decimal_digits_113 (sum_v)))))) (PreH2 : (0 <= ((string_length (payload)) + 1 ))) (PreH3 : (j_v >= n_v)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (payload = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH7 : (n_v = (Zlength (payload)))) (PreH8 : (0 <= j_v)) (PreH9 : (j_v <= n_v)) (PreH10 : (sum_v = (odd_digit_count_prefix_113 (payload) (j_v)))) (PreH11 : (valid_string payload )) (PreH12 : ((string_length (payload)) < INT_MAX)) (PreH13 : (0 <= i)) (PreH14 : (i < lst_size)) (PreH15 : (odd_count_state_113 rows i output_rows )) (PreH16 : (problem_113_pre_z rows )) (PreH17 : (rows_well_formed_113 rows lst_size )) (PreH18 : ((Zlength (output_rows)) = i)) (PreH19 : ((Zlength (output_ptrs)) = i)) ,
  (CharArray.full numbuf retval (decimal_digits_113 (sum_v)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full cur_v ((string_length (payload)) + 1 ) (c_string (payload)) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "sum" ) )) # Int  |-> sum_v)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> retval)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (CharPtrArray2.missing_i lst lst_size i cur_v rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((INT_MIN) <= (4 * (retval - 1 ) )) ”
.

Definition odd_count_safety_wit_27 := 
(
forall (rows: (@list (@list Z))) (tpl: Z) (numbuf: Z) (lst: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (lst_size: Z) (i: Z) (payload: (@list Z)) (j_v: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (ch_v: Z) (sum_v: Z) (n_v: Z) (cur_v: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (retval = (Zlength ((decimal_digits_113 (sum_v)))))) (PreH2 : (0 <= ((string_length (payload)) + 1 ))) (PreH3 : (j_v >= n_v)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (payload = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH7 : (n_v = (Zlength (payload)))) (PreH8 : (0 <= j_v)) (PreH9 : (j_v <= n_v)) (PreH10 : (sum_v = (odd_digit_count_prefix_113 (payload) (j_v)))) (PreH11 : (valid_string payload )) (PreH12 : ((string_length (payload)) < INT_MAX)) (PreH13 : (0 <= i)) (PreH14 : (i < lst_size)) (PreH15 : (odd_count_state_113 rows i output_rows )) (PreH16 : (problem_113_pre_z rows )) (PreH17 : (rows_well_formed_113 rows lst_size )) (PreH18 : ((Zlength (output_rows)) = i)) (PreH19 : ((Zlength (output_ptrs)) = i)) ,
  (CharArray.full numbuf retval (decimal_digits_113 (sum_v)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full cur_v ((string_length (payload)) + 1 ) (c_string (payload)) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "sum" ) )) # Int  |-> sum_v)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> retval)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (CharPtrArray2.missing_i lst lst_size i cur_v rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((retval - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (retval - 1 )) ”
) \/
(
forall (rows: (@list (@list Z))) (tpl: Z) (numbuf: Z) (lst: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (lst_size: Z) (i: Z) (payload: (@list Z)) (j_v: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (ch_v: Z) (sum_v: Z) (n_v: Z) (cur_v: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (retval = (Zlength ((decimal_digits_113 (sum_v)))))) (PreH2 : (0 <= ((string_length (payload)) + 1 ))) (PreH3 : (j_v >= n_v)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (payload = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH7 : (n_v = (Zlength (payload)))) (PreH8 : (0 <= j_v)) (PreH9 : (j_v <= n_v)) (PreH10 : (sum_v = (odd_digit_count_prefix_113 (payload) (j_v)))) (PreH11 : (valid_string payload )) (PreH12 : ((string_length (payload)) < INT_MAX)) (PreH13 : (0 <= i)) (PreH14 : (i < lst_size)) (PreH15 : (odd_count_state_113 rows i output_rows )) (PreH16 : (problem_113_pre_z rows )) (PreH17 : (rows_well_formed_113 rows lst_size )) (PreH18 : ((Zlength (output_rows)) = i)) (PreH19 : ((Zlength (output_ptrs)) = i)) ,
  (CharArray.full numbuf retval (decimal_digits_113 (sum_v)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full cur_v ((string_length (payload)) + 1 ) (c_string (payload)) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "sum" ) )) # Int  |-> sum_v)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> retval)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (CharPtrArray2.missing_i lst lst_size i cur_v rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((retval - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (retval - 1 )) ”
).

Definition odd_count_safety_wit_27_split_goal_1 := 
forall (rows: (@list (@list Z))) (tpl: Z) (numbuf: Z) (lst: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (lst_size: Z) (i: Z) (payload: (@list Z)) (j_v: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (ch_v: Z) (sum_v: Z) (n_v: Z) (cur_v: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (retval = (Zlength ((decimal_digits_113 (sum_v)))))) (PreH2 : (0 <= ((string_length (payload)) + 1 ))) (PreH3 : (j_v >= n_v)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (payload = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH7 : (n_v = (Zlength (payload)))) (PreH8 : (0 <= j_v)) (PreH9 : (j_v <= n_v)) (PreH10 : (sum_v = (odd_digit_count_prefix_113 (payload) (j_v)))) (PreH11 : (valid_string payload )) (PreH12 : ((string_length (payload)) < INT_MAX)) (PreH13 : (0 <= i)) (PreH14 : (i < lst_size)) (PreH15 : (odd_count_state_113 rows i output_rows )) (PreH16 : (problem_113_pre_z rows )) (PreH17 : (rows_well_formed_113 rows lst_size )) (PreH18 : ((Zlength (output_rows)) = i)) (PreH19 : ((Zlength (output_ptrs)) = i)) ,
  (CharArray.full numbuf retval (decimal_digits_113 (sum_v)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full cur_v ((string_length (payload)) + 1 ) (c_string (payload)) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "sum" ) )) # Int  |-> sum_v)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> retval)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (CharPtrArray2.missing_i lst lst_size i cur_v rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((retval - 1 ) <= INT_MAX) ”
.

Definition odd_count_safety_wit_27_split_goal_2 := 
forall (rows: (@list (@list Z))) (tpl: Z) (numbuf: Z) (lst: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (lst_size: Z) (i: Z) (payload: (@list Z)) (j_v: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (ch_v: Z) (sum_v: Z) (n_v: Z) (cur_v: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (retval = (Zlength ((decimal_digits_113 (sum_v)))))) (PreH2 : (0 <= ((string_length (payload)) + 1 ))) (PreH3 : (j_v >= n_v)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (payload = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH7 : (n_v = (Zlength (payload)))) (PreH8 : (0 <= j_v)) (PreH9 : (j_v <= n_v)) (PreH10 : (sum_v = (odd_digit_count_prefix_113 (payload) (j_v)))) (PreH11 : (valid_string payload )) (PreH12 : ((string_length (payload)) < INT_MAX)) (PreH13 : (0 <= i)) (PreH14 : (i < lst_size)) (PreH15 : (odd_count_state_113 rows i output_rows )) (PreH16 : (problem_113_pre_z rows )) (PreH17 : (rows_well_formed_113 rows lst_size )) (PreH18 : ((Zlength (output_rows)) = i)) (PreH19 : ((Zlength (output_ptrs)) = i)) ,
  (CharArray.full numbuf retval (decimal_digits_113 (sum_v)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full cur_v ((string_length (payload)) + 1 ) (c_string (payload)) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "sum" ) )) # Int  |-> sum_v)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> retval)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (CharPtrArray2.missing_i lst lst_size i cur_v rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((INT_MIN) <= (retval - 1 )) ”
.

Definition odd_count_safety_wit_28 := 
forall (rows: (@list (@list Z))) (tpl: Z) (numbuf: Z) (lst: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (lst_size: Z) (i: Z) (payload: (@list Z)) (j_v: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (ch_v: Z) (sum_v: Z) (n_v: Z) (cur_v: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (retval = (Zlength ((decimal_digits_113 (sum_v)))))) (PreH2 : (0 <= ((string_length (payload)) + 1 ))) (PreH3 : (j_v >= n_v)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (payload = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH7 : (n_v = (Zlength (payload)))) (PreH8 : (0 <= j_v)) (PreH9 : (j_v <= n_v)) (PreH10 : (sum_v = (odd_digit_count_prefix_113 (payload) (j_v)))) (PreH11 : (valid_string payload )) (PreH12 : ((string_length (payload)) < INT_MAX)) (PreH13 : (0 <= i)) (PreH14 : (i < lst_size)) (PreH15 : (odd_count_state_113 rows i output_rows )) (PreH16 : (problem_113_pre_z rows )) (PreH17 : (rows_well_formed_113 rows lst_size )) (PreH18 : ((Zlength (output_rows)) = i)) (PreH19 : ((Zlength (output_ptrs)) = i)) ,
  (CharArray.full numbuf retval (decimal_digits_113 (sum_v)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full cur_v ((string_length (payload)) + 1 ) (c_string (payload)) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "sum" ) )) # Int  |-> sum_v)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> retval)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (CharPtrArray2.missing_i lst lst_size i cur_v rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (56 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 56) ”
.

Definition odd_count_safety_wit_29 := 
forall (rows: (@list (@list Z))) (tpl: Z) (numbuf: Z) (lst: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (lst_size: Z) (i: Z) (payload: (@list Z)) (j_v: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (ch_v: Z) (sum_v: Z) (n_v: Z) (cur_v: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (retval = (Zlength ((decimal_digits_113 (sum_v)))))) (PreH2 : (0 <= ((string_length (payload)) + 1 ))) (PreH3 : (j_v >= n_v)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (payload = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH7 : (n_v = (Zlength (payload)))) (PreH8 : (0 <= j_v)) (PreH9 : (j_v <= n_v)) (PreH10 : (sum_v = (odd_digit_count_prefix_113 (payload) (j_v)))) (PreH11 : (valid_string payload )) (PreH12 : ((string_length (payload)) < INT_MAX)) (PreH13 : (0 <= i)) (PreH14 : (i < lst_size)) (PreH15 : (odd_count_state_113 rows i output_rows )) (PreH16 : (problem_113_pre_z rows )) (PreH17 : (rows_well_formed_113 rows lst_size )) (PreH18 : ((Zlength (output_rows)) = i)) (PreH19 : ((Zlength (output_ptrs)) = i)) ,
  (CharArray.full numbuf retval (decimal_digits_113 (sum_v)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full cur_v ((string_length (payload)) + 1 ) (c_string (payload)) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "sum" ) )) # Int  |-> sum_v)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> retval)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (CharPtrArray2.missing_i lst lst_size i cur_v rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (4 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 4) ”
.

Definition odd_count_safety_wit_30 := 
forall (rows: (@list (@list Z))) (tpl: Z) (numbuf: Z) (lst: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (lst_size: Z) (i: Z) (payload: (@list Z)) (j_v: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (ch_v: Z) (sum_v: Z) (n_v: Z) (cur_v: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (retval = (Zlength ((decimal_digits_113 (sum_v)))))) (PreH2 : (0 <= ((string_length (payload)) + 1 ))) (PreH3 : (j_v >= n_v)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (payload = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH7 : (n_v = (Zlength (payload)))) (PreH8 : (0 <= j_v)) (PreH9 : (j_v <= n_v)) (PreH10 : (sum_v = (odd_digit_count_prefix_113 (payload) (j_v)))) (PreH11 : (valid_string payload )) (PreH12 : ((string_length (payload)) < INT_MAX)) (PreH13 : (0 <= i)) (PreH14 : (i < lst_size)) (PreH15 : (odd_count_state_113 rows i output_rows )) (PreH16 : (problem_113_pre_z rows )) (PreH17 : (rows_well_formed_113 rows lst_size )) (PreH18 : ((Zlength (output_rows)) = i)) (PreH19 : ((Zlength (output_ptrs)) = i)) ,
  (CharArray.full numbuf retval (decimal_digits_113 (sum_v)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full cur_v ((string_length (payload)) + 1 ) (c_string (payload)) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "sum" ) )) # Int  |-> sum_v)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> retval)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (CharPtrArray2.missing_i lst lst_size i cur_v rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition odd_count_safety_wit_31 := 
(
forall (rows: (@list (@list Z))) (tpl: Z) (numbuf: Z) (lst: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (lst_size: Z) (i: Z) (payload: (@list Z)) (j_v: Z) (t_v: Z) (k_v: Z) (ch_v: Z) (sum_v: Z) (n_v: Z) (cur_v: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (retval = (Zlength ((decimal_digits_113 (sum_v)))))) (PreH2 : (0 <= ((string_length (payload)) + 1 ))) (PreH3 : (j_v >= n_v)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (payload = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH7 : (n_v = (Zlength (payload)))) (PreH8 : (0 <= j_v)) (PreH9 : (j_v <= n_v)) (PreH10 : (sum_v = (odd_digit_count_prefix_113 (payload) (j_v)))) (PreH11 : (valid_string payload )) (PreH12 : ((string_length (payload)) < INT_MAX)) (PreH13 : (0 <= i)) (PreH14 : (i < lst_size)) (PreH15 : (odd_count_state_113 rows i output_rows )) (PreH16 : (problem_113_pre_z rows )) (PreH17 : (rows_well_formed_113 rows lst_size )) (PreH18 : ((Zlength (output_rows)) = i)) (PreH19 : ((Zlength (output_ptrs)) = i)) ,
  ((( &( "row_out" ) )) # Ptr  |->_)
  **  (CharArray.full numbuf retval (decimal_digits_113 (sum_v)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full cur_v ((string_length (payload)) + 1 ) (c_string (payload)) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "sum" ) )) # Int  |-> sum_v)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> retval)
  **  ((( &( "outlen" ) )) # Int  |-> (56 + (4 * (retval - 1 ) ) ))
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (CharPtrArray2.missing_i lst lst_size i cur_v rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (((56 + (4 * (retval - 1 ) ) ) + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((56 + (4 * (retval - 1 ) ) ) + 1 )) ”
) \/
(
forall (rows: (@list (@list Z))) (tpl: Z) (numbuf: Z) (lst: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (lst_size: Z) (i: Z) (payload: (@list Z)) (j_v: Z) (t_v: Z) (k_v: Z) (ch_v: Z) (sum_v: Z) (n_v: Z) (cur_v: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (retval = (Zlength ((decimal_digits_113 (sum_v)))))) (PreH2 : (0 <= ((string_length (payload)) + 1 ))) (PreH3 : (j_v >= n_v)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (payload = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH7 : (n_v = (Zlength (payload)))) (PreH8 : (0 <= j_v)) (PreH9 : (j_v <= n_v)) (PreH10 : (sum_v = (odd_digit_count_prefix_113 (payload) (j_v)))) (PreH11 : (valid_string payload )) (PreH12 : ((string_length (payload)) < INT_MAX)) (PreH13 : (0 <= i)) (PreH14 : (i < lst_size)) (PreH15 : (odd_count_state_113 rows i output_rows )) (PreH16 : (problem_113_pre_z rows )) (PreH17 : (rows_well_formed_113 rows lst_size )) (PreH18 : ((Zlength (output_rows)) = i)) (PreH19 : ((Zlength (output_ptrs)) = i)) ,
  ((( &( "row_out" ) )) # Ptr  |->_)
  **  (CharArray.full numbuf retval (decimal_digits_113 (sum_v)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full cur_v ((string_length (payload)) + 1 ) (c_string (payload)) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "sum" ) )) # Int  |-> sum_v)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> retval)
  **  ((( &( "outlen" ) )) # Int  |-> (56 + (4 * (retval - 1 ) ) ))
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (CharPtrArray2.missing_i lst lst_size i cur_v rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (((56 + (4 * (retval - 1 ) ) ) + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((56 + (4 * (retval - 1 ) ) ) + 1 )) ”
).

Definition odd_count_safety_wit_31_split_goal_1 := 
forall (rows: (@list (@list Z))) (tpl: Z) (numbuf: Z) (lst: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (lst_size: Z) (i: Z) (payload: (@list Z)) (j_v: Z) (t_v: Z) (k_v: Z) (ch_v: Z) (sum_v: Z) (n_v: Z) (cur_v: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (retval = (Zlength ((decimal_digits_113 (sum_v)))))) (PreH2 : (0 <= ((string_length (payload)) + 1 ))) (PreH3 : (j_v >= n_v)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (payload = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH7 : (n_v = (Zlength (payload)))) (PreH8 : (0 <= j_v)) (PreH9 : (j_v <= n_v)) (PreH10 : (sum_v = (odd_digit_count_prefix_113 (payload) (j_v)))) (PreH11 : (valid_string payload )) (PreH12 : ((string_length (payload)) < INT_MAX)) (PreH13 : (0 <= i)) (PreH14 : (i < lst_size)) (PreH15 : (odd_count_state_113 rows i output_rows )) (PreH16 : (problem_113_pre_z rows )) (PreH17 : (rows_well_formed_113 rows lst_size )) (PreH18 : ((Zlength (output_rows)) = i)) (PreH19 : ((Zlength (output_ptrs)) = i)) ,
  ((( &( "row_out" ) )) # Ptr  |->_)
  **  (CharArray.full numbuf retval (decimal_digits_113 (sum_v)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full cur_v ((string_length (payload)) + 1 ) (c_string (payload)) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "sum" ) )) # Int  |-> sum_v)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> retval)
  **  ((( &( "outlen" ) )) # Int  |-> (56 + (4 * (retval - 1 ) ) ))
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (CharPtrArray2.missing_i lst lst_size i cur_v rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (((56 + (4 * (retval - 1 ) ) ) + 1 ) <= INT_MAX) ”
.

Definition odd_count_safety_wit_31_split_goal_2 := 
forall (rows: (@list (@list Z))) (tpl: Z) (numbuf: Z) (lst: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (lst_size: Z) (i: Z) (payload: (@list Z)) (j_v: Z) (t_v: Z) (k_v: Z) (ch_v: Z) (sum_v: Z) (n_v: Z) (cur_v: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (retval = (Zlength ((decimal_digits_113 (sum_v)))))) (PreH2 : (0 <= ((string_length (payload)) + 1 ))) (PreH3 : (j_v >= n_v)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (payload = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH7 : (n_v = (Zlength (payload)))) (PreH8 : (0 <= j_v)) (PreH9 : (j_v <= n_v)) (PreH10 : (sum_v = (odd_digit_count_prefix_113 (payload) (j_v)))) (PreH11 : (valid_string payload )) (PreH12 : ((string_length (payload)) < INT_MAX)) (PreH13 : (0 <= i)) (PreH14 : (i < lst_size)) (PreH15 : (odd_count_state_113 rows i output_rows )) (PreH16 : (problem_113_pre_z rows )) (PreH17 : (rows_well_formed_113 rows lst_size )) (PreH18 : ((Zlength (output_rows)) = i)) (PreH19 : ((Zlength (output_ptrs)) = i)) ,
  ((( &( "row_out" ) )) # Ptr  |->_)
  **  (CharArray.full numbuf retval (decimal_digits_113 (sum_v)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full cur_v ((string_length (payload)) + 1 ) (c_string (payload)) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "sum" ) )) # Int  |-> sum_v)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> retval)
  **  ((( &( "outlen" ) )) # Int  |-> (56 + (4 * (retval - 1 ) ) ))
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (CharPtrArray2.missing_i lst lst_size i cur_v rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((INT_MIN) <= ((56 + (4 * (retval - 1 ) ) ) + 1 )) ”
.

Definition odd_count_safety_wit_32 := 
forall (rows: (@list (@list Z))) (tpl: Z) (numbuf: Z) (lst: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (lst_size: Z) (i: Z) (payload: (@list Z)) (j_v: Z) (t_v: Z) (k_v: Z) (ch_v: Z) (sum_v: Z) (n_v: Z) (cur_v: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (retval = (Zlength ((decimal_digits_113 (sum_v)))))) (PreH2 : (0 <= ((string_length (payload)) + 1 ))) (PreH3 : (j_v >= n_v)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (payload = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH7 : (n_v = (Zlength (payload)))) (PreH8 : (0 <= j_v)) (PreH9 : (j_v <= n_v)) (PreH10 : (sum_v = (odd_digit_count_prefix_113 (payload) (j_v)))) (PreH11 : (valid_string payload )) (PreH12 : ((string_length (payload)) < INT_MAX)) (PreH13 : (0 <= i)) (PreH14 : (i < lst_size)) (PreH15 : (odd_count_state_113 rows i output_rows )) (PreH16 : (problem_113_pre_z rows )) (PreH17 : (rows_well_formed_113 rows lst_size )) (PreH18 : ((Zlength (output_rows)) = i)) (PreH19 : ((Zlength (output_ptrs)) = i)) ,
  ((( &( "row_out" ) )) # Ptr  |->_)
  **  (CharArray.full numbuf retval (decimal_digits_113 (sum_v)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full cur_v ((string_length (payload)) + 1 ) (c_string (payload)) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "sum" ) )) # Int  |-> sum_v)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> retval)
  **  ((( &( "outlen" ) )) # Int  |-> (56 + (4 * (retval - 1 ) ) ))
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (CharPtrArray2.missing_i lst lst_size i cur_v rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition odd_count_safety_wit_33 := 
forall (rows: (@list (@list Z))) (tpl: Z) (numbuf: Z) (lst: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (lst_size: Z) (i: Z) (payload: (@list Z)) (j_v: Z) (t_v: Z) (k_v: Z) (ch_v: Z) (sum_v: Z) (n_v: Z) (cur_v: Z) (data: Z) (out: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (0 <= 1)) (PreH3 : (0 <= retval)) (PreH4 : (retval = (Zlength ((decimal_digits_113 (sum_v)))))) (PreH5 : (0 <= ((string_length (payload)) + 1 ))) (PreH6 : (j_v >= n_v)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (payload = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH10 : (n_v = (Zlength (payload)))) (PreH11 : (0 <= j_v)) (PreH12 : (j_v <= n_v)) (PreH13 : (sum_v = (odd_digit_count_prefix_113 (payload) (j_v)))) (PreH14 : (valid_string payload )) (PreH15 : ((string_length (payload)) < INT_MAX)) (PreH16 : (0 <= i)) (PreH17 : (i < lst_size)) (PreH18 : (odd_count_state_113 rows i output_rows )) (PreH19 : (problem_113_pre_z rows )) (PreH20 : (rows_well_formed_113 rows lst_size )) (PreH21 : ((Zlength (output_rows)) = i)) (PreH22 : ((Zlength (output_ptrs)) = i)) ,
  (CharArray.undef_full retval_2 ((56 + (4 * (retval - 1 ) ) ) + 1 ) )
  **  ((( &( "row_out" ) )) # Ptr  |-> retval_2)
  **  (CharArray.full numbuf retval (decimal_digits_113 (sum_v)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full cur_v ((string_length (payload)) + 1 ) (c_string (payload)) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "sum" ) )) # Int  |-> sum_v)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> retval)
  **  ((( &( "outlen" ) )) # Int  |-> (56 + (4 * (retval - 1 ) ) ))
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (CharPtrArray2.missing_i lst lst_size i cur_v rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition odd_count_safety_wit_34 := 
forall (rows: (@list (@list Z))) (tpl: Z) (numbuf: Z) (lst: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (lst_size: Z) (i: Z) (payload: (@list Z)) (j_v: Z) (t_v: Z) (ch_v: Z) (sum_v: Z) (n_v: Z) (cur_v: Z) (data: Z) (out: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (0 <= 1)) (PreH3 : (0 <= retval)) (PreH4 : (retval = (Zlength ((decimal_digits_113 (sum_v)))))) (PreH5 : (0 <= ((string_length (payload)) + 1 ))) (PreH6 : (j_v >= n_v)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (payload = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH10 : (n_v = (Zlength (payload)))) (PreH11 : (0 <= j_v)) (PreH12 : (j_v <= n_v)) (PreH13 : (sum_v = (odd_digit_count_prefix_113 (payload) (j_v)))) (PreH14 : (valid_string payload )) (PreH15 : ((string_length (payload)) < INT_MAX)) (PreH16 : (0 <= i)) (PreH17 : (i < lst_size)) (PreH18 : (odd_count_state_113 rows i output_rows )) (PreH19 : (problem_113_pre_z rows )) (PreH20 : (rows_well_formed_113 rows lst_size )) (PreH21 : ((Zlength (output_rows)) = i)) (PreH22 : ((Zlength (output_ptrs)) = i)) ,
  (CharArray.undef_full retval_2 ((56 + (4 * (retval - 1 ) ) ) + 1 ) )
  **  ((( &( "row_out" ) )) # Ptr  |-> retval_2)
  **  (CharArray.full numbuf retval (decimal_digits_113 (sum_v)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full cur_v ((string_length (payload)) + 1 ) (c_string (payload)) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "sum" ) )) # Int  |-> sum_v)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> retval)
  **  ((( &( "outlen" ) )) # Int  |-> (56 + (4 * (retval - 1 ) ) ))
  **  ((( &( "k" ) )) # Int  |-> 0)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (CharPtrArray2.missing_i lst lst_size i cur_v rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition odd_count_safety_wit_35 := 
forall (rows: (@list (@list Z))) (numbuf: Z) (lst: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (lst_size: Z) (ch_v: Z) (t_v: Z) (k_v: Z) (prefix: (@list Z)) (outlen: Z) (numlen: Z) (sum: Z) (digits: (@list Z)) (i: Z) (payload: (@list Z)) (row_out_v: Z) (cur: Z) (tpl: Z) (data: Z) (out: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (tpl = (LitMap (template_literal_113)))) (PreH4 : (cur <> 0)) (PreH5 : (row_out_v <> 0)) (PreH6 : (payload = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH7 : (digits = (decimal_digits_113 (sum)))) (PreH8 : (numlen = (Zlength (digits)))) (PreH9 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH10 : ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))))) (PreH11 : (template_fill_state_113 t_v digits k_v prefix )) (PreH12 : (0 <= ch_v)) (PreH13 : (ch_v <= 127)) (PreH14 : (0 <= t_v)) (PreH15 : (t_v <= template_len_113)) (PreH16 : (0 <= k_v)) (PreH17 : (k_v <= outlen)) (PreH18 : (0 <= i)) (PreH19 : (i < lst_size)) (PreH20 : (odd_count_state_113 rows i output_rows )) (PreH21 : (problem_113_pre_z rows )) (PreH22 : (rows_well_formed_113 rows lst_size )) (PreH23 : ((Zlength (output_rows)) = i)) (PreH24 : ((Zlength (output_ptrs)) = i)) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (CharPtrArray2.missing_i lst lst_size i cur rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (store_string cur payload )
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full numbuf numlen digits )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full row_out_v k_v prefix )
  **  (CharArray.undef_seg row_out_v k_v (outlen + 1 ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (56 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 56) ”
.

Definition odd_count_safety_wit_36 := 
forall (rows: (@list (@list Z))) (numbuf: Z) (lst: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (lst_size: Z) (ch_v: Z) (t_v: Z) (k_v: Z) (prefix: (@list Z)) (outlen: Z) (numlen: Z) (sum: Z) (digits: (@list Z)) (i: Z) (payload: (@list Z)) (row_out_v: Z) (cur: Z) (tpl: Z) (data: Z) (out: Z) (PreH1 : (t_v < 56)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (tpl = (LitMap (template_literal_113)))) (PreH5 : (cur <> 0)) (PreH6 : (row_out_v <> 0)) (PreH7 : (payload = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH8 : (digits = (decimal_digits_113 (sum)))) (PreH9 : (numlen = (Zlength (digits)))) (PreH10 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH11 : ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))))) (PreH12 : (template_fill_state_113 t_v digits k_v prefix )) (PreH13 : (0 <= ch_v)) (PreH14 : (ch_v <= 127)) (PreH15 : (0 <= t_v)) (PreH16 : (t_v <= template_len_113)) (PreH17 : (0 <= k_v)) (PreH18 : (k_v <= outlen)) (PreH19 : (0 <= i)) (PreH20 : (i < lst_size)) (PreH21 : (odd_count_state_113 rows i output_rows )) (PreH22 : (problem_113_pre_z rows )) (PreH23 : (rows_well_formed_113 rows lst_size )) (PreH24 : ((Zlength (output_rows)) = i)) (PreH25 : ((Zlength (output_ptrs)) = i)) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "ch" ) )) # Int  |-> (Znth t_v (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0))
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (CharPtrArray2.missing_i lst lst_size i cur rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (store_string cur payload )
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full numbuf numlen digits )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full row_out_v k_v prefix )
  **  (CharArray.undef_seg row_out_v k_v (outlen + 1 ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (105 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 105) ”
.

Definition odd_count_safety_wit_37 := 
(
forall (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (payload: (@list Z)) (prefix: (@list Z)) (row_out_v: Z) (out: Z) (data: Z) (tpl: Z) (cur: Z) (ch: Z) (i: Z) (numlen: Z) (sum: Z) (n: Z) (outlen: Z) (k: Z) (t: Z) (lst_size: Z) (lst: Z) (numbuf: Z) (retval: Z) (PreH1 : (retval = (row_out_v + (k * sizeof(CHAR) ) ))) (PreH2 : (0 <= ((string_length (payload)) + 1 ))) (PreH3 : (0 <= k)) (PreH4 : (0 <= 1)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (tpl = (LitMap (template_literal_113)))) (PreH8 : (cur <> 0)) (PreH9 : (row_out_v <> 0)) (PreH10 : (ch = 105)) (PreH11 : (payload = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH12 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH13 : (n = (Zlength (payload)))) (PreH14 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH15 : ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))))) (PreH16 : (template_fill_state_113 t (decimal_digits_113 (sum)) k prefix )) (PreH17 : (0 <= t)) (PreH18 : (t < template_len_113)) (PreH19 : ((k + numlen ) <= (outlen + 1 ))) (PreH20 : (0 <= i)) (PreH21 : (i < lst_size)) (PreH22 : (odd_count_state_113 rows i output_rows )) (PreH23 : (problem_113_pre_z rows )) (PreH24 : (rows_well_formed_113 rows lst_size )) (PreH25 : ((Zlength (output_rows)) = i)) (PreH26 : ((Zlength (output_ptrs)) = i)) ,
  (CharArray.full (row_out_v + (k * sizeof(CHAR) ) ) numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full cur ((string_length (payload)) + 1 ) (c_string (payload)) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out_v)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (CharPtrArray2.missing_i lst lst_size i cur rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full row_out_v k prefix )
  **  (CharArray.undef_seg row_out_v (k + numlen ) (outlen + 1 ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((k + numlen ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + numlen )) ”
) \/
(
forall (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (payload: (@list Z)) (prefix: (@list Z)) (row_out_v: Z) (out: Z) (data: Z) (tpl: Z) (cur: Z) (ch: Z) (i: Z) (numlen: Z) (sum: Z) (n: Z) (outlen: Z) (k: Z) (t: Z) (lst_size: Z) (lst: Z) (numbuf: Z) (retval: Z) (PreH1 : (retval = (row_out_v + (k * sizeof(CHAR) ) ))) (PreH2 : (0 <= ((string_length (payload)) + 1 ))) (PreH3 : (0 <= k)) (PreH4 : (0 <= 1)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (tpl = (LitMap (template_literal_113)))) (PreH8 : (cur <> 0)) (PreH9 : (row_out_v <> 0)) (PreH10 : (ch = 105)) (PreH11 : (payload = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH12 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH13 : (n = (Zlength (payload)))) (PreH14 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH15 : ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))))) (PreH16 : (template_fill_state_113 t (decimal_digits_113 (sum)) k prefix )) (PreH17 : (0 <= t)) (PreH18 : (t < template_len_113)) (PreH19 : ((k + numlen ) <= (outlen + 1 ))) (PreH20 : (0 <= i)) (PreH21 : (i < lst_size)) (PreH22 : (odd_count_state_113 rows i output_rows )) (PreH23 : (problem_113_pre_z rows )) (PreH24 : (rows_well_formed_113 rows lst_size )) (PreH25 : ((Zlength (output_rows)) = i)) (PreH26 : ((Zlength (output_ptrs)) = i)) ,
  (CharArray.full (row_out_v + (k * sizeof(CHAR) ) ) numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full cur ((string_length (payload)) + 1 ) (c_string (payload)) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out_v)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (CharPtrArray2.missing_i lst lst_size i cur rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full row_out_v k prefix )
  **  (CharArray.undef_seg row_out_v (k + numlen ) (outlen + 1 ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((k + numlen ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + numlen )) ”
).

Definition odd_count_safety_wit_37_split_goal_1 := 
forall (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (payload: (@list Z)) (prefix: (@list Z)) (row_out_v: Z) (out: Z) (data: Z) (tpl: Z) (cur: Z) (ch: Z) (i: Z) (numlen: Z) (sum: Z) (n: Z) (outlen: Z) (k: Z) (t: Z) (lst_size: Z) (lst: Z) (numbuf: Z) (retval: Z) (PreH1 : (retval = (row_out_v + (k * sizeof(CHAR) ) ))) (PreH2 : (0 <= ((string_length (payload)) + 1 ))) (PreH3 : (0 <= k)) (PreH4 : (0 <= 1)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (tpl = (LitMap (template_literal_113)))) (PreH8 : (cur <> 0)) (PreH9 : (row_out_v <> 0)) (PreH10 : (ch = 105)) (PreH11 : (payload = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH12 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH13 : (n = (Zlength (payload)))) (PreH14 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH15 : ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))))) (PreH16 : (template_fill_state_113 t (decimal_digits_113 (sum)) k prefix )) (PreH17 : (0 <= t)) (PreH18 : (t < template_len_113)) (PreH19 : ((k + numlen ) <= (outlen + 1 ))) (PreH20 : (0 <= i)) (PreH21 : (i < lst_size)) (PreH22 : (odd_count_state_113 rows i output_rows )) (PreH23 : (problem_113_pre_z rows )) (PreH24 : (rows_well_formed_113 rows lst_size )) (PreH25 : ((Zlength (output_rows)) = i)) (PreH26 : ((Zlength (output_ptrs)) = i)) ,
  (CharArray.full (row_out_v + (k * sizeof(CHAR) ) ) numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full cur ((string_length (payload)) + 1 ) (c_string (payload)) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out_v)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (CharPtrArray2.missing_i lst lst_size i cur rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full row_out_v k prefix )
  **  (CharArray.undef_seg row_out_v (k + numlen ) (outlen + 1 ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((k + numlen ) <= INT_MAX) ”
.

Definition odd_count_safety_wit_37_split_goal_2 := 
forall (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (payload: (@list Z)) (prefix: (@list Z)) (row_out_v: Z) (out: Z) (data: Z) (tpl: Z) (cur: Z) (ch: Z) (i: Z) (numlen: Z) (sum: Z) (n: Z) (outlen: Z) (k: Z) (t: Z) (lst_size: Z) (lst: Z) (numbuf: Z) (retval: Z) (PreH1 : (retval = (row_out_v + (k * sizeof(CHAR) ) ))) (PreH2 : (0 <= ((string_length (payload)) + 1 ))) (PreH3 : (0 <= k)) (PreH4 : (0 <= 1)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (tpl = (LitMap (template_literal_113)))) (PreH8 : (cur <> 0)) (PreH9 : (row_out_v <> 0)) (PreH10 : (ch = 105)) (PreH11 : (payload = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH12 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH13 : (n = (Zlength (payload)))) (PreH14 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH15 : ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))))) (PreH16 : (template_fill_state_113 t (decimal_digits_113 (sum)) k prefix )) (PreH17 : (0 <= t)) (PreH18 : (t < template_len_113)) (PreH19 : ((k + numlen ) <= (outlen + 1 ))) (PreH20 : (0 <= i)) (PreH21 : (i < lst_size)) (PreH22 : (odd_count_state_113 rows i output_rows )) (PreH23 : (problem_113_pre_z rows )) (PreH24 : (rows_well_formed_113 rows lst_size )) (PreH25 : ((Zlength (output_rows)) = i)) (PreH26 : ((Zlength (output_ptrs)) = i)) ,
  (CharArray.full (row_out_v + (k * sizeof(CHAR) ) ) numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full cur ((string_length (payload)) + 1 ) (c_string (payload)) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out_v)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (CharPtrArray2.missing_i lst lst_size i cur rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full row_out_v k prefix )
  **  (CharArray.undef_seg row_out_v (k + numlen ) (outlen + 1 ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((INT_MIN) <= (k + numlen )) ”
.

Definition odd_count_safety_wit_38 := 
(
forall (rows: (@list (@list Z))) (numbuf: Z) (lst: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (lst_size: Z) (ch_v: Z) (t_v: Z) (k_v: Z) (prefix: (@list Z)) (outlen: Z) (numlen: Z) (sum: Z) (digits: (@list Z)) (i: Z) (payload: (@list Z)) (row_out_v: Z) (cur: Z) (tpl: Z) (data: Z) (out: Z) (PreH1 : (0 <= ((string_length (payload)) + 1 ))) (PreH2 : (0 <= 1)) (PreH3 : (0 <= numlen)) (PreH4 : ((Znth t_v (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0) <> 105)) (PreH5 : (t_v < 56)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (tpl = (LitMap (template_literal_113)))) (PreH9 : (cur <> 0)) (PreH10 : (row_out_v <> 0)) (PreH11 : (payload = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH12 : (digits = (decimal_digits_113 (sum)))) (PreH13 : (numlen = (Zlength (digits)))) (PreH14 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH15 : ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))))) (PreH16 : (template_fill_state_113 t_v digits k_v prefix )) (PreH17 : (0 <= ch_v)) (PreH18 : (ch_v <= 127)) (PreH19 : (0 <= t_v)) (PreH20 : (t_v <= template_len_113)) (PreH21 : (0 <= k_v)) (PreH22 : (k_v <= outlen)) (PreH23 : (0 <= i)) (PreH24 : (i < lst_size)) (PreH25 : (odd_count_state_113 rows i output_rows )) (PreH26 : (problem_113_pre_z rows )) (PreH27 : (rows_well_formed_113 rows lst_size )) (PreH28 : ((Zlength (output_rows)) = i)) (PreH29 : ((Zlength (output_ptrs)) = i)) ,
  (CharArray.full row_out_v (k_v + 1 ) (app (prefix) ((cons ((signed_last_nbits ((Znth t_v (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0)) (8))) ((@nil Z))))) )
  **  (CharArray.undef_seg row_out_v (k_v + 1 ) (outlen + 1 ) )
  **  (CharArray.full cur ((string_length (payload)) + 1 ) (c_string (payload)) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "ch" ) )) # Int  |-> (Znth t_v (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0))
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (CharPtrArray2.missing_i lst lst_size i cur rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full numbuf numlen digits )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((k_v + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k_v + 1 )) ”
) \/
(
forall (rows: (@list (@list Z))) (numbuf: Z) (lst: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (lst_size: Z) (ch_v: Z) (t_v: Z) (k_v: Z) (prefix: (@list Z)) (outlen: Z) (numlen: Z) (sum: Z) (digits: (@list Z)) (i: Z) (payload: (@list Z)) (row_out_v: Z) (cur: Z) (tpl: Z) (data: Z) (out: Z) (PreH1 : (0 <= ((string_length (payload)) + 1 ))) (PreH2 : (0 <= 1)) (PreH3 : (0 <= numlen)) (PreH4 : ((Znth t_v (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0) <> 105)) (PreH5 : (t_v < 56)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (tpl = (LitMap (template_literal_113)))) (PreH9 : (cur <> 0)) (PreH10 : (row_out_v <> 0)) (PreH11 : (payload = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH12 : (digits = (decimal_digits_113 (sum)))) (PreH13 : (numlen = (Zlength (digits)))) (PreH14 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH15 : ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))))) (PreH16 : (template_fill_state_113 t_v digits k_v prefix )) (PreH17 : (0 <= ch_v)) (PreH18 : (ch_v <= 127)) (PreH19 : (0 <= t_v)) (PreH20 : (t_v <= template_len_113)) (PreH21 : (0 <= k_v)) (PreH22 : (k_v <= outlen)) (PreH23 : (0 <= i)) (PreH24 : (i < lst_size)) (PreH25 : (odd_count_state_113 rows i output_rows )) (PreH26 : (problem_113_pre_z rows )) (PreH27 : (rows_well_formed_113 rows lst_size )) (PreH28 : ((Zlength (output_rows)) = i)) (PreH29 : ((Zlength (output_ptrs)) = i)) ,
  (CharArray.full row_out_v (k_v + 1 ) (app (prefix) ((cons ((signed_last_nbits ((Znth t_v (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0)) (8))) ((@nil Z))))) )
  **  (CharArray.undef_seg row_out_v (k_v + 1 ) (outlen + 1 ) )
  **  (CharArray.full cur ((string_length (payload)) + 1 ) (c_string (payload)) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "ch" ) )) # Int  |-> (Znth t_v (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0))
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (CharPtrArray2.missing_i lst lst_size i cur rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full numbuf numlen digits )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((k_v + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k_v + 1 )) ”
).

Definition odd_count_safety_wit_38_split_goal_1 := 
forall (rows: (@list (@list Z))) (numbuf: Z) (lst: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (lst_size: Z) (ch_v: Z) (t_v: Z) (k_v: Z) (prefix: (@list Z)) (outlen: Z) (numlen: Z) (sum: Z) (digits: (@list Z)) (i: Z) (payload: (@list Z)) (row_out_v: Z) (cur: Z) (tpl: Z) (data: Z) (out: Z) (PreH1 : (0 <= ((string_length (payload)) + 1 ))) (PreH2 : (0 <= 1)) (PreH3 : (0 <= numlen)) (PreH4 : ((Znth t_v (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0) <> 105)) (PreH5 : (t_v < 56)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (tpl = (LitMap (template_literal_113)))) (PreH9 : (cur <> 0)) (PreH10 : (row_out_v <> 0)) (PreH11 : (payload = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH12 : (digits = (decimal_digits_113 (sum)))) (PreH13 : (numlen = (Zlength (digits)))) (PreH14 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH15 : ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))))) (PreH16 : (template_fill_state_113 t_v digits k_v prefix )) (PreH17 : (0 <= ch_v)) (PreH18 : (ch_v <= 127)) (PreH19 : (0 <= t_v)) (PreH20 : (t_v <= template_len_113)) (PreH21 : (0 <= k_v)) (PreH22 : (k_v <= outlen)) (PreH23 : (0 <= i)) (PreH24 : (i < lst_size)) (PreH25 : (odd_count_state_113 rows i output_rows )) (PreH26 : (problem_113_pre_z rows )) (PreH27 : (rows_well_formed_113 rows lst_size )) (PreH28 : ((Zlength (output_rows)) = i)) (PreH29 : ((Zlength (output_ptrs)) = i)) ,
  (CharArray.full row_out_v (k_v + 1 ) (app (prefix) ((cons ((signed_last_nbits ((Znth t_v (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0)) (8))) ((@nil Z))))) )
  **  (CharArray.undef_seg row_out_v (k_v + 1 ) (outlen + 1 ) )
  **  (CharArray.full cur ((string_length (payload)) + 1 ) (c_string (payload)) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "ch" ) )) # Int  |-> (Znth t_v (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0))
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (CharPtrArray2.missing_i lst lst_size i cur rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full numbuf numlen digits )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((k_v + 1 ) <= INT_MAX) ”
.

Definition odd_count_safety_wit_38_split_goal_2 := 
forall (rows: (@list (@list Z))) (numbuf: Z) (lst: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (lst_size: Z) (ch_v: Z) (t_v: Z) (k_v: Z) (prefix: (@list Z)) (outlen: Z) (numlen: Z) (sum: Z) (digits: (@list Z)) (i: Z) (payload: (@list Z)) (row_out_v: Z) (cur: Z) (tpl: Z) (data: Z) (out: Z) (PreH1 : (0 <= ((string_length (payload)) + 1 ))) (PreH2 : (0 <= 1)) (PreH3 : (0 <= numlen)) (PreH4 : ((Znth t_v (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0) <> 105)) (PreH5 : (t_v < 56)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (tpl = (LitMap (template_literal_113)))) (PreH9 : (cur <> 0)) (PreH10 : (row_out_v <> 0)) (PreH11 : (payload = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH12 : (digits = (decimal_digits_113 (sum)))) (PreH13 : (numlen = (Zlength (digits)))) (PreH14 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH15 : ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))))) (PreH16 : (template_fill_state_113 t_v digits k_v prefix )) (PreH17 : (0 <= ch_v)) (PreH18 : (ch_v <= 127)) (PreH19 : (0 <= t_v)) (PreH20 : (t_v <= template_len_113)) (PreH21 : (0 <= k_v)) (PreH22 : (k_v <= outlen)) (PreH23 : (0 <= i)) (PreH24 : (i < lst_size)) (PreH25 : (odd_count_state_113 rows i output_rows )) (PreH26 : (problem_113_pre_z rows )) (PreH27 : (rows_well_formed_113 rows lst_size )) (PreH28 : ((Zlength (output_rows)) = i)) (PreH29 : ((Zlength (output_ptrs)) = i)) ,
  (CharArray.full row_out_v (k_v + 1 ) (app (prefix) ((cons ((signed_last_nbits ((Znth t_v (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0)) (8))) ((@nil Z))))) )
  **  (CharArray.undef_seg row_out_v (k_v + 1 ) (outlen + 1 ) )
  **  (CharArray.full cur ((string_length (payload)) + 1 ) (c_string (payload)) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "ch" ) )) # Int  |-> (Znth t_v (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0))
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (CharPtrArray2.missing_i lst lst_size i cur rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full numbuf numlen digits )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((INT_MIN) <= (k_v + 1 )) ”
.

Definition odd_count_safety_wit_39 := 
forall (rows: (@list (@list Z))) (numbuf: Z) (lst: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (lst_size: Z) (ch_v: Z) (t_v: Z) (k_v: Z) (prefix: (@list Z)) (outlen: Z) (numlen: Z) (sum: Z) (digits: (@list Z)) (i: Z) (payload: (@list Z)) (row_out_v: Z) (cur: Z) (tpl: Z) (data: Z) (out: Z) (PreH1 : (0 <= ((string_length (payload)) + 1 ))) (PreH2 : (0 <= 1)) (PreH3 : (0 <= numlen)) (PreH4 : ((Znth t_v (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0) <> 105)) (PreH5 : (t_v < 56)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (tpl = (LitMap (template_literal_113)))) (PreH9 : (cur <> 0)) (PreH10 : (row_out_v <> 0)) (PreH11 : (payload = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH12 : (digits = (decimal_digits_113 (sum)))) (PreH13 : (numlen = (Zlength (digits)))) (PreH14 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH15 : ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))))) (PreH16 : (template_fill_state_113 t_v digits k_v prefix )) (PreH17 : (0 <= ch_v)) (PreH18 : (ch_v <= 127)) (PreH19 : (0 <= t_v)) (PreH20 : (t_v <= template_len_113)) (PreH21 : (0 <= k_v)) (PreH22 : (k_v <= outlen)) (PreH23 : (0 <= i)) (PreH24 : (i < lst_size)) (PreH25 : (odd_count_state_113 rows i output_rows )) (PreH26 : (problem_113_pre_z rows )) (PreH27 : (rows_well_formed_113 rows lst_size )) (PreH28 : ((Zlength (output_rows)) = i)) (PreH29 : ((Zlength (output_ptrs)) = i)) ,
  (CharArray.full row_out_v (k_v + 1 ) (app (prefix) ((cons ((signed_last_nbits ((Znth t_v (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0)) (8))) ((@nil Z))))) )
  **  (CharArray.undef_seg row_out_v (k_v + 1 ) (outlen + 1 ) )
  **  (CharArray.full cur ((string_length (payload)) + 1 ) (c_string (payload)) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "ch" ) )) # Int  |-> (Znth t_v (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0))
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (CharPtrArray2.missing_i lst lst_size i cur rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full numbuf numlen digits )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition odd_count_safety_wit_40 := 
(
forall (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (payload: (@list Z)) (prefix: (@list Z)) (row_out_v: Z) (out: Z) (data: Z) (tpl: Z) (cur: Z) (ch: Z) (i: Z) (numlen: Z) (sum: Z) (n: Z) (outlen: Z) (k: Z) (t: Z) (lst_size: Z) (lst: Z) (numbuf: Z) (retval: Z) (PreH1 : (retval = (row_out_v + (k * sizeof(CHAR) ) ))) (PreH2 : (0 <= ((string_length (payload)) + 1 ))) (PreH3 : (0 <= k)) (PreH4 : (0 <= 1)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (tpl = (LitMap (template_literal_113)))) (PreH8 : (cur <> 0)) (PreH9 : (row_out_v <> 0)) (PreH10 : (ch = 105)) (PreH11 : (payload = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH12 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH13 : (n = (Zlength (payload)))) (PreH14 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH15 : ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))))) (PreH16 : (template_fill_state_113 t (decimal_digits_113 (sum)) k prefix )) (PreH17 : (0 <= t)) (PreH18 : (t < template_len_113)) (PreH19 : ((k + numlen ) <= (outlen + 1 ))) (PreH20 : (0 <= i)) (PreH21 : (i < lst_size)) (PreH22 : (odd_count_state_113 rows i output_rows )) (PreH23 : (problem_113_pre_z rows )) (PreH24 : (rows_well_formed_113 rows lst_size )) (PreH25 : ((Zlength (output_rows)) = i)) (PreH26 : ((Zlength (output_ptrs)) = i)) ,
  (CharArray.full (row_out_v + (k * sizeof(CHAR) ) ) numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full cur ((string_length (payload)) + 1 ) (c_string (payload)) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out_v)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> (k + numlen ))
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (CharPtrArray2.missing_i lst lst_size i cur rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full row_out_v k prefix )
  **  (CharArray.undef_seg row_out_v (k + numlen ) (outlen + 1 ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((t + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (t + 1 )) ”
) \/
(
forall (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (payload: (@list Z)) (prefix: (@list Z)) (row_out_v: Z) (out: Z) (data: Z) (tpl: Z) (cur: Z) (ch: Z) (i: Z) (numlen: Z) (sum: Z) (n: Z) (outlen: Z) (k: Z) (t: Z) (lst_size: Z) (lst: Z) (numbuf: Z) (retval: Z) (PreH1 : (retval = (row_out_v + (k * sizeof(CHAR) ) ))) (PreH2 : (0 <= ((string_length (payload)) + 1 ))) (PreH3 : (0 <= k)) (PreH4 : (0 <= 1)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (tpl = (LitMap (template_literal_113)))) (PreH8 : (cur <> 0)) (PreH9 : (row_out_v <> 0)) (PreH10 : (ch = 105)) (PreH11 : (payload = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH12 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH13 : (n = (Zlength (payload)))) (PreH14 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH15 : ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))))) (PreH16 : (template_fill_state_113 t (decimal_digits_113 (sum)) k prefix )) (PreH17 : (0 <= t)) (PreH18 : (t < template_len_113)) (PreH19 : ((k + numlen ) <= (outlen + 1 ))) (PreH20 : (0 <= i)) (PreH21 : (i < lst_size)) (PreH22 : (odd_count_state_113 rows i output_rows )) (PreH23 : (problem_113_pre_z rows )) (PreH24 : (rows_well_formed_113 rows lst_size )) (PreH25 : ((Zlength (output_rows)) = i)) (PreH26 : ((Zlength (output_ptrs)) = i)) ,
  (CharArray.full (row_out_v + (k * sizeof(CHAR) ) ) numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full cur ((string_length (payload)) + 1 ) (c_string (payload)) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out_v)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> (k + numlen ))
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (CharPtrArray2.missing_i lst lst_size i cur rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full row_out_v k prefix )
  **  (CharArray.undef_seg row_out_v (k + numlen ) (outlen + 1 ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((t + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (t + 1 )) ”
).

Definition odd_count_safety_wit_40_split_goal_1 := 
forall (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (payload: (@list Z)) (prefix: (@list Z)) (row_out_v: Z) (out: Z) (data: Z) (tpl: Z) (cur: Z) (ch: Z) (i: Z) (numlen: Z) (sum: Z) (n: Z) (outlen: Z) (k: Z) (t: Z) (lst_size: Z) (lst: Z) (numbuf: Z) (retval: Z) (PreH1 : (retval = (row_out_v + (k * sizeof(CHAR) ) ))) (PreH2 : (0 <= ((string_length (payload)) + 1 ))) (PreH3 : (0 <= k)) (PreH4 : (0 <= 1)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (tpl = (LitMap (template_literal_113)))) (PreH8 : (cur <> 0)) (PreH9 : (row_out_v <> 0)) (PreH10 : (ch = 105)) (PreH11 : (payload = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH12 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH13 : (n = (Zlength (payload)))) (PreH14 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH15 : ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))))) (PreH16 : (template_fill_state_113 t (decimal_digits_113 (sum)) k prefix )) (PreH17 : (0 <= t)) (PreH18 : (t < template_len_113)) (PreH19 : ((k + numlen ) <= (outlen + 1 ))) (PreH20 : (0 <= i)) (PreH21 : (i < lst_size)) (PreH22 : (odd_count_state_113 rows i output_rows )) (PreH23 : (problem_113_pre_z rows )) (PreH24 : (rows_well_formed_113 rows lst_size )) (PreH25 : ((Zlength (output_rows)) = i)) (PreH26 : ((Zlength (output_ptrs)) = i)) ,
  (CharArray.full (row_out_v + (k * sizeof(CHAR) ) ) numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full cur ((string_length (payload)) + 1 ) (c_string (payload)) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out_v)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> (k + numlen ))
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (CharPtrArray2.missing_i lst lst_size i cur rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full row_out_v k prefix )
  **  (CharArray.undef_seg row_out_v (k + numlen ) (outlen + 1 ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((t + 1 ) <= INT_MAX) ”
.

Definition odd_count_safety_wit_40_split_goal_2 := 
forall (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (payload: (@list Z)) (prefix: (@list Z)) (row_out_v: Z) (out: Z) (data: Z) (tpl: Z) (cur: Z) (ch: Z) (i: Z) (numlen: Z) (sum: Z) (n: Z) (outlen: Z) (k: Z) (t: Z) (lst_size: Z) (lst: Z) (numbuf: Z) (retval: Z) (PreH1 : (retval = (row_out_v + (k * sizeof(CHAR) ) ))) (PreH2 : (0 <= ((string_length (payload)) + 1 ))) (PreH3 : (0 <= k)) (PreH4 : (0 <= 1)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (tpl = (LitMap (template_literal_113)))) (PreH8 : (cur <> 0)) (PreH9 : (row_out_v <> 0)) (PreH10 : (ch = 105)) (PreH11 : (payload = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH12 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH13 : (n = (Zlength (payload)))) (PreH14 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH15 : ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))))) (PreH16 : (template_fill_state_113 t (decimal_digits_113 (sum)) k prefix )) (PreH17 : (0 <= t)) (PreH18 : (t < template_len_113)) (PreH19 : ((k + numlen ) <= (outlen + 1 ))) (PreH20 : (0 <= i)) (PreH21 : (i < lst_size)) (PreH22 : (odd_count_state_113 rows i output_rows )) (PreH23 : (problem_113_pre_z rows )) (PreH24 : (rows_well_formed_113 rows lst_size )) (PreH25 : ((Zlength (output_rows)) = i)) (PreH26 : ((Zlength (output_ptrs)) = i)) ,
  (CharArray.full (row_out_v + (k * sizeof(CHAR) ) ) numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full cur ((string_length (payload)) + 1 ) (c_string (payload)) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out_v)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> (k + numlen ))
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (CharPtrArray2.missing_i lst lst_size i cur rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full row_out_v k prefix )
  **  (CharArray.undef_seg row_out_v (k + numlen ) (outlen + 1 ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((INT_MIN) <= (t + 1 )) ”
.

Definition odd_count_safety_wit_41 := 
forall (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (payload: (@list Z)) (prefix: (@list Z)) (row_out_v: Z) (out: Z) (data: Z) (tpl: Z) (cur: Z) (ch: Z) (i: Z) (numlen: Z) (sum: Z) (n: Z) (outlen: Z) (k: Z) (t: Z) (lst_size: Z) (lst: Z) (numbuf: Z) (retval: Z) (PreH1 : (retval = (row_out_v + (k * sizeof(CHAR) ) ))) (PreH2 : (0 <= ((string_length (payload)) + 1 ))) (PreH3 : (0 <= k)) (PreH4 : (0 <= 1)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (tpl = (LitMap (template_literal_113)))) (PreH8 : (cur <> 0)) (PreH9 : (row_out_v <> 0)) (PreH10 : (ch = 105)) (PreH11 : (payload = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH12 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH13 : (n = (Zlength (payload)))) (PreH14 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH15 : ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))))) (PreH16 : (template_fill_state_113 t (decimal_digits_113 (sum)) k prefix )) (PreH17 : (0 <= t)) (PreH18 : (t < template_len_113)) (PreH19 : ((k + numlen ) <= (outlen + 1 ))) (PreH20 : (0 <= i)) (PreH21 : (i < lst_size)) (PreH22 : (odd_count_state_113 rows i output_rows )) (PreH23 : (problem_113_pre_z rows )) (PreH24 : (rows_well_formed_113 rows lst_size )) (PreH25 : ((Zlength (output_rows)) = i)) (PreH26 : ((Zlength (output_ptrs)) = i)) ,
  (CharArray.full (row_out_v + (k * sizeof(CHAR) ) ) numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full cur ((string_length (payload)) + 1 ) (c_string (payload)) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out_v)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> (k + numlen ))
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (CharPtrArray2.missing_i lst lst_size i cur rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full row_out_v k prefix )
  **  (CharArray.undef_seg row_out_v (k + numlen ) (outlen + 1 ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition odd_count_safety_wit_42 := 
forall (rows: (@list (@list Z))) (numbuf: Z) (lst: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (lst_size: Z) (ch_v: Z) (t_v: Z) (k_v: Z) (prefix: (@list Z)) (outlen: Z) (numlen: Z) (sum: Z) (digits: (@list Z)) (i: Z) (payload: (@list Z)) (row_out_v: Z) (cur: Z) (tpl: Z) (data: Z) (out: Z) (PreH1 : (0 <= ((string_length (payload)) + 1 ))) (PreH2 : (0 <= 1)) (PreH3 : (0 <= numlen)) (PreH4 : ((Znth t_v (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0) <> 105)) (PreH5 : (t_v < 56)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (tpl = (LitMap (template_literal_113)))) (PreH9 : (cur <> 0)) (PreH10 : (row_out_v <> 0)) (PreH11 : (payload = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH12 : (digits = (decimal_digits_113 (sum)))) (PreH13 : (numlen = (Zlength (digits)))) (PreH14 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH15 : ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))))) (PreH16 : (template_fill_state_113 t_v digits k_v prefix )) (PreH17 : (0 <= ch_v)) (PreH18 : (ch_v <= 127)) (PreH19 : (0 <= t_v)) (PreH20 : (t_v <= template_len_113)) (PreH21 : (0 <= k_v)) (PreH22 : (k_v <= outlen)) (PreH23 : (0 <= i)) (PreH24 : (i < lst_size)) (PreH25 : (odd_count_state_113 rows i output_rows )) (PreH26 : (problem_113_pre_z rows )) (PreH27 : (rows_well_formed_113 rows lst_size )) (PreH28 : ((Zlength (output_rows)) = i)) (PreH29 : ((Zlength (output_ptrs)) = i)) ,
  (CharArray.full row_out_v (k_v + 1 ) (app (prefix) ((cons ((signed_last_nbits ((Znth t_v (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0)) (8))) ((@nil Z))))) )
  **  (CharArray.undef_seg row_out_v (k_v + 1 ) (outlen + 1 ) )
  **  (CharArray.full cur ((string_length (payload)) + 1 ) (c_string (payload)) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "k" ) )) # Int  |-> (k_v + 1 ))
  **  ((( &( "ch" ) )) # Int  |-> (Znth t_v (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0))
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (CharPtrArray2.missing_i lst lst_size i cur rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full numbuf numlen digits )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((t_v + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (t_v + 1 )) ”
.

Definition odd_count_safety_wit_43 := 
forall (rows: (@list (@list Z))) (numbuf: Z) (lst: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (lst_size: Z) (ch_v: Z) (t_v: Z) (k_v: Z) (prefix: (@list Z)) (outlen: Z) (numlen: Z) (sum: Z) (digits: (@list Z)) (i: Z) (payload: (@list Z)) (row_out_v: Z) (cur: Z) (tpl: Z) (data: Z) (out: Z) (PreH1 : (0 <= ((string_length (payload)) + 1 ))) (PreH2 : (0 <= 1)) (PreH3 : (0 <= numlen)) (PreH4 : ((Znth t_v (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0) <> 105)) (PreH5 : (t_v < 56)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (tpl = (LitMap (template_literal_113)))) (PreH9 : (cur <> 0)) (PreH10 : (row_out_v <> 0)) (PreH11 : (payload = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH12 : (digits = (decimal_digits_113 (sum)))) (PreH13 : (numlen = (Zlength (digits)))) (PreH14 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH15 : ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))))) (PreH16 : (template_fill_state_113 t_v digits k_v prefix )) (PreH17 : (0 <= ch_v)) (PreH18 : (ch_v <= 127)) (PreH19 : (0 <= t_v)) (PreH20 : (t_v <= template_len_113)) (PreH21 : (0 <= k_v)) (PreH22 : (k_v <= outlen)) (PreH23 : (0 <= i)) (PreH24 : (i < lst_size)) (PreH25 : (odd_count_state_113 rows i output_rows )) (PreH26 : (problem_113_pre_z rows )) (PreH27 : (rows_well_formed_113 rows lst_size )) (PreH28 : ((Zlength (output_rows)) = i)) (PreH29 : ((Zlength (output_ptrs)) = i)) ,
  (CharArray.full row_out_v (k_v + 1 ) (app (prefix) ((cons ((signed_last_nbits ((Znth t_v (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0)) (8))) ((@nil Z))))) )
  **  (CharArray.undef_seg row_out_v (k_v + 1 ) (outlen + 1 ) )
  **  (CharArray.full cur ((string_length (payload)) + 1 ) (c_string (payload)) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "k" ) )) # Int  |-> (k_v + 1 ))
  **  ((( &( "ch" ) )) # Int  |-> (Znth t_v (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0))
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (CharPtrArray2.missing_i lst lst_size i cur rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full numbuf numlen digits )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition odd_count_safety_wit_44 := 
forall (rows: (@list (@list Z))) (numbuf: Z) (lst: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (lst_size: Z) (ch_v: Z) (t_v: Z) (k_v: Z) (prefix: (@list Z)) (outlen: Z) (numlen: Z) (sum: Z) (digits: (@list Z)) (i: Z) (payload: (@list Z)) (row_out_v: Z) (cur: Z) (tpl: Z) (data: Z) (out: Z) (PreH1 : (t_v >= 56)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (tpl = (LitMap (template_literal_113)))) (PreH5 : (cur <> 0)) (PreH6 : (row_out_v <> 0)) (PreH7 : (payload = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH8 : (digits = (decimal_digits_113 (sum)))) (PreH9 : (numlen = (Zlength (digits)))) (PreH10 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH11 : ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))))) (PreH12 : (template_fill_state_113 t_v digits k_v prefix )) (PreH13 : (0 <= ch_v)) (PreH14 : (ch_v <= 127)) (PreH15 : (0 <= t_v)) (PreH16 : (t_v <= template_len_113)) (PreH17 : (0 <= k_v)) (PreH18 : (k_v <= outlen)) (PreH19 : (0 <= i)) (PreH20 : (i < lst_size)) (PreH21 : (odd_count_state_113 rows i output_rows )) (PreH22 : (problem_113_pre_z rows )) (PreH23 : (rows_well_formed_113 rows lst_size )) (PreH24 : ((Zlength (output_rows)) = i)) (PreH25 : ((Zlength (output_ptrs)) = i)) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (CharPtrArray2.missing_i lst lst_size i cur rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (store_string cur payload )
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full numbuf numlen digits )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full row_out_v k_v prefix )
  **  (CharArray.undef_seg row_out_v k_v (outlen + 1 ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition odd_count_safety_wit_45 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (final_row: (@list Z)) (row_out_v: Z) (cur_v: Z) (n_v: Z) (sum_v: Z) (ch_v: Z) (numlen_v: Z) (outlen_v: Z) (k_v: Z) (t_v: Z) (out: Z) (data: Z) (i: Z) (numbuf: Z) (tpl: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (row_out_v <> 0)) (PreH4 : (final_row = (odd_count_row_113 ((row_at_113 (i) (rows)))))) (PreH5 : (0 <= (i + 1 ))) (PreH6 : ((i + 1 ) <= lst_size_pre)) (PreH7 : (odd_count_state_113 rows (i + 1 ) output_rows )) (PreH8 : (problem_113_pre_z rows )) (PreH9 : (rows_well_formed_113 rows lst_size_pre )) (PreH10 : ((Zlength (output_rows)) = (i + 1 ))) (PreH11 : ((Zlength (output_ptrs)) = (i + 1 ))) (PreH12 : ((Znth (i) (output_ptrs) (0)) = row_out_v)) (PreH13 : ((Znth (i) (output_rows) ((@nil Z))) = final_row)) ,
  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "sum" ) )) # Int  |-> sum_v)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> numlen_v)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.full lst_pre lst_size_pre rows )
  **  (PtrArray.seg data 0 (i + 1 ) output_ptrs )
  **  (PtrArray.undef_seg data (i + 1 ) lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.undef_full numbuf 32 )
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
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
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (retval <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (((LitMap (("the number of odd elements in the string i of the input."%string))) + (0 * sizeof(CHAR) ) ) = (LitMap (template_literal_113))) ” 
  &&  “ (output_rows = (@nil (@list Z))) ” 
  &&  “ (output_ptrs = (@nil Z)) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.full lst_pre lst_size_pre rows )
  **  (PtrArray.undef_seg retval_2 0 lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.undef_full retval_3 32 )
  **  (store_stringLit ((LitMap (("the number of odd elements in the string i of the input."%string))) + (0 * sizeof(CHAR) ) ) template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
) \/
(
forall (lst_size_pre: Z) (rows: (@list (@list Z))) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (0 <= lst_size_pre)) (PreH5 : (lst_size_pre <= 100)) (PreH6 : (rows_well_formed_113 rows lst_size_pre )) (PreH7 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH9 : (problem_113_pre_z rows )) ,
  (CharArray.undef_full retval_3 32 )
  **  (GlobalStrings LitMap )
|--
  “ (((LitMap (("the number of odd elements in the string i of the input."%string))) + (0 * sizeof(CHAR) ) ) = (LitMap (template_literal_113))) ”
  &&  (odd_count_rows_heap_113 (@nil Z) (@nil (@list Z)) )
  **  (CharArray.undef_full retval_3 32 )
  **  (store_stringLit ((LitMap (("the number of odd elements in the string i of the input."%string))) + (0 * sizeof(CHAR) ) ) template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
).

Definition odd_count_entail_wit_1_split_goal_1 := 
forall (lst_size_pre: Z) (rows: (@list (@list Z))) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (0 <= lst_size_pre)) (PreH5 : (lst_size_pre <= 100)) (PreH6 : (rows_well_formed_113 rows lst_size_pre )) (PreH7 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH9 : (problem_113_pre_z rows )) ,
  (CharArray.undef_full retval_3 32 )
  **  (GlobalStrings LitMap )
|--
  “ (((LitMap (("the number of odd elements in the string i of the input."%string))) + (0 * sizeof(CHAR) ) ) = (LitMap (template_literal_113))) ”
.

Definition odd_count_entail_wit_1_split_goal_spatial := 
forall (lst_size_pre: Z) (rows: (@list (@list Z))) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (retval <> 0)) (PreH4 : (0 <= lst_size_pre)) (PreH5 : (lst_size_pre <= 100)) (PreH6 : (rows_well_formed_113 rows lst_size_pre )) (PreH7 : forall (p: Z) , (((0 <= p) /\ (p < lst_size_pre)) -> (((Zlength ((decimal_digits_113 ((odd_digit_count_row_113 ((row_at_113 (p) (rows)))))))) + 1 ) < 32))) (PreH8 : forall (p_2: Z) , (((0 <= p_2) /\ (p_2 < lst_size_pre)) -> ((Zlength ((odd_count_row_113 ((row_at_113 (p_2) (rows)))))) < INT_MAX))) (PreH9 : (problem_113_pre_z rows )) ,
  (CharArray.undef_full retval_3 32 )
  **  (GlobalStrings LitMap )
|--
  (odd_count_rows_heap_113 (@nil Z) (@nil (@list Z)) )
  **  (CharArray.undef_full retval_3 32 )
  **  (store_stringLit ((LitMap (("the number of odd elements in the string i of the input."%string))) + (0 * sizeof(CHAR) ) ) template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
.

Definition odd_count_entail_wit_2 := 
(
forall (rows: (@list (@list Z))) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (out: Z) (data: Z) (cur: Z) (n: Z) (sum: Z) (ch: Z) (numlen: Z) (outlen: Z) (k: Z) (t: Z) (tpl: Z) (lst_size: Z) (lst: Z) (numbuf: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (cur = 0)) (PreH4 : (n = 0)) (PreH5 : (sum = 0)) (PreH6 : (ch = 0)) (PreH7 : (numlen = 0)) (PreH8 : (outlen = 0)) (PreH9 : (k = 0)) (PreH10 : (t = 0)) (PreH11 : (tpl = (LitMap (template_literal_113)))) (PreH12 : (output_rows_2 = (@nil (@list Z)))) (PreH13 : (output_ptrs_2 = (@nil Z))) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  (CharPtrArray2.full lst lst_size rows )
  **  (PtrArray.undef_seg data 0 lst_size )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.undef_full numbuf 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= lst_size) ” 
  &&  “ ((Zlength (output_rows)) = 0) ” 
  &&  “ ((Zlength (output_ptrs)) = 0) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  (CharPtrArray2.full lst lst_size rows )
  **  (PtrArray.seg data 0 0 output_ptrs )
  **  (PtrArray.undef_seg data 0 lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
) \/
(
forall (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (out: Z) (data: Z) (cur: Z) (n: Z) (sum: Z) (ch: Z) (numlen: Z) (outlen: Z) (k: Z) (t: Z) (tpl: Z) (lst_size: Z) (numbuf: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (cur = 0)) (PreH4 : (n = 0)) (PreH5 : (sum = 0)) (PreH6 : (ch = 0)) (PreH7 : (numlen = 0)) (PreH8 : (outlen = 0)) (PreH9 : (k = 0)) (PreH10 : (t = 0)) (PreH11 : (tpl = (LitMap (template_literal_113)))) (PreH12 : (output_rows_2 = (@nil (@list Z)))) (PreH13 : (output_ptrs_2 = (@nil Z))) ,
  (GlobalStrings_missing LitMap (cons (template_literal_113) ((cons (template_literal_113) ((@nil string))))) )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.undef_full numbuf 32 )
  **  (store_stringLit tpl template_literal_113 )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= lst_size) ” 
  &&  “ ((Zlength (output_rows)) = 0) ” 
  &&  “ ((Zlength ((@nil Z))) = 0) ”
  &&  (odd_count_rows_heap_113 (@nil Z) output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
).

Definition odd_count_entail_wit_3 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (tpl: Z) (numbuf: Z) (lst: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (lst_size: Z) (i: Z) (data: Z) (out: Z) (row_ptr: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < lst_size)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (0 <= i)) (PreH6 : (i <= lst_size)) (PreH7 : ((Zlength (output_rows_2)) = i)) (PreH8 : ((Zlength (output_ptrs_2)) = i)) ,
  (CharPtrArray2.full lst lst_size rows )
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (PtrArray.seg data 0 i output_ptrs_2 )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.undef_full numbuf 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z)))  (payload: (@list Z))  (cur_v: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (row_ptr = cur_v) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (payload = (row_payload_z_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ ((row_at_113 (i) (rows)) = (c_string (payload))) ” 
  &&  “ (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) ) ” 
  &&  “ ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ ((Zlength (output_rows)) = i) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ”
  &&  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
) \/
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (lst: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (lst_size: Z) (i: Z) (data: Z) (out: Z) (row_ptr: Z)  __default__List_Z (PreH1 : (0 <= (Zlength ((Znth i rows __default__List_Z))))) (PreH2 : (i < lst_size)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (0 <= i)) (PreH6 : (i <= lst_size)) (PreH7 : ((Zlength (output_rows_2)) = i)) (PreH8 : ((Zlength (output_ptrs_2)) = i)) ,
  (CharPtrArray2.full lst lst_size rows )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ (lst = lst_pre) ” 
  &&  “ (lst_size = lst_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ ((row_at_113 (i) (rows)) = (c_string ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) ) ” 
  &&  “ ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ ((Zlength (output_rows)) = i) ” 
  &&  “ ((Zlength (output_ptrs_2)) = i) ”
  &&  (CharArray.full row_ptr ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
).

Definition odd_count_entail_wit_4 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (payload_2: (@list Z)) (row_ptr: Z) (cur_v: Z) (out: Z) (data: Z) (i: Z) (numbuf: Z) (tpl: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (row_ptr = cur_v)) (PreH6 : (0 <= i)) (PreH7 : (i < lst_size_pre)) (PreH8 : (payload_2 = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH9 : ((row_at_113 (i) (rows)) = (c_string (payload_2)))) (PreH10 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH11 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) (PreH12 : (odd_count_state_113 rows i output_rows_2 )) (PreH13 : (problem_113_pre_z rows )) (PreH14 : (rows_well_formed_113 rows lst_size_pre )) (PreH15 : ((Zlength (output_rows_2)) = i)) (PreH16 : ((Zlength (output_ptrs_2)) = i)) ,
  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (PtrArray.seg data 0 i output_ptrs_2 )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.undef_full numbuf 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z)))  (payload: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (payload = (row_payload_z_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (retval = (Zlength (payload))) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (0 = (odd_digit_count_prefix_113 (payload) (0))) ” 
  &&  “ (valid_string payload ) ” 
  &&  “ ((string_length (payload)) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ ((Zlength (output_rows)) = i) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr payload )
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
) \/
(
forall (lst_size_pre: Z) (rows: (@list (@list Z))) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (payload_2: (@list Z)) (row_ptr: Z) (cur_v: Z) (out: Z) (data: Z) (i: Z) (numbuf: Z) (retval: Z) (PreH1 : (retval = (string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))))) (PreH2 : (0 <= ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ))) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (row_ptr = cur_v)) (PreH6 : (0 <= i)) (PreH7 : (i < lst_size_pre)) (PreH8 : (payload_2 = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH9 : ((row_at_113 (i) (rows)) = (c_string (payload_2)))) (PreH10 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH11 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) (PreH12 : (odd_count_state_113 rows i output_rows_2 )) (PreH13 : (problem_113_pre_z rows )) (PreH14 : (rows_well_formed_113 rows lst_size_pre )) (PreH15 : ((Zlength (output_rows_2)) = i)) (PreH16 : ((Zlength (output_ptrs_2)) = i)) ,
  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (retval = (Zlength ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (0 = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) (0))) ” 
  &&  “ (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) ) ” 
  &&  “ ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ ((Zlength (output_rows)) = i) ” 
  &&  “ ((Zlength (output_ptrs_2)) = i) ”
  &&  (odd_count_rows_heap_113 output_ptrs_2 output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
).

Definition odd_count_entail_wit_5_1 := 
(
forall (rows: (@list (@list Z))) (tpl: Z) (numbuf: Z) (lst: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (lst_size: Z) (i: Z) (payload_2: (@list Z)) (j_v: Z) (sum_v: Z) (n_v: Z) (cur_v: Z) (data: Z) (out: Z) (PreH1 : (((Znth j_v (c_string (payload_2)) 0) % ( 2 ) ) = 1)) (PreH2 : ((Znth j_v (c_string (payload_2)) 0) <= 57)) (PreH3 : ((Znth j_v (c_string (payload_2)) 0) >= 48)) (PreH4 : (j_v < n_v)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (payload_2 = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH8 : (n_v = (Zlength (payload_2)))) (PreH9 : (0 <= j_v)) (PreH10 : (j_v <= n_v)) (PreH11 : (sum_v = (odd_digit_count_prefix_113 (payload_2) (j_v)))) (PreH12 : (valid_string payload_2 )) (PreH13 : ((string_length (payload_2)) < INT_MAX)) (PreH14 : (0 <= i)) (PreH15 : (i < lst_size)) (PreH16 : (odd_count_state_113 rows i output_rows_2 )) (PreH17 : (problem_113_pre_z rows )) (PreH18 : (rows_well_formed_113 rows lst_size )) (PreH19 : ((Zlength (output_rows_2)) = i)) (PreH20 : ((Zlength (output_ptrs_2)) = i)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  (CharPtrArray2.missing_i lst lst_size i cur_v rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
  **  (store_string cur_v payload_2 )
  **  (PtrArray.seg data 0 i output_ptrs_2 )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.undef_full numbuf 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z)))  (payload: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (payload = (row_payload_z_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (n_v = (Zlength (payload))) ” 
  &&  “ (0 <= (j_v + 1 )) ” 
  &&  “ ((j_v + 1 ) <= n_v) ” 
  &&  “ ((sum_v + 1 ) = (odd_digit_count_prefix_113 (payload) ((j_v + 1 )))) ” 
  &&  “ (valid_string payload ) ” 
  &&  “ ((string_length (payload)) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ (rows_well_formed_113 rows lst_size ) ” 
  &&  “ ((Zlength (output_rows)) = i) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  (CharPtrArray2.missing_i lst lst_size i cur_v rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
  **  (store_string cur_v payload )
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
) \/
(
forall (rows: (@list (@list Z))) (numbuf: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (lst_size: Z) (i: Z) (payload_2: (@list Z)) (j_v: Z) (sum_v: Z) (n_v: Z) (cur_v: Z) (data: Z) (out: Z) (PreH1 : (0 <= ((string_length (payload_2)) + 1 ))) (PreH2 : (((Znth j_v (c_string (payload_2)) 0) % ( 2 ) ) = 1)) (PreH3 : ((Znth j_v (c_string (payload_2)) 0) <= 57)) (PreH4 : ((Znth j_v (c_string (payload_2)) 0) >= 48)) (PreH5 : (j_v < n_v)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (payload_2 = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH9 : (n_v = (Zlength (payload_2)))) (PreH10 : (0 <= j_v)) (PreH11 : (j_v <= n_v)) (PreH12 : (sum_v = (odd_digit_count_prefix_113 (payload_2) (j_v)))) (PreH13 : (valid_string payload_2 )) (PreH14 : ((string_length (payload_2)) < INT_MAX)) (PreH15 : (0 <= i)) (PreH16 : (i < lst_size)) (PreH17 : (odd_count_state_113 rows i output_rows_2 )) (PreH18 : (problem_113_pre_z rows )) (PreH19 : (rows_well_formed_113 rows lst_size )) (PreH20 : ((Zlength (output_rows_2)) = i)) (PreH21 : ((Zlength (output_ptrs_2)) = i)) ,
  (CharArray.full cur_v ((string_length (payload_2)) + 1 ) (c_string (payload_2)) )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (n_v = (Zlength ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (0 <= (j_v + 1 )) ” 
  &&  “ ((j_v + 1 ) <= n_v) ” 
  &&  “ ((sum_v + 1 ) = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) ((j_v + 1 )))) ” 
  &&  “ (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) ) ” 
  &&  “ ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ (rows_well_formed_113 rows lst_size ) ” 
  &&  “ ((Zlength (output_rows)) = i) ” 
  &&  “ ((Zlength (output_ptrs_2)) = i) ”
  &&  (CharArray.full cur_v ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
).

Definition odd_count_entail_wit_5_2 := 
(
forall (rows: (@list (@list Z))) (tpl: Z) (numbuf: Z) (lst: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (lst_size: Z) (i: Z) (payload_2: (@list Z)) (j_v: Z) (sum_v: Z) (n_v: Z) (cur_v: Z) (data: Z) (out: Z) (PreH1 : ((Znth j_v (c_string (payload_2)) 0) > 57)) (PreH2 : ((Znth j_v (c_string (payload_2)) 0) >= 48)) (PreH3 : (j_v < n_v)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (payload_2 = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH7 : (n_v = (Zlength (payload_2)))) (PreH8 : (0 <= j_v)) (PreH9 : (j_v <= n_v)) (PreH10 : (sum_v = (odd_digit_count_prefix_113 (payload_2) (j_v)))) (PreH11 : (valid_string payload_2 )) (PreH12 : ((string_length (payload_2)) < INT_MAX)) (PreH13 : (0 <= i)) (PreH14 : (i < lst_size)) (PreH15 : (odd_count_state_113 rows i output_rows_2 )) (PreH16 : (problem_113_pre_z rows )) (PreH17 : (rows_well_formed_113 rows lst_size )) (PreH18 : ((Zlength (output_rows_2)) = i)) (PreH19 : ((Zlength (output_ptrs_2)) = i)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  (CharPtrArray2.missing_i lst lst_size i cur_v rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
  **  (store_string cur_v payload_2 )
  **  (PtrArray.seg data 0 i output_ptrs_2 )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.undef_full numbuf 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z)))  (payload: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (payload = (row_payload_z_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (n_v = (Zlength (payload))) ” 
  &&  “ (0 <= (j_v + 1 )) ” 
  &&  “ ((j_v + 1 ) <= n_v) ” 
  &&  “ (sum_v = (odd_digit_count_prefix_113 (payload) ((j_v + 1 )))) ” 
  &&  “ (valid_string payload ) ” 
  &&  “ ((string_length (payload)) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ (rows_well_formed_113 rows lst_size ) ” 
  &&  “ ((Zlength (output_rows)) = i) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  (CharPtrArray2.missing_i lst lst_size i cur_v rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
  **  (store_string cur_v payload )
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
) \/
(
forall (rows: (@list (@list Z))) (numbuf: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (lst_size: Z) (i: Z) (payload_2: (@list Z)) (j_v: Z) (sum_v: Z) (n_v: Z) (cur_v: Z) (data: Z) (out: Z) (PreH1 : (0 <= ((string_length (payload_2)) + 1 ))) (PreH2 : ((Znth j_v (c_string (payload_2)) 0) > 57)) (PreH3 : ((Znth j_v (c_string (payload_2)) 0) >= 48)) (PreH4 : (j_v < n_v)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (payload_2 = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH8 : (n_v = (Zlength (payload_2)))) (PreH9 : (0 <= j_v)) (PreH10 : (j_v <= n_v)) (PreH11 : (sum_v = (odd_digit_count_prefix_113 (payload_2) (j_v)))) (PreH12 : (valid_string payload_2 )) (PreH13 : ((string_length (payload_2)) < INT_MAX)) (PreH14 : (0 <= i)) (PreH15 : (i < lst_size)) (PreH16 : (odd_count_state_113 rows i output_rows_2 )) (PreH17 : (problem_113_pre_z rows )) (PreH18 : (rows_well_formed_113 rows lst_size )) (PreH19 : ((Zlength (output_rows_2)) = i)) (PreH20 : ((Zlength (output_ptrs_2)) = i)) ,
  (CharArray.full cur_v ((string_length (payload_2)) + 1 ) (c_string (payload_2)) )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (n_v = (Zlength ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (0 <= (j_v + 1 )) ” 
  &&  “ ((j_v + 1 ) <= n_v) ” 
  &&  “ (sum_v = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) ((j_v + 1 )))) ” 
  &&  “ (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) ) ” 
  &&  “ ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ (rows_well_formed_113 rows lst_size ) ” 
  &&  “ ((Zlength (output_rows)) = i) ” 
  &&  “ ((Zlength (output_ptrs_2)) = i) ”
  &&  (CharArray.full cur_v ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
).

Definition odd_count_entail_wit_5_3 := 
(
forall (rows: (@list (@list Z))) (tpl: Z) (numbuf: Z) (lst: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (lst_size: Z) (i: Z) (payload_2: (@list Z)) (j_v: Z) (sum_v: Z) (n_v: Z) (cur_v: Z) (data: Z) (out: Z) (PreH1 : ((Znth j_v (c_string (payload_2)) 0) < 48)) (PreH2 : (j_v < n_v)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (payload_2 = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH6 : (n_v = (Zlength (payload_2)))) (PreH7 : (0 <= j_v)) (PreH8 : (j_v <= n_v)) (PreH9 : (sum_v = (odd_digit_count_prefix_113 (payload_2) (j_v)))) (PreH10 : (valid_string payload_2 )) (PreH11 : ((string_length (payload_2)) < INT_MAX)) (PreH12 : (0 <= i)) (PreH13 : (i < lst_size)) (PreH14 : (odd_count_state_113 rows i output_rows_2 )) (PreH15 : (problem_113_pre_z rows )) (PreH16 : (rows_well_formed_113 rows lst_size )) (PreH17 : ((Zlength (output_rows_2)) = i)) (PreH18 : ((Zlength (output_ptrs_2)) = i)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  (CharPtrArray2.missing_i lst lst_size i cur_v rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
  **  (store_string cur_v payload_2 )
  **  (PtrArray.seg data 0 i output_ptrs_2 )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.undef_full numbuf 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z)))  (payload: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (payload = (row_payload_z_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (n_v = (Zlength (payload))) ” 
  &&  “ (0 <= (j_v + 1 )) ” 
  &&  “ ((j_v + 1 ) <= n_v) ” 
  &&  “ (sum_v = (odd_digit_count_prefix_113 (payload) ((j_v + 1 )))) ” 
  &&  “ (valid_string payload ) ” 
  &&  “ ((string_length (payload)) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ (rows_well_formed_113 rows lst_size ) ” 
  &&  “ ((Zlength (output_rows)) = i) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  (CharPtrArray2.missing_i lst lst_size i cur_v rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
  **  (store_string cur_v payload )
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
) \/
(
forall (rows: (@list (@list Z))) (numbuf: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (lst_size: Z) (i: Z) (payload_2: (@list Z)) (j_v: Z) (sum_v: Z) (n_v: Z) (cur_v: Z) (data: Z) (out: Z) (PreH1 : (0 <= ((string_length (payload_2)) + 1 ))) (PreH2 : ((Znth j_v (c_string (payload_2)) 0) < 48)) (PreH3 : (j_v < n_v)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (payload_2 = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH7 : (n_v = (Zlength (payload_2)))) (PreH8 : (0 <= j_v)) (PreH9 : (j_v <= n_v)) (PreH10 : (sum_v = (odd_digit_count_prefix_113 (payload_2) (j_v)))) (PreH11 : (valid_string payload_2 )) (PreH12 : ((string_length (payload_2)) < INT_MAX)) (PreH13 : (0 <= i)) (PreH14 : (i < lst_size)) (PreH15 : (odd_count_state_113 rows i output_rows_2 )) (PreH16 : (problem_113_pre_z rows )) (PreH17 : (rows_well_formed_113 rows lst_size )) (PreH18 : ((Zlength (output_rows_2)) = i)) (PreH19 : ((Zlength (output_ptrs_2)) = i)) ,
  (CharArray.full cur_v ((string_length (payload_2)) + 1 ) (c_string (payload_2)) )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (n_v = (Zlength ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (0 <= (j_v + 1 )) ” 
  &&  “ ((j_v + 1 ) <= n_v) ” 
  &&  “ (sum_v = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) ((j_v + 1 )))) ” 
  &&  “ (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) ) ” 
  &&  “ ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ (rows_well_formed_113 rows lst_size ) ” 
  &&  “ ((Zlength (output_rows)) = i) ” 
  &&  “ ((Zlength (output_ptrs_2)) = i) ”
  &&  (CharArray.full cur_v ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
).

Definition odd_count_entail_wit_5_4 := 
(
forall (rows: (@list (@list Z))) (tpl: Z) (numbuf: Z) (lst: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (lst_size: Z) (i: Z) (payload_2: (@list Z)) (j_v: Z) (sum_v: Z) (n_v: Z) (cur_v: Z) (data: Z) (out: Z) (PreH1 : (((Znth j_v (c_string (payload_2)) 0) % ( 2 ) ) <> 1)) (PreH2 : ((Znth j_v (c_string (payload_2)) 0) <= 57)) (PreH3 : ((Znth j_v (c_string (payload_2)) 0) >= 48)) (PreH4 : (j_v < n_v)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (payload_2 = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH8 : (n_v = (Zlength (payload_2)))) (PreH9 : (0 <= j_v)) (PreH10 : (j_v <= n_v)) (PreH11 : (sum_v = (odd_digit_count_prefix_113 (payload_2) (j_v)))) (PreH12 : (valid_string payload_2 )) (PreH13 : ((string_length (payload_2)) < INT_MAX)) (PreH14 : (0 <= i)) (PreH15 : (i < lst_size)) (PreH16 : (odd_count_state_113 rows i output_rows_2 )) (PreH17 : (problem_113_pre_z rows )) (PreH18 : (rows_well_formed_113 rows lst_size )) (PreH19 : ((Zlength (output_rows_2)) = i)) (PreH20 : ((Zlength (output_ptrs_2)) = i)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  (CharPtrArray2.missing_i lst lst_size i cur_v rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
  **  (store_string cur_v payload_2 )
  **  (PtrArray.seg data 0 i output_ptrs_2 )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.undef_full numbuf 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z)))  (payload: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (payload = (row_payload_z_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (n_v = (Zlength (payload))) ” 
  &&  “ (0 <= (j_v + 1 )) ” 
  &&  “ ((j_v + 1 ) <= n_v) ” 
  &&  “ (sum_v = (odd_digit_count_prefix_113 (payload) ((j_v + 1 )))) ” 
  &&  “ (valid_string payload ) ” 
  &&  “ ((string_length (payload)) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ (rows_well_formed_113 rows lst_size ) ” 
  &&  “ ((Zlength (output_rows)) = i) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  (CharPtrArray2.missing_i lst lst_size i cur_v rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
  **  (store_string cur_v payload )
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
) \/
(
forall (rows: (@list (@list Z))) (numbuf: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (lst_size: Z) (i: Z) (payload_2: (@list Z)) (j_v: Z) (sum_v: Z) (n_v: Z) (cur_v: Z) (data: Z) (out: Z) (PreH1 : (0 <= ((string_length (payload_2)) + 1 ))) (PreH2 : (((Znth j_v (c_string (payload_2)) 0) % ( 2 ) ) <> 1)) (PreH3 : ((Znth j_v (c_string (payload_2)) 0) <= 57)) (PreH4 : ((Znth j_v (c_string (payload_2)) 0) >= 48)) (PreH5 : (j_v < n_v)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (payload_2 = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH9 : (n_v = (Zlength (payload_2)))) (PreH10 : (0 <= j_v)) (PreH11 : (j_v <= n_v)) (PreH12 : (sum_v = (odd_digit_count_prefix_113 (payload_2) (j_v)))) (PreH13 : (valid_string payload_2 )) (PreH14 : ((string_length (payload_2)) < INT_MAX)) (PreH15 : (0 <= i)) (PreH16 : (i < lst_size)) (PreH17 : (odd_count_state_113 rows i output_rows_2 )) (PreH18 : (problem_113_pre_z rows )) (PreH19 : (rows_well_formed_113 rows lst_size )) (PreH20 : ((Zlength (output_rows_2)) = i)) (PreH21 : ((Zlength (output_ptrs_2)) = i)) ,
  (CharArray.full cur_v ((string_length (payload_2)) + 1 ) (c_string (payload_2)) )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (n_v = (Zlength ((row_payload_z_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (0 <= (j_v + 1 )) ” 
  &&  “ ((j_v + 1 ) <= n_v) ” 
  &&  “ (sum_v = (odd_digit_count_prefix_113 ((row_payload_z_113 ((row_at_113 (i) (rows))))) ((j_v + 1 )))) ” 
  &&  “ (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) ) ” 
  &&  “ ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ (rows_well_formed_113 rows lst_size ) ” 
  &&  “ ((Zlength (output_rows)) = i) ” 
  &&  “ ((Zlength (output_ptrs_2)) = i) ”
  &&  (CharArray.full cur_v ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
).

Definition odd_count_entail_wit_6 := 
(
forall (rows: (@list (@list Z))) (tpl: Z) (numbuf: Z) (lst: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (lst_size: Z) (i: Z) (payload_2: (@list Z)) (j_v: Z) (ch_v: Z) (sum_v: Z) (n_v: Z) (cur_v: Z) (data: Z) (out: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (0 <= 1)) (PreH3 : (0 <= retval)) (PreH4 : (retval = (Zlength ((decimal_digits_113 (sum_v)))))) (PreH5 : (0 <= ((string_length (payload_2)) + 1 ))) (PreH6 : (j_v >= n_v)) (PreH7 : (out <> 0)) (PreH8 : (data <> 0)) (PreH9 : (payload_2 = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH10 : (n_v = (Zlength (payload_2)))) (PreH11 : (0 <= j_v)) (PreH12 : (j_v <= n_v)) (PreH13 : (sum_v = (odd_digit_count_prefix_113 (payload_2) (j_v)))) (PreH14 : (valid_string payload_2 )) (PreH15 : ((string_length (payload_2)) < INT_MAX)) (PreH16 : (0 <= i)) (PreH17 : (i < lst_size)) (PreH18 : (odd_count_state_113 rows i output_rows_2 )) (PreH19 : (problem_113_pre_z rows )) (PreH20 : (rows_well_formed_113 rows lst_size )) (PreH21 : ((Zlength (output_rows_2)) = i)) (PreH22 : ((Zlength (output_ptrs_2)) = i)) ,
  (CharArray.undef_full retval_2 ((56 + (4 * (retval - 1 ) ) ) + 1 ) )
  **  (CharArray.full numbuf retval (decimal_digits_113 (sum_v)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full cur_v ((string_length (payload_2)) + 1 ) (c_string (payload_2)) )
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  (CharPtrArray2.missing_i lst lst_size i cur_v rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
  **  (PtrArray.seg data 0 i output_ptrs_2 )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z)))  (prefix: (@list Z))  (digits: (@list Z))  (payload: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (cur_v <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (payload = (row_payload_z_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (digits = (decimal_digits_113 (sum_v))) ” 
  &&  “ (retval = (Zlength (digits))) ” 
  &&  “ ((56 + (4 * (retval - 1 ) ) ) = (56 + (4 * (retval - 1 ) ) )) ” 
  &&  “ (((56 + (4 * (retval - 1 ) ) ) + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (template_fill_state_113 0 digits 0 prefix ) ” 
  &&  “ (0 <= ch_v) ” 
  &&  “ (ch_v <= 127) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= template_len_113) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (56 + (4 * (retval - 1 ) ) )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ (rows_well_formed_113 rows lst_size ) ” 
  &&  “ ((Zlength (output_rows)) = i) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  (CharPtrArray2.missing_i lst lst_size i cur_v rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
  **  (store_string cur_v payload )
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.full numbuf retval digits )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full retval_2 0 prefix )
  **  (CharArray.undef_seg retval_2 0 ((56 + (4 * (retval - 1 ) ) ) + 1 ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
) \/
(
forall (rows: (@list (@list Z))) (tpl: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (lst_size: Z) (i: Z) (payload_2: (@list Z)) (j_v: Z) (ch_v: Z) (sum_v: Z) (n_v: Z) (cur_v: Z) (data: Z) (out: Z) (retval: Z) (retval_2: Z) (PreH1 : (n_v <= INT_MAX)) (PreH2 : (n_v >= INT_MIN)) (PreH3 : (retval_2 <> 0)) (PreH4 : (0 <= 1)) (PreH5 : (0 <= retval)) (PreH6 : (retval = (Zlength ((decimal_digits_113 (sum_v)))))) (PreH7 : (0 <= ((string_length (payload_2)) + 1 ))) (PreH8 : (j_v >= n_v)) (PreH9 : (out <> 0)) (PreH10 : (data <> 0)) (PreH11 : (payload_2 = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH12 : (n_v = (Zlength (payload_2)))) (PreH13 : (0 <= j_v)) (PreH14 : (j_v <= n_v)) (PreH15 : (sum_v = (odd_digit_count_prefix_113 (payload_2) (j_v)))) (PreH16 : (valid_string payload_2 )) (PreH17 : ((string_length (payload_2)) < INT_MAX)) (PreH18 : (0 <= i)) (PreH19 : (i < lst_size)) (PreH20 : (odd_count_state_113 rows i output_rows_2 )) (PreH21 : (problem_113_pre_z rows )) (PreH22 : (rows_well_formed_113 rows lst_size )) (PreH23 : ((Zlength (output_rows_2)) = i)) (PreH24 : ((Zlength (output_ptrs_2)) = i)) ,
  (CharArray.undef_full retval_2 ((56 + (4 * (retval - 1 ) ) ) + 1 ) )
  **  (CharArray.full cur_v ((string_length (payload_2)) + 1 ) (c_string (payload_2)) )
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (cur_v <> 0) ” 
  &&  “ (retval_2 <> 0) ” 
  &&  “ (retval = (Zlength ((decimal_digits_113 (sum_v))))) ” 
  &&  “ (((56 + (4 * (retval - 1 ) ) ) + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (template_fill_state_113 0 (decimal_digits_113 (sum_v)) 0 (@nil Z) ) ” 
  &&  “ (0 <= ch_v) ” 
  &&  “ (ch_v <= 127) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= template_len_113) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (56 + (4 * (retval - 1 ) ) )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ (rows_well_formed_113 rows lst_size ) ” 
  &&  “ ((Zlength (output_rows)) = i) ” 
  &&  “ ((Zlength (output_ptrs_2)) = i) ”
  &&  (CharArray.full cur_v ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  (CharArray.undef_full retval_2 ((56 + (4 * (retval - 1 ) ) ) + 1 ) )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
).

Definition odd_count_entail_wit_7 := 
(
forall (rows: (@list (@list Z))) (numbuf: Z) (lst: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (lst_size: Z) (ch_v: Z) (t_v: Z) (k_v: Z) (prefix_2: (@list Z)) (outlen: Z) (numlen: Z) (sum: Z) (digits: (@list Z)) (i: Z) (payload_2: (@list Z)) (row_out_v: Z) (cur: Z) (tpl: Z) (data: Z) (out: Z) (PreH1 : ((Znth t_v (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0) = 105)) (PreH2 : (t_v < 56)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (tpl = (LitMap (template_literal_113)))) (PreH6 : (cur <> 0)) (PreH7 : (row_out_v <> 0)) (PreH8 : (payload_2 = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH9 : (digits = (decimal_digits_113 (sum)))) (PreH10 : (numlen = (Zlength (digits)))) (PreH11 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH12 : ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))))) (PreH13 : (template_fill_state_113 t_v digits k_v prefix_2 )) (PreH14 : (0 <= ch_v)) (PreH15 : (ch_v <= 127)) (PreH16 : (0 <= t_v)) (PreH17 : (t_v <= template_len_113)) (PreH18 : (0 <= k_v)) (PreH19 : (k_v <= outlen)) (PreH20 : (0 <= i)) (PreH21 : (i < lst_size)) (PreH22 : (odd_count_state_113 rows i output_rows_2 )) (PreH23 : (problem_113_pre_z rows )) (PreH24 : (rows_well_formed_113 rows lst_size )) (PreH25 : ((Zlength (output_rows_2)) = i)) (PreH26 : ((Zlength (output_ptrs_2)) = i)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  (CharPtrArray2.missing_i lst lst_size i cur rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (store_string cur payload_2 )
  **  (PtrArray.seg data 0 i output_ptrs_2 )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.full numbuf numlen digits )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full row_out_v k_v prefix_2 )
  **  (CharArray.undef_seg row_out_v k_v (outlen + 1 ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z)))  (prefix: (@list Z))  (n: Z)  (payload: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (cur <> 0) ” 
  &&  “ (row_out_v <> 0) ” 
  &&  “ ((Znth t_v (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0) = 105) ” 
  &&  “ (payload = (row_payload_z_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (numlen = (Zlength ((decimal_digits_113 (sum))))) ” 
  &&  “ (n = (Zlength (payload))) ” 
  &&  “ (outlen = (56 + (4 * (numlen - 1 ) ) )) ” 
  &&  “ ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (template_fill_state_113 t_v (decimal_digits_113 (sum)) k_v prefix ) ” 
  &&  “ (0 <= t_v) ” 
  &&  “ (t_v < template_len_113) ” 
  &&  “ ((k_v + numlen ) <= (outlen + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ (rows_well_formed_113 rows lst_size ) ” 
  &&  “ ((Zlength (output_rows)) = i) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ”
  &&  ((( &( "n" ) )) # Int  |-> n)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  (CharPtrArray2.missing_i lst lst_size i cur rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (store_string cur payload )
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full row_out_v k_v prefix )
  **  (CharArray.undef_full (row_out_v + (k_v * sizeof(CHAR) ) ) numlen )
  **  (CharArray.undef_seg row_out_v (k_v + numlen ) (outlen + 1 ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
) \/
(
forall (rows: (@list (@list Z))) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (lst_size: Z) (ch_v: Z) (t_v: Z) (k_v: Z) (prefix_2: (@list Z)) (outlen: Z) (numlen: Z) (sum: Z) (digits: (@list Z)) (i: Z) (payload_2: (@list Z)) (row_out_v: Z) (cur: Z) (tpl: Z) (data: Z) (out: Z) (PreH1 : (0 <= ((string_length (payload_2)) + 1 ))) (PreH2 : ((Znth t_v (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0) = 105)) (PreH3 : (t_v < 56)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (tpl = (LitMap (template_literal_113)))) (PreH7 : (cur <> 0)) (PreH8 : (row_out_v <> 0)) (PreH9 : (payload_2 = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH10 : (digits = (decimal_digits_113 (sum)))) (PreH11 : (numlen = (Zlength (digits)))) (PreH12 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH13 : ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))))) (PreH14 : (template_fill_state_113 t_v digits k_v prefix_2 )) (PreH15 : (0 <= ch_v)) (PreH16 : (ch_v <= 127)) (PreH17 : (0 <= t_v)) (PreH18 : (t_v <= template_len_113)) (PreH19 : (0 <= k_v)) (PreH20 : (k_v <= outlen)) (PreH21 : (0 <= i)) (PreH22 : (i < lst_size)) (PreH23 : (odd_count_state_113 rows i output_rows_2 )) (PreH24 : (problem_113_pre_z rows )) (PreH25 : (rows_well_formed_113 rows lst_size )) (PreH26 : ((Zlength (output_rows_2)) = i)) (PreH27 : ((Zlength (output_ptrs_2)) = i)) ,
  (GlobalStrings_missing LitMap (cons (template_literal_113) ((cons (template_literal_113) ((@nil string))))) )
  **  (CharArray.full cur ((string_length (payload_2)) + 1 ) (c_string (payload_2)) )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.undef_seg row_out_v k_v (outlen + 1 ) )
  **  (store_stringLit tpl template_literal_113 )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ (digits = (decimal_digits_113 (sum))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (cur <> 0) ” 
  &&  “ (row_out_v <> 0) ” 
  &&  “ ((Znth t_v (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0) = 105) ” 
  &&  “ (numlen = (Zlength ((decimal_digits_113 (sum))))) ” 
  &&  “ (outlen = (56 + (4 * (numlen - 1 ) ) )) ” 
  &&  “ ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (template_fill_state_113 t_v (decimal_digits_113 (sum)) k_v prefix_2 ) ” 
  &&  “ (0 <= t_v) ” 
  &&  “ (t_v < template_len_113) ” 
  &&  “ ((k_v + numlen ) <= (outlen + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ (rows_well_formed_113 rows lst_size ) ” 
  &&  “ ((Zlength (output_rows)) = i) ” 
  &&  “ ((Zlength (output_ptrs_2)) = i) ”
  &&  (CharArray.full cur ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  ((( &( "n" ) )) # Int  |-> (Zlength ((row_payload_z_113 ((row_at_113 (i) (rows)))))))
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows )
  **  (CharArray.undef_full (row_out_v + (k_v * sizeof(CHAR) ) ) numlen )
  **  (CharArray.undef_seg row_out_v (k_v + numlen ) (outlen + 1 ) )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
).

Definition odd_count_entail_wit_8_1 := 
(
forall (rows: (@list (@list Z))) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (payload_2: (@list Z)) (prefix_2: (@list Z)) (row_out_v: Z) (out: Z) (data: Z) (tpl: Z) (cur: Z) (ch: Z) (i: Z) (numlen: Z) (sum: Z) (n: Z) (outlen: Z) (k: Z) (t: Z) (lst_size: Z) (lst: Z) (numbuf: Z) (retval: Z) (PreH1 : (retval = (row_out_v + (k * sizeof(CHAR) ) ))) (PreH2 : (0 <= ((string_length (payload_2)) + 1 ))) (PreH3 : (0 <= k)) (PreH4 : (0 <= 1)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (tpl = (LitMap (template_literal_113)))) (PreH8 : (cur <> 0)) (PreH9 : (row_out_v <> 0)) (PreH10 : (ch = 105)) (PreH11 : (payload_2 = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH12 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH13 : (n = (Zlength (payload_2)))) (PreH14 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH15 : ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))))) (PreH16 : (template_fill_state_113 t (decimal_digits_113 (sum)) k prefix_2 )) (PreH17 : (0 <= t)) (PreH18 : (t < template_len_113)) (PreH19 : ((k + numlen ) <= (outlen + 1 ))) (PreH20 : (0 <= i)) (PreH21 : (i < lst_size)) (PreH22 : (odd_count_state_113 rows i output_rows_2 )) (PreH23 : (problem_113_pre_z rows )) (PreH24 : (rows_well_formed_113 rows lst_size )) (PreH25 : ((Zlength (output_rows_2)) = i)) (PreH26 : ((Zlength (output_ptrs_2)) = i)) ,
  (CharArray.full (row_out_v + (k * sizeof(CHAR) ) ) numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full cur ((string_length (payload_2)) + 1 ) (c_string (payload_2)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  (CharPtrArray2.missing_i lst lst_size i cur rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (PtrArray.seg data 0 i output_ptrs_2 )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full row_out_v k prefix_2 )
  **  (CharArray.undef_seg row_out_v (k + numlen ) (outlen + 1 ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z)))  (prefix: (@list Z))  (digits: (@list Z))  (payload: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (cur <> 0) ” 
  &&  “ (row_out_v <> 0) ” 
  &&  “ (payload = (row_payload_z_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (digits = (decimal_digits_113 (sum))) ” 
  &&  “ (numlen = (Zlength (digits))) ” 
  &&  “ (outlen = (56 + (4 * (numlen - 1 ) ) )) ” 
  &&  “ ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (template_fill_state_113 (t + 1 ) digits (k + numlen ) prefix ) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= (t + 1 )) ” 
  &&  “ ((t + 1 ) <= template_len_113) ” 
  &&  “ (0 <= (k + numlen )) ” 
  &&  “ ((k + numlen ) <= outlen) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ (rows_well_formed_113 rows lst_size ) ” 
  &&  “ ((Zlength (output_rows)) = i) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  (CharPtrArray2.missing_i lst lst_size i cur rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (store_string cur payload )
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.full numbuf numlen digits )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full row_out_v (k + numlen ) prefix )
  **  (CharArray.undef_seg row_out_v (k + numlen ) (outlen + 1 ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
) \/
(
forall (rows: (@list (@list Z))) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (payload_2: (@list Z)) (prefix_2: (@list Z)) (row_out_v: Z) (out: Z) (data: Z) (tpl: Z) (cur: Z) (ch: Z) (i: Z) (numlen: Z) (sum: Z) (n: Z) (outlen: Z) (k: Z) (t: Z) (lst_size: Z) (retval: Z) (PreH1 : (n <= INT_MAX)) (PreH2 : (n >= INT_MIN)) (PreH3 : (0 <= numlen)) (PreH4 : (retval = (row_out_v + (k * sizeof(CHAR) ) ))) (PreH5 : (0 <= ((string_length (payload_2)) + 1 ))) (PreH6 : (0 <= k)) (PreH7 : (0 <= 1)) (PreH8 : (out <> 0)) (PreH9 : (data <> 0)) (PreH10 : (tpl = (LitMap (template_literal_113)))) (PreH11 : (cur <> 0)) (PreH12 : (row_out_v <> 0)) (PreH13 : (ch = 105)) (PreH14 : (payload_2 = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH15 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH16 : (n = (Zlength (payload_2)))) (PreH17 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH18 : ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))))) (PreH19 : (template_fill_state_113 t (decimal_digits_113 (sum)) k prefix_2 )) (PreH20 : (0 <= t)) (PreH21 : (t < template_len_113)) (PreH22 : ((k + numlen ) <= (outlen + 1 ))) (PreH23 : (0 <= i)) (PreH24 : (i < lst_size)) (PreH25 : (odd_count_state_113 rows i output_rows_2 )) (PreH26 : (problem_113_pre_z rows )) (PreH27 : (rows_well_formed_113 rows lst_size )) (PreH28 : ((Zlength (output_rows_2)) = i)) (PreH29 : ((Zlength (output_ptrs_2)) = i)) ,
  (GlobalStrings_missing LitMap (cons (template_literal_113) ((cons (template_literal_113) ((@nil string))))) )
  **  (CharArray.full (row_out_v + (k * sizeof(CHAR) ) ) numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full cur ((string_length (payload_2)) + 1 ) (c_string (payload_2)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.full row_out_v k prefix_2 )
  **  (store_stringLit tpl template_literal_113 )
|--
  EX (output_rows: (@list (@list Z)))  (prefix: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (cur <> 0) ” 
  &&  “ (row_out_v <> 0) ” 
  &&  “ (numlen = (Zlength ((decimal_digits_113 (sum))))) ” 
  &&  “ (outlen = (56 + (4 * (numlen - 1 ) ) )) ” 
  &&  “ ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (template_fill_state_113 (t + 1 ) (decimal_digits_113 (sum)) (k + numlen ) prefix ) ” 
  &&  “ (0 <= ch) ” 
  &&  “ (ch <= 127) ” 
  &&  “ (0 <= (t + 1 )) ” 
  &&  “ ((t + 1 ) <= template_len_113) ” 
  &&  “ (0 <= (k + numlen )) ” 
  &&  “ ((k + numlen ) <= outlen) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ (rows_well_formed_113 rows lst_size ) ” 
  &&  “ ((Zlength (output_rows)) = i) ” 
  &&  “ ((Zlength (output_ptrs_2)) = i) ”
  &&  (CharArray.full cur ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows )
  **  (CharArray.full row_out_v (k + numlen ) prefix )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
).

Definition odd_count_entail_wit_8_2 := 
(
forall (rows: (@list (@list Z))) (numbuf: Z) (lst: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (lst_size: Z) (ch_v: Z) (t_v: Z) (k_v: Z) (prefix_2: (@list Z)) (outlen: Z) (numlen: Z) (sum: Z) (digits_2: (@list Z)) (i: Z) (payload_2: (@list Z)) (row_out_v: Z) (cur: Z) (tpl: Z) (data: Z) (out: Z) (PreH1 : (0 <= ((string_length (payload_2)) + 1 ))) (PreH2 : (0 <= 1)) (PreH3 : (0 <= numlen)) (PreH4 : ((Znth t_v (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0) <> 105)) (PreH5 : (t_v < 56)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (tpl = (LitMap (template_literal_113)))) (PreH9 : (cur <> 0)) (PreH10 : (row_out_v <> 0)) (PreH11 : (payload_2 = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH12 : (digits_2 = (decimal_digits_113 (sum)))) (PreH13 : (numlen = (Zlength (digits_2)))) (PreH14 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH15 : ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))))) (PreH16 : (template_fill_state_113 t_v digits_2 k_v prefix_2 )) (PreH17 : (0 <= ch_v)) (PreH18 : (ch_v <= 127)) (PreH19 : (0 <= t_v)) (PreH20 : (t_v <= template_len_113)) (PreH21 : (0 <= k_v)) (PreH22 : (k_v <= outlen)) (PreH23 : (0 <= i)) (PreH24 : (i < lst_size)) (PreH25 : (odd_count_state_113 rows i output_rows_2 )) (PreH26 : (problem_113_pre_z rows )) (PreH27 : (rows_well_formed_113 rows lst_size )) (PreH28 : ((Zlength (output_rows_2)) = i)) (PreH29 : ((Zlength (output_ptrs_2)) = i)) ,
  (CharArray.full row_out_v (k_v + 1 ) (app (prefix_2) ((cons ((signed_last_nbits ((Znth t_v (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0)) (8))) ((@nil Z))))) )
  **  (CharArray.undef_seg row_out_v (k_v + 1 ) (outlen + 1 ) )
  **  (CharArray.full cur ((string_length (payload_2)) + 1 ) (c_string (payload_2)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  (CharPtrArray2.missing_i lst lst_size i cur rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (PtrArray.seg data 0 i output_ptrs_2 )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.full numbuf numlen digits_2 )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z)))  (prefix: (@list Z))  (digits: (@list Z))  (payload: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (cur <> 0) ” 
  &&  “ (row_out_v <> 0) ” 
  &&  “ (payload = (row_payload_z_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (digits = (decimal_digits_113 (sum))) ” 
  &&  “ (numlen = (Zlength (digits))) ” 
  &&  “ (outlen = (56 + (4 * (numlen - 1 ) ) )) ” 
  &&  “ ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (template_fill_state_113 (t_v + 1 ) digits (k_v + 1 ) prefix ) ” 
  &&  “ (0 <= (Znth t_v (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0)) ” 
  &&  “ ((Znth t_v (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0) <= 127) ” 
  &&  “ (0 <= (t_v + 1 )) ” 
  &&  “ ((t_v + 1 ) <= template_len_113) ” 
  &&  “ (0 <= (k_v + 1 )) ” 
  &&  “ ((k_v + 1 ) <= outlen) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ (rows_well_formed_113 rows lst_size ) ” 
  &&  “ ((Zlength (output_rows)) = i) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  (CharPtrArray2.missing_i lst lst_size i cur rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (store_string cur payload )
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.full numbuf numlen digits )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full row_out_v (k_v + 1 ) prefix )
  **  (CharArray.undef_seg row_out_v (k_v + 1 ) (outlen + 1 ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
) \/
(
forall (rows: (@list (@list Z))) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (lst_size: Z) (ch_v: Z) (t_v: Z) (k_v: Z) (prefix_2: (@list Z)) (outlen: Z) (numlen: Z) (sum: Z) (digits_2: (@list Z)) (i: Z) (payload_2: (@list Z)) (row_out_v: Z) (cur: Z) (tpl: Z) (data: Z) (out: Z) (PreH1 : (0 <= ((string_length (payload_2)) + 1 ))) (PreH2 : (0 <= 1)) (PreH3 : (0 <= numlen)) (PreH4 : ((Znth t_v (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0) <> 105)) (PreH5 : (t_v < 56)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (tpl = (LitMap (template_literal_113)))) (PreH9 : (cur <> 0)) (PreH10 : (row_out_v <> 0)) (PreH11 : (payload_2 = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH12 : (digits_2 = (decimal_digits_113 (sum)))) (PreH13 : (numlen = (Zlength (digits_2)))) (PreH14 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH15 : ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))))) (PreH16 : (template_fill_state_113 t_v digits_2 k_v prefix_2 )) (PreH17 : (0 <= ch_v)) (PreH18 : (ch_v <= 127)) (PreH19 : (0 <= t_v)) (PreH20 : (t_v <= template_len_113)) (PreH21 : (0 <= k_v)) (PreH22 : (k_v <= outlen)) (PreH23 : (0 <= i)) (PreH24 : (i < lst_size)) (PreH25 : (odd_count_state_113 rows i output_rows_2 )) (PreH26 : (problem_113_pre_z rows )) (PreH27 : (rows_well_formed_113 rows lst_size )) (PreH28 : ((Zlength (output_rows_2)) = i)) (PreH29 : ((Zlength (output_ptrs_2)) = i)) ,
  (GlobalStrings_missing LitMap (cons (template_literal_113) ((cons (template_literal_113) ((@nil string))))) )
  **  (CharArray.full cur ((string_length (payload_2)) + 1 ) (c_string (payload_2)) )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (store_stringLit tpl template_literal_113 )
|--
  EX (output_rows: (@list (@list Z))) ,
  “ (digits_2 = (decimal_digits_113 (sum))) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (cur <> 0) ” 
  &&  “ (row_out_v <> 0) ” 
  &&  “ (numlen = (Zlength ((decimal_digits_113 (sum))))) ” 
  &&  “ (outlen = (56 + (4 * (numlen - 1 ) ) )) ” 
  &&  “ ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (template_fill_state_113 (t_v + 1 ) (decimal_digits_113 (sum)) (k_v + 1 ) (app (prefix_2) ((cons ((signed_last_nbits ((Znth t_v (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0)) (8))) ((@nil Z))))) ) ” 
  &&  “ (0 <= (Znth t_v (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0)) ” 
  &&  “ ((Znth t_v (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0) <= 127) ” 
  &&  “ (0 <= (t_v + 1 )) ” 
  &&  “ ((t_v + 1 ) <= template_len_113) ” 
  &&  “ (0 <= (k_v + 1 )) ” 
  &&  “ ((k_v + 1 ) <= outlen) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ (rows_well_formed_113 rows lst_size ) ” 
  &&  “ ((Zlength (output_rows)) = i) ” 
  &&  “ ((Zlength (output_ptrs_2)) = i) ”
  &&  (CharArray.full cur ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) + 1 ) (c_string ((row_payload_z_113 ((row_at_113 (i) (rows)))))) )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
).

Definition odd_count_entail_wit_9 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (lst: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (lst_size: Z) (ch_v: Z) (t_v: Z) (k_v: Z) (prefix: (@list Z)) (outlen: Z) (numlen: Z) (sum: Z) (digits: (@list Z)) (i: Z) (payload: (@list Z)) (row_out_v: Z) (cur: Z) (tpl: Z) (data: Z) (out: Z) (PreH1 : (0 <= (k_v + 1 ))) (PreH2 : (0 <= ((string_length (payload)) + 1 ))) (PreH3 : (0 <= 1)) (PreH4 : (0 <= numlen)) (PreH5 : (t_v >= 56)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (tpl = (LitMap (template_literal_113)))) (PreH9 : (cur <> 0)) (PreH10 : (row_out_v <> 0)) (PreH11 : (payload = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH12 : (digits = (decimal_digits_113 (sum)))) (PreH13 : (numlen = (Zlength (digits)))) (PreH14 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH15 : ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))))) (PreH16 : (template_fill_state_113 t_v digits k_v prefix )) (PreH17 : (0 <= ch_v)) (PreH18 : (ch_v <= 127)) (PreH19 : (0 <= t_v)) (PreH20 : (t_v <= template_len_113)) (PreH21 : (0 <= k_v)) (PreH22 : (k_v <= outlen)) (PreH23 : (0 <= i)) (PreH24 : (i < lst_size)) (PreH25 : (odd_count_state_113 rows i output_rows_2 )) (PreH26 : (problem_113_pre_z rows )) (PreH27 : (rows_well_formed_113 rows lst_size )) (PreH28 : ((Zlength (output_rows_2)) = i)) (PreH29 : ((Zlength (output_ptrs_2)) = i)) ,
  (PtrArray.seg data 0 (i + 1 ) (app (output_ptrs_2) ((cons (row_out_v) ((@nil Z))))) )
  **  (PtrArray.undef_seg data (i + 1 ) lst_size )
  **  (CharArray.full row_out_v (k_v + 1 ) (app (prefix) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg row_out_v (k_v + 1 ) (outlen + 1 ) )
  **  (CharArray.full cur ((string_length (payload)) + 1 ) (c_string (payload)) )
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (CharPtrArray2.missing_i lst lst_size i cur rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.full numbuf numlen digits )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z)))  (final_row: (@list Z))  (n_v: Z) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (row_out_v <> 0) ” 
  &&  “ (final_row = (odd_count_row_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= lst_size_pre) ” 
  &&  “ (odd_count_state_113 rows (i + 1 ) output_rows ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ ((Zlength (output_rows)) = (i + 1 )) ” 
  &&  “ ((Zlength (output_ptrs)) = (i + 1 )) ” 
  &&  “ ((Znth (i) (output_ptrs) (0)) = row_out_v) ” 
  &&  “ ((Znth (i) (output_rows) ((@nil Z))) = final_row) ”
  &&  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.full lst_pre lst_size_pre rows )
  **  (PtrArray.seg data 0 (i + 1 ) output_ptrs )
  **  (PtrArray.undef_seg data (i + 1 ) lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
) \/
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (numbuf: Z) (lst: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (lst_size: Z) (ch_v: Z) (t_v: Z) (k_v: Z) (prefix: (@list Z)) (outlen: Z) (numlen: Z) (sum: Z) (digits: (@list Z)) (i: Z) (payload: (@list Z)) (row_out_v: Z) (cur: Z) (tpl: Z) (data: Z) (out: Z) (PreH1 : (0 <= (k_v + 1 ))) (PreH2 : (0 <= ((string_length (payload)) + 1 ))) (PreH3 : (0 <= 1)) (PreH4 : (0 <= numlen)) (PreH5 : (t_v >= 56)) (PreH6 : (out <> 0)) (PreH7 : (data <> 0)) (PreH8 : (tpl = (LitMap (template_literal_113)))) (PreH9 : (cur <> 0)) (PreH10 : (row_out_v <> 0)) (PreH11 : (payload = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH12 : (digits = (decimal_digits_113 (sum)))) (PreH13 : (numlen = (Zlength (digits)))) (PreH14 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH15 : ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))))) (PreH16 : (template_fill_state_113 t_v digits k_v prefix )) (PreH17 : (0 <= ch_v)) (PreH18 : (ch_v <= 127)) (PreH19 : (0 <= t_v)) (PreH20 : (t_v <= template_len_113)) (PreH21 : (0 <= k_v)) (PreH22 : (k_v <= outlen)) (PreH23 : (0 <= i)) (PreH24 : (i < lst_size)) (PreH25 : (odd_count_state_113 rows i output_rows_2 )) (PreH26 : (problem_113_pre_z rows )) (PreH27 : (rows_well_formed_113 rows lst_size )) (PreH28 : ((Zlength (output_rows_2)) = i)) (PreH29 : ((Zlength (output_ptrs_2)) = i)) ,
  (GlobalStrings_missing LitMap (cons (template_literal_113) ((cons (template_literal_113) ((@nil string))))) )
  **  (PtrArray.undef_seg data (i + 1 ) lst_size )
  **  (CharArray.full row_out_v (k_v + 1 ) (app (prefix) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg row_out_v (k_v + 1 ) (outlen + 1 ) )
  **  (CharArray.full cur ((string_length (payload)) + 1 ) (c_string (payload)) )
  **  (CharPtrArray2.missing_i lst lst_size i cur rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.full numbuf numlen digits )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (store_stringLit tpl template_literal_113 )
|--
  EX (output_rows: (@list (@list Z)))  (n_v: Z) ,
  “ (lst = lst_pre) ” 
  &&  “ (lst_size = lst_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (row_out_v <> 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= lst_size_pre) ” 
  &&  “ (odd_count_state_113 rows (i + 1 ) output_rows ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ ((Zlength (output_rows)) = (i + 1 )) ” 
  &&  “ ((Zlength ((app (output_ptrs_2) ((cons (row_out_v) ((@nil Z))))))) = (i + 1 )) ” 
  &&  “ ((Znth (i) ((app (output_ptrs_2) ((cons (row_out_v) ((@nil Z)))))) (0)) = row_out_v) ” 
  &&  “ ((Znth (i) (output_rows) ((@nil Z))) = (odd_count_row_113 ((row_at_113 (i) (rows))))) ”
  &&  ((( &( "n" ) )) # Int  |-> n_v)
  **  (CharPtrArray2.full lst_pre lst_size_pre rows )
  **  (PtrArray.undef_seg data (i + 1 ) lst_size_pre )
  **  (odd_count_rows_heap_113 (app (output_ptrs_2) ((cons (row_out_v) ((@nil Z))))) output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
).

Definition odd_count_entail_wit_10 := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (final_row: (@list Z)) (row_out_v: Z) (out: Z) (data: Z) (i: Z) (numbuf: Z) (tpl: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (row_out_v <> 0)) (PreH4 : (final_row = (odd_count_row_113 ((row_at_113 (i) (rows)))))) (PreH5 : (0 <= (i + 1 ))) (PreH6 : ((i + 1 ) <= lst_size_pre)) (PreH7 : (odd_count_state_113 rows (i + 1 ) output_rows_2 )) (PreH8 : (problem_113_pre_z rows )) (PreH9 : (rows_well_formed_113 rows lst_size_pre )) (PreH10 : ((Zlength (output_rows_2)) = (i + 1 ))) (PreH11 : ((Zlength (output_ptrs_2)) = (i + 1 ))) (PreH12 : ((Znth (i) (output_ptrs_2) (0)) = row_out_v)) (PreH13 : ((Znth (i) (output_rows_2) ((@nil Z))) = final_row)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.full lst_pre lst_size_pre rows )
  **  (PtrArray.seg data 0 (i + 1 ) output_ptrs_2 )
  **  (PtrArray.undef_seg data (i + 1 ) lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.undef_full numbuf 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= lst_size_pre) ” 
  &&  “ ((Zlength (output_rows)) = (i + 1 )) ” 
  &&  “ ((Zlength (output_ptrs)) = (i + 1 )) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.full lst_pre lst_size_pre rows )
  **  (PtrArray.seg data 0 (i + 1 ) output_ptrs )
  **  (PtrArray.undef_seg data (i + 1 ) lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
.

Definition odd_count_entail_wit_11 := 
(
forall (rows: (@list (@list Z))) (tpl: Z) (numbuf: Z) (lst: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (lst_size: Z) (i: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (numlen_v: Z) (ch_v: Z) (sum_v: Z) (n_v: Z) (cur_v: Z) (data: Z) (out: Z) (PreH1 : (i >= lst_size)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (0 <= i)) (PreH5 : (i <= lst_size)) (PreH6 : ((Zlength (output_rows_2)) = i)) (PreH7 : ((Zlength (output_ptrs_2)) = i)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  (CharPtrArray2.full lst lst_size rows )
  **  (PtrArray.seg data 0 i output_ptrs_2 )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.undef_full numbuf 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  EX (output_ptrs: (@list Z))  (output_rows: (@list (@list Z))) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (numbuf <> 0) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (cur_v <> 0) ” 
  &&  “ (0 <= n_v) ” 
  &&  “ (0 <= sum_v) ” 
  &&  “ (0 <= ch_v) ” 
  &&  “ (ch_v <= 127) ” 
  &&  “ (0 <= numlen_v) ” 
  &&  “ (0 <= outlen_v) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (0 <= t_v) ” 
  &&  “ (t_v <= template_len_113) ” 
  &&  “ ((Zlength (output_rows)) = lst_size) ” 
  &&  “ ((Zlength (output_ptrs)) = lst_size) ” 
  &&  “ (output_rows = (odd_count_rows_113 (rows))) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ (problem_113_spec_z rows output_rows ) ” 
  &&  “ (rows_well_formed_113 rows lst_size ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  (CharPtrArray2.full lst lst_size rows )
  **  (PtrArray.seg data 0 lst_size output_ptrs )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
) \/
(
forall (rows: (@list (@list Z))) (tpl: Z) (numbuf: Z) (output_ptrs_2: (@list Z)) (output_rows_2: (@list (@list Z))) (lst_size: Z) (i: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (numlen_v: Z) (ch_v: Z) (sum_v: Z) (n_v: Z) (cur_v: Z) (data: Z) (out: Z) (PreH1 : (i >= lst_size)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (0 <= i)) (PreH5 : (i <= lst_size)) (PreH6 : ((Zlength (output_rows_2)) = i)) (PreH7 : ((Zlength (output_ptrs_2)) = i)) ,
  (PtrArray.seg data 0 i output_ptrs_2 )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.undef_full numbuf 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  EX (output_ptrs: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (numbuf <> 0) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (cur_v <> 0) ” 
  &&  “ (0 <= n_v) ” 
  &&  “ (0 <= sum_v) ” 
  &&  “ (0 <= ch_v) ” 
  &&  “ (ch_v <= 127) ” 
  &&  “ (0 <= numlen_v) ” 
  &&  “ (0 <= outlen_v) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (0 <= t_v) ” 
  &&  “ (t_v <= template_len_113) ” 
  &&  “ ((Zlength ((odd_count_rows_113 (rows)))) = lst_size) ” 
  &&  “ ((Zlength (output_ptrs)) = lst_size) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ (problem_113_spec_z rows (odd_count_rows_113 (rows)) ) ” 
  &&  “ (rows_well_formed_113 rows lst_size ) ”
  &&  (PtrArray.seg data 0 lst_size output_ptrs )
  **  (odd_count_rows_heap_113 output_ptrs (odd_count_rows_113 (rows)) )
  **  (CharArray.undef_full numbuf 32 )
  **  (GlobalStrings LitMap )
).

Definition odd_count_return_wit_1 := 
(
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (numbuf_v: Z) (out: Z) (data_2: Z) (tpl: Z) (cur: Z) (n: Z) (sum: Z) (ch: Z) (numlen: Z) (outlen: Z) (k: Z) (t: Z) (lst_size: Z) (lst: Z) (PreH1 : (out <> 0)) (PreH2 : (data_2 <> 0)) (PreH3 : (numbuf_v <> 0)) (PreH4 : (tpl = (LitMap (template_literal_113)))) (PreH5 : (cur <> 0)) (PreH6 : (0 <= n)) (PreH7 : (0 <= sum)) (PreH8 : (0 <= ch)) (PreH9 : (ch <= 127)) (PreH10 : (0 <= numlen)) (PreH11 : (0 <= outlen)) (PreH12 : (0 <= k)) (PreH13 : (0 <= t)) (PreH14 : (t <= template_len_113)) (PreH15 : ((Zlength (output_rows_2)) = lst_size)) (PreH16 : ((Zlength (output_ptrs_2)) = lst_size)) (PreH17 : (output_rows_2 = (odd_count_rows_113 (rows)))) (PreH18 : (problem_113_pre_z rows )) (PreH19 : (problem_113_spec_z rows output_rows_2 )) (PreH20 : (rows_well_formed_113 rows lst_size )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  (CharPtrArray2.full lst lst_size rows )
  **  (PtrArray.seg data_2 0 lst_size output_ptrs_2 )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.undef_full numbuf_v 32 )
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
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_rows_2: (@list (@list Z))) (output_ptrs_2: (@list Z)) (numbuf_v: Z) (out: Z) (data_2: Z) (tpl: Z) (cur: Z) (n: Z) (sum: Z) (ch: Z) (numlen: Z) (outlen: Z) (k: Z) (t: Z) (lst_size: Z) (lst: Z) (PreH1 : (out <> 0)) (PreH2 : (data_2 <> 0)) (PreH3 : (numbuf_v <> 0)) (PreH4 : (tpl = (LitMap (template_literal_113)))) (PreH5 : (cur <> 0)) (PreH6 : (0 <= n)) (PreH7 : (0 <= sum)) (PreH8 : (0 <= ch)) (PreH9 : (ch <= 127)) (PreH10 : (0 <= numlen)) (PreH11 : (0 <= outlen)) (PreH12 : (0 <= k)) (PreH13 : (0 <= t)) (PreH14 : (t <= template_len_113)) (PreH15 : ((Zlength (output_rows_2)) = lst_size)) (PreH16 : ((Zlength (output_ptrs_2)) = lst_size)) (PreH17 : (output_rows_2 = (odd_count_rows_113 (rows)))) (PreH18 : (problem_113_pre_z rows )) (PreH19 : (problem_113_spec_z rows output_rows_2 )) (PreH20 : (rows_well_formed_113 rows lst_size )) ,
  (CharPtrArray2.full lst lst_size rows )
  **  (PtrArray.seg data_2 0 lst_size output_ptrs_2 )
  **  (odd_count_rows_heap_113 output_ptrs_2 output_rows_2 )
  **  (CharArray.undef_full numbuf_v 32 )
  **  (GlobalStrings LitMap )
|--
  EX (scratch: Z)  (output_ptrs: (@list Z)) ,
  “ (lst_size = lst_size_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data_2 <> 0) ” 
  &&  “ ((Zlength ((odd_count_rows_113 (rows)))) = lst_size_pre) ” 
  &&  “ ((Zlength (output_ptrs)) = lst_size_pre) ” 
  &&  “ (problem_113_spec_z rows (odd_count_rows_113 (rows)) ) ”
  &&  (CharPtrArray2.full lst_pre lst_size_pre rows )
  **  (PtrArray.seg data_2 0 lst_size_pre output_ptrs )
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
forall (rows: (@list (@list Z))) (tpl: Z) (numbuf: Z) (lst: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (lst_size: Z) (i: Z) (data: Z) (out: Z)  __default__List_Z (PreH1 : (i < lst_size)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (0 <= i)) (PreH5 : (i <= lst_size)) (PreH6 : ((Zlength (output_rows)) = i)) (PreH7 : ((Zlength (output_ptrs)) = i)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  (CharPtrArray2.full lst lst_size rows )
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  EX (row_ptr: Z) ,
  “ (0 <= (Zlength ((Znth i rows __default__List_Z)))) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= lst_size) ” 
  &&  “ ((Zlength (output_rows)) = i) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ”
  &&  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (CharArray.full row_ptr (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (CharPtrArray2.missing_i lst lst_size i row_ptr rows )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
.

Definition odd_count_partial_solve_wit_5_pure := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (payload: (@list Z)) (row_ptr: Z) (cur_v: Z) (n_v: Z) (sum_v: Z) (ch_v: Z) (numlen_v: Z) (outlen_v: Z) (k_v: Z) (t_v: Z) (out: Z) (data: Z) (i: Z) (numbuf: Z) (tpl: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (row_ptr = cur_v)) (PreH4 : (0 <= i)) (PreH5 : (i < lst_size_pre)) (PreH6 : (payload = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH7 : ((row_at_113 (i) (rows)) = (c_string (payload)))) (PreH8 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH9 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) (PreH10 : (odd_count_state_113 rows i output_rows )) (PreH11 : (problem_113_pre_z rows )) (PreH12 : (rows_well_formed_113 rows lst_size_pre )) (PreH13 : ((Zlength (output_rows)) = i)) (PreH14 : ((Zlength (output_ptrs)) = i)) ,
  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "cur" ) )) # Ptr  |-> row_ptr)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "sum" ) )) # Int  |-> sum_v)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> numlen_v)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "i" ) )) # Int  |-> i)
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
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) ) ” 
  &&  “ ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX) ”
.

Definition odd_count_partial_solve_wit_5_aux := 
forall (lst_size_pre: Z) (lst_pre: Z) (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (payload: (@list Z)) (row_ptr: Z) (cur_v: Z) (out: Z) (data: Z) (i: Z) (numbuf: Z) (tpl: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (row_ptr = cur_v)) (PreH4 : (0 <= i)) (PreH5 : (i < lst_size_pre)) (PreH6 : (payload = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH7 : ((row_at_113 (i) (rows)) = (c_string (payload)))) (PreH8 : (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) )) (PreH9 : ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX)) (PreH10 : (odd_count_state_113 rows i output_rows )) (PreH11 : (problem_113_pre_z rows )) (PreH12 : (rows_well_formed_113 rows lst_size_pre )) (PreH13 : ((Zlength (output_rows)) = i)) (PreH14 : ((Zlength (output_ptrs)) = i)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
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
  &&  “ (row_ptr = cur_v) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size_pre) ” 
  &&  “ (payload = (row_payload_z_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ ((row_at_113 (i) (rows)) = (c_string (payload))) ” 
  &&  “ (valid_string (row_payload_z_113 ((row_at_113 (i) (rows)))) ) ” 
  &&  “ ((string_length ((row_payload_z_113 ((row_at_113 (i) (rows)))))) < INT_MAX) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ (rows_well_formed_113 rows lst_size_pre ) ” 
  &&  “ ((Zlength (output_rows)) = i) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ”
  &&  (store_string row_ptr (row_payload_z_113 ((row_at_113 (i) (rows)))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size_pre)
  **  (CharPtrArray2.missing_i lst_pre lst_size_pre i row_ptr rows )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size_pre )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
.

Definition odd_count_partial_solve_wit_5 := odd_count_partial_solve_wit_5_pure -> odd_count_partial_solve_wit_5_aux.

Definition odd_count_partial_solve_wit_6_pure := 
(
forall (rows: (@list (@list Z))) (tpl: Z) (numbuf: Z) (lst: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (lst_size: Z) (i: Z) (payload: (@list Z)) (j_v: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (numlen_v: Z) (ch_v: Z) (sum_v: Z) (n_v: Z) (cur_v: Z) (data: Z) (out: Z) (PreH1 : (j_v >= n_v)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (payload = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH5 : (n_v = (Zlength (payload)))) (PreH6 : (0 <= j_v)) (PreH7 : (j_v <= n_v)) (PreH8 : (sum_v = (odd_digit_count_prefix_113 (payload) (j_v)))) (PreH9 : (valid_string payload )) (PreH10 : ((string_length (payload)) < INT_MAX)) (PreH11 : (0 <= i)) (PreH12 : (i < lst_size)) (PreH13 : (odd_count_state_113 rows i output_rows )) (PreH14 : (problem_113_pre_z rows )) (PreH15 : (rows_well_formed_113 rows lst_size )) (PreH16 : ((Zlength (output_rows)) = i)) (PreH17 : ((Zlength (output_ptrs)) = i)) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "sum" ) )) # Int  |-> sum_v)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> numlen_v)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (CharPtrArray2.missing_i lst lst_size i cur_v rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
  **  (store_string cur_v payload )
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.undef_full numbuf 32 )
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (0 <= sum_v) ” 
  &&  “ (sum_v < INT_MAX) ” 
  &&  “ (((Zlength ((decimal_digits_113 (sum_v)))) + 1 ) < 32) ” 
  &&  “ (((Zlength ((decimal_digits_113 ((odd_digit_count_prefix_113 (payload) (j_v)))))) + 1 ) < 32) ” 
  &&  “ ((odd_digit_count_prefix_113 (payload) (j_v)) < INT_MAX) ” 
  &&  “ (0 <= (odd_digit_count_prefix_113 (payload) (j_v))) ”
) \/
(
forall (rows: (@list (@list Z))) (tpl: Z) (numbuf: Z) (lst: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (lst_size: Z) (i: Z) (payload: (@list Z)) (j_v: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (numlen_v: Z) (ch_v: Z) (sum_v: Z) (n_v: Z) (cur_v: Z) (data: Z) (out: Z) (PreH1 : (lst_size <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (t_v <= INT_MAX)) (PreH4 : (k_v <= INT_MAX)) (PreH5 : (outlen_v <= INT_MAX)) (PreH6 : (numlen_v <= INT_MAX)) (PreH7 : (ch_v <= INT_MAX)) (PreH8 : (sum_v <= INT_MAX)) (PreH9 : (n_v <= INT_MAX)) (PreH10 : (lst_size >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (t_v >= INT_MIN)) (PreH13 : (k_v >= INT_MIN)) (PreH14 : (outlen_v >= INT_MIN)) (PreH15 : (numlen_v >= INT_MIN)) (PreH16 : (ch_v >= INT_MIN)) (PreH17 : (sum_v >= INT_MIN)) (PreH18 : (n_v >= INT_MIN)) (PreH19 : (0 <= ((string_length (payload)) + 1 ))) (PreH20 : (j_v >= n_v)) (PreH21 : (out <> 0)) (PreH22 : (data <> 0)) (PreH23 : (payload = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH24 : (n_v = (Zlength (payload)))) (PreH25 : (0 <= j_v)) (PreH26 : (j_v <= n_v)) (PreH27 : (sum_v = (odd_digit_count_prefix_113 (payload) (j_v)))) (PreH28 : (valid_string payload )) (PreH29 : ((string_length (payload)) < INT_MAX)) (PreH30 : (0 <= i)) (PreH31 : (i < lst_size)) (PreH32 : (odd_count_state_113 rows i output_rows )) (PreH33 : (problem_113_pre_z rows )) (PreH34 : (rows_well_formed_113 rows lst_size )) (PreH35 : ((Zlength (output_rows)) = i)) (PreH36 : ((Zlength (output_ptrs)) = i)) ,
  (CharArray.full cur_v ((string_length (payload)) + 1 ) (c_string (payload)) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "sum" ) )) # Int  |-> sum_v)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> numlen_v)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (CharPtrArray2.missing_i lst lst_size i cur_v rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.undef_full numbuf 32 )
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (0 <= (odd_digit_count_prefix_113 (payload) (j_v))) ” 
  &&  “ ((odd_digit_count_prefix_113 (payload) (j_v)) < INT_MAX) ” 
  &&  “ (((Zlength ((decimal_digits_113 ((odd_digit_count_prefix_113 (payload) (j_v)))))) + 1 ) < 32) ” 
  &&  “ (((Zlength ((decimal_digits_113 (sum_v)))) + 1 ) < 32) ” 
  &&  “ (sum_v < INT_MAX) ” 
  &&  “ (0 <= sum_v) ”
).

Definition odd_count_partial_solve_wit_6_pure_split_goal_1 := 
forall (rows: (@list (@list Z))) (tpl: Z) (numbuf: Z) (lst: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (lst_size: Z) (i: Z) (payload: (@list Z)) (j_v: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (numlen_v: Z) (ch_v: Z) (sum_v: Z) (n_v: Z) (cur_v: Z) (data: Z) (out: Z) (PreH1 : (lst_size <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (t_v <= INT_MAX)) (PreH4 : (k_v <= INT_MAX)) (PreH5 : (outlen_v <= INT_MAX)) (PreH6 : (numlen_v <= INT_MAX)) (PreH7 : (ch_v <= INT_MAX)) (PreH8 : (sum_v <= INT_MAX)) (PreH9 : (n_v <= INT_MAX)) (PreH10 : (lst_size >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (t_v >= INT_MIN)) (PreH13 : (k_v >= INT_MIN)) (PreH14 : (outlen_v >= INT_MIN)) (PreH15 : (numlen_v >= INT_MIN)) (PreH16 : (ch_v >= INT_MIN)) (PreH17 : (sum_v >= INT_MIN)) (PreH18 : (n_v >= INT_MIN)) (PreH19 : (0 <= ((string_length (payload)) + 1 ))) (PreH20 : (j_v >= n_v)) (PreH21 : (out <> 0)) (PreH22 : (data <> 0)) (PreH23 : (payload = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH24 : (n_v = (Zlength (payload)))) (PreH25 : (0 <= j_v)) (PreH26 : (j_v <= n_v)) (PreH27 : (sum_v = (odd_digit_count_prefix_113 (payload) (j_v)))) (PreH28 : (valid_string payload )) (PreH29 : ((string_length (payload)) < INT_MAX)) (PreH30 : (0 <= i)) (PreH31 : (i < lst_size)) (PreH32 : (odd_count_state_113 rows i output_rows )) (PreH33 : (problem_113_pre_z rows )) (PreH34 : (rows_well_formed_113 rows lst_size )) (PreH35 : ((Zlength (output_rows)) = i)) (PreH36 : ((Zlength (output_ptrs)) = i)) ,
  (CharArray.full cur_v ((string_length (payload)) + 1 ) (c_string (payload)) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "sum" ) )) # Int  |-> sum_v)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> numlen_v)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (CharPtrArray2.missing_i lst lst_size i cur_v rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.undef_full numbuf 32 )
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (0 <= (odd_digit_count_prefix_113 (payload) (j_v))) ”
.

Definition odd_count_partial_solve_wit_6_pure_split_goal_2 := 
forall (rows: (@list (@list Z))) (tpl: Z) (numbuf: Z) (lst: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (lst_size: Z) (i: Z) (payload: (@list Z)) (j_v: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (numlen_v: Z) (ch_v: Z) (sum_v: Z) (n_v: Z) (cur_v: Z) (data: Z) (out: Z) (PreH1 : (lst_size <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (t_v <= INT_MAX)) (PreH4 : (k_v <= INT_MAX)) (PreH5 : (outlen_v <= INT_MAX)) (PreH6 : (numlen_v <= INT_MAX)) (PreH7 : (ch_v <= INT_MAX)) (PreH8 : (sum_v <= INT_MAX)) (PreH9 : (n_v <= INT_MAX)) (PreH10 : (lst_size >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (t_v >= INT_MIN)) (PreH13 : (k_v >= INT_MIN)) (PreH14 : (outlen_v >= INT_MIN)) (PreH15 : (numlen_v >= INT_MIN)) (PreH16 : (ch_v >= INT_MIN)) (PreH17 : (sum_v >= INT_MIN)) (PreH18 : (n_v >= INT_MIN)) (PreH19 : (0 <= ((string_length (payload)) + 1 ))) (PreH20 : (j_v >= n_v)) (PreH21 : (out <> 0)) (PreH22 : (data <> 0)) (PreH23 : (payload = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH24 : (n_v = (Zlength (payload)))) (PreH25 : (0 <= j_v)) (PreH26 : (j_v <= n_v)) (PreH27 : (sum_v = (odd_digit_count_prefix_113 (payload) (j_v)))) (PreH28 : (valid_string payload )) (PreH29 : ((string_length (payload)) < INT_MAX)) (PreH30 : (0 <= i)) (PreH31 : (i < lst_size)) (PreH32 : (odd_count_state_113 rows i output_rows )) (PreH33 : (problem_113_pre_z rows )) (PreH34 : (rows_well_formed_113 rows lst_size )) (PreH35 : ((Zlength (output_rows)) = i)) (PreH36 : ((Zlength (output_ptrs)) = i)) ,
  (CharArray.full cur_v ((string_length (payload)) + 1 ) (c_string (payload)) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "sum" ) )) # Int  |-> sum_v)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> numlen_v)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (CharPtrArray2.missing_i lst lst_size i cur_v rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.undef_full numbuf 32 )
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((odd_digit_count_prefix_113 (payload) (j_v)) < INT_MAX) ”
.

Definition odd_count_partial_solve_wit_6_pure_split_goal_3 := 
forall (rows: (@list (@list Z))) (tpl: Z) (numbuf: Z) (lst: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (lst_size: Z) (i: Z) (payload: (@list Z)) (j_v: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (numlen_v: Z) (ch_v: Z) (sum_v: Z) (n_v: Z) (cur_v: Z) (data: Z) (out: Z) (PreH1 : (lst_size <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (t_v <= INT_MAX)) (PreH4 : (k_v <= INT_MAX)) (PreH5 : (outlen_v <= INT_MAX)) (PreH6 : (numlen_v <= INT_MAX)) (PreH7 : (ch_v <= INT_MAX)) (PreH8 : (sum_v <= INT_MAX)) (PreH9 : (n_v <= INT_MAX)) (PreH10 : (lst_size >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (t_v >= INT_MIN)) (PreH13 : (k_v >= INT_MIN)) (PreH14 : (outlen_v >= INT_MIN)) (PreH15 : (numlen_v >= INT_MIN)) (PreH16 : (ch_v >= INT_MIN)) (PreH17 : (sum_v >= INT_MIN)) (PreH18 : (n_v >= INT_MIN)) (PreH19 : (0 <= ((string_length (payload)) + 1 ))) (PreH20 : (j_v >= n_v)) (PreH21 : (out <> 0)) (PreH22 : (data <> 0)) (PreH23 : (payload = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH24 : (n_v = (Zlength (payload)))) (PreH25 : (0 <= j_v)) (PreH26 : (j_v <= n_v)) (PreH27 : (sum_v = (odd_digit_count_prefix_113 (payload) (j_v)))) (PreH28 : (valid_string payload )) (PreH29 : ((string_length (payload)) < INT_MAX)) (PreH30 : (0 <= i)) (PreH31 : (i < lst_size)) (PreH32 : (odd_count_state_113 rows i output_rows )) (PreH33 : (problem_113_pre_z rows )) (PreH34 : (rows_well_formed_113 rows lst_size )) (PreH35 : ((Zlength (output_rows)) = i)) (PreH36 : ((Zlength (output_ptrs)) = i)) ,
  (CharArray.full cur_v ((string_length (payload)) + 1 ) (c_string (payload)) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "sum" ) )) # Int  |-> sum_v)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> numlen_v)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (CharPtrArray2.missing_i lst lst_size i cur_v rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.undef_full numbuf 32 )
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (((Zlength ((decimal_digits_113 ((odd_digit_count_prefix_113 (payload) (j_v)))))) + 1 ) < 32) ”
.

Definition odd_count_partial_solve_wit_6_pure_split_goal_4 := 
forall (rows: (@list (@list Z))) (tpl: Z) (numbuf: Z) (lst: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (lst_size: Z) (i: Z) (payload: (@list Z)) (j_v: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (numlen_v: Z) (ch_v: Z) (sum_v: Z) (n_v: Z) (cur_v: Z) (data: Z) (out: Z) (PreH1 : (lst_size <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (t_v <= INT_MAX)) (PreH4 : (k_v <= INT_MAX)) (PreH5 : (outlen_v <= INT_MAX)) (PreH6 : (numlen_v <= INT_MAX)) (PreH7 : (ch_v <= INT_MAX)) (PreH8 : (sum_v <= INT_MAX)) (PreH9 : (n_v <= INT_MAX)) (PreH10 : (lst_size >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (t_v >= INT_MIN)) (PreH13 : (k_v >= INT_MIN)) (PreH14 : (outlen_v >= INT_MIN)) (PreH15 : (numlen_v >= INT_MIN)) (PreH16 : (ch_v >= INT_MIN)) (PreH17 : (sum_v >= INT_MIN)) (PreH18 : (n_v >= INT_MIN)) (PreH19 : (0 <= ((string_length (payload)) + 1 ))) (PreH20 : (j_v >= n_v)) (PreH21 : (out <> 0)) (PreH22 : (data <> 0)) (PreH23 : (payload = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH24 : (n_v = (Zlength (payload)))) (PreH25 : (0 <= j_v)) (PreH26 : (j_v <= n_v)) (PreH27 : (sum_v = (odd_digit_count_prefix_113 (payload) (j_v)))) (PreH28 : (valid_string payload )) (PreH29 : ((string_length (payload)) < INT_MAX)) (PreH30 : (0 <= i)) (PreH31 : (i < lst_size)) (PreH32 : (odd_count_state_113 rows i output_rows )) (PreH33 : (problem_113_pre_z rows )) (PreH34 : (rows_well_formed_113 rows lst_size )) (PreH35 : ((Zlength (output_rows)) = i)) (PreH36 : ((Zlength (output_ptrs)) = i)) ,
  (CharArray.full cur_v ((string_length (payload)) + 1 ) (c_string (payload)) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "sum" ) )) # Int  |-> sum_v)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> numlen_v)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (CharPtrArray2.missing_i lst lst_size i cur_v rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.undef_full numbuf 32 )
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (((Zlength ((decimal_digits_113 (sum_v)))) + 1 ) < 32) ”
.

Definition odd_count_partial_solve_wit_6_pure_split_goal_5 := 
forall (rows: (@list (@list Z))) (tpl: Z) (numbuf: Z) (lst: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (lst_size: Z) (i: Z) (payload: (@list Z)) (j_v: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (numlen_v: Z) (ch_v: Z) (sum_v: Z) (n_v: Z) (cur_v: Z) (data: Z) (out: Z) (PreH1 : (lst_size <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (t_v <= INT_MAX)) (PreH4 : (k_v <= INT_MAX)) (PreH5 : (outlen_v <= INT_MAX)) (PreH6 : (numlen_v <= INT_MAX)) (PreH7 : (ch_v <= INT_MAX)) (PreH8 : (sum_v <= INT_MAX)) (PreH9 : (n_v <= INT_MAX)) (PreH10 : (lst_size >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (t_v >= INT_MIN)) (PreH13 : (k_v >= INT_MIN)) (PreH14 : (outlen_v >= INT_MIN)) (PreH15 : (numlen_v >= INT_MIN)) (PreH16 : (ch_v >= INT_MIN)) (PreH17 : (sum_v >= INT_MIN)) (PreH18 : (n_v >= INT_MIN)) (PreH19 : (0 <= ((string_length (payload)) + 1 ))) (PreH20 : (j_v >= n_v)) (PreH21 : (out <> 0)) (PreH22 : (data <> 0)) (PreH23 : (payload = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH24 : (n_v = (Zlength (payload)))) (PreH25 : (0 <= j_v)) (PreH26 : (j_v <= n_v)) (PreH27 : (sum_v = (odd_digit_count_prefix_113 (payload) (j_v)))) (PreH28 : (valid_string payload )) (PreH29 : ((string_length (payload)) < INT_MAX)) (PreH30 : (0 <= i)) (PreH31 : (i < lst_size)) (PreH32 : (odd_count_state_113 rows i output_rows )) (PreH33 : (problem_113_pre_z rows )) (PreH34 : (rows_well_formed_113 rows lst_size )) (PreH35 : ((Zlength (output_rows)) = i)) (PreH36 : ((Zlength (output_ptrs)) = i)) ,
  (CharArray.full cur_v ((string_length (payload)) + 1 ) (c_string (payload)) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "sum" ) )) # Int  |-> sum_v)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> numlen_v)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (CharPtrArray2.missing_i lst lst_size i cur_v rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.undef_full numbuf 32 )
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (sum_v < INT_MAX) ”
.

Definition odd_count_partial_solve_wit_6_pure_split_goal_6 := 
forall (rows: (@list (@list Z))) (tpl: Z) (numbuf: Z) (lst: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (lst_size: Z) (i: Z) (payload: (@list Z)) (j_v: Z) (t_v: Z) (k_v: Z) (outlen_v: Z) (numlen_v: Z) (ch_v: Z) (sum_v: Z) (n_v: Z) (cur_v: Z) (data: Z) (out: Z) (PreH1 : (lst_size <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (t_v <= INT_MAX)) (PreH4 : (k_v <= INT_MAX)) (PreH5 : (outlen_v <= INT_MAX)) (PreH6 : (numlen_v <= INT_MAX)) (PreH7 : (ch_v <= INT_MAX)) (PreH8 : (sum_v <= INT_MAX)) (PreH9 : (n_v <= INT_MAX)) (PreH10 : (lst_size >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (t_v >= INT_MIN)) (PreH13 : (k_v >= INT_MIN)) (PreH14 : (outlen_v >= INT_MIN)) (PreH15 : (numlen_v >= INT_MIN)) (PreH16 : (ch_v >= INT_MIN)) (PreH17 : (sum_v >= INT_MIN)) (PreH18 : (n_v >= INT_MIN)) (PreH19 : (0 <= ((string_length (payload)) + 1 ))) (PreH20 : (j_v >= n_v)) (PreH21 : (out <> 0)) (PreH22 : (data <> 0)) (PreH23 : (payload = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH24 : (n_v = (Zlength (payload)))) (PreH25 : (0 <= j_v)) (PreH26 : (j_v <= n_v)) (PreH27 : (sum_v = (odd_digit_count_prefix_113 (payload) (j_v)))) (PreH28 : (valid_string payload )) (PreH29 : ((string_length (payload)) < INT_MAX)) (PreH30 : (0 <= i)) (PreH31 : (i < lst_size)) (PreH32 : (odd_count_state_113 rows i output_rows )) (PreH33 : (problem_113_pre_z rows )) (PreH34 : (rows_well_formed_113 rows lst_size )) (PreH35 : ((Zlength (output_rows)) = i)) (PreH36 : ((Zlength (output_ptrs)) = i)) ,
  (CharArray.full cur_v ((string_length (payload)) + 1 ) (c_string (payload)) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "sum" ) )) # Int  |-> sum_v)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> numlen_v)
  **  ((( &( "outlen" ) )) # Int  |-> outlen_v)
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (CharPtrArray2.missing_i lst lst_size i cur_v rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.undef_full numbuf 32 )
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (0 <= sum_v) ”
.

Definition odd_count_partial_solve_wit_6_aux := 
forall (rows: (@list (@list Z))) (tpl: Z) (numbuf: Z) (lst: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (lst_size: Z) (i: Z) (payload: (@list Z)) (j_v: Z) (sum_v: Z) (n_v: Z) (cur_v: Z) (data: Z) (out: Z) (PreH1 : (j_v >= n_v)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (payload = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH5 : (n_v = (Zlength (payload)))) (PreH6 : (0 <= j_v)) (PreH7 : (j_v <= n_v)) (PreH8 : (sum_v = (odd_digit_count_prefix_113 (payload) (j_v)))) (PreH9 : (valid_string payload )) (PreH10 : ((string_length (payload)) < INT_MAX)) (PreH11 : (0 <= i)) (PreH12 : (i < lst_size)) (PreH13 : (odd_count_state_113 rows i output_rows )) (PreH14 : (problem_113_pre_z rows )) (PreH15 : (rows_well_formed_113 rows lst_size )) (PreH16 : ((Zlength (output_rows)) = i)) (PreH17 : ((Zlength (output_ptrs)) = i)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  (CharPtrArray2.missing_i lst lst_size i cur_v rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
  **  (store_string cur_v payload )
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.undef_full numbuf 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (0 <= sum_v) ” 
  &&  “ (sum_v < INT_MAX) ” 
  &&  “ (((Zlength ((decimal_digits_113 (sum_v)))) + 1 ) < 32) ” 
  &&  “ (((Zlength ((decimal_digits_113 ((odd_digit_count_prefix_113 (payload) (j_v)))))) + 1 ) < 32) ” 
  &&  “ ((odd_digit_count_prefix_113 (payload) (j_v)) < INT_MAX) ” 
  &&  “ (0 <= (odd_digit_count_prefix_113 (payload) (j_v))) ” 
  &&  “ (0 <= ((string_length (payload)) + 1 )) ” 
  &&  “ (j_v >= n_v) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (payload = (row_payload_z_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (n_v = (Zlength (payload))) ” 
  &&  “ (0 <= j_v) ” 
  &&  “ (j_v <= n_v) ” 
  &&  “ (sum_v = (odd_digit_count_prefix_113 (payload) (j_v))) ” 
  &&  “ (valid_string payload ) ” 
  &&  “ ((string_length (payload)) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ (rows_well_formed_113 rows lst_size ) ” 
  &&  “ ((Zlength (output_rows)) = i) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ”
  &&  (CharArray.undef_full numbuf 32 )
  **  (CharArray.full cur_v ((string_length (payload)) + 1 ) (c_string (payload)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  (CharPtrArray2.missing_i lst lst_size i cur_v rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
.

Definition odd_count_partial_solve_wit_6 := odd_count_partial_solve_wit_6_pure -> odd_count_partial_solve_wit_6_aux.

Definition odd_count_partial_solve_wit_7_pure := 
(
forall (rows: (@list (@list Z))) (tpl: Z) (numbuf: Z) (lst: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (lst_size: Z) (i: Z) (payload: (@list Z)) (j_v: Z) (t_v: Z) (k_v: Z) (ch_v: Z) (sum_v: Z) (n_v: Z) (cur_v: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (retval = (Zlength ((decimal_digits_113 (sum_v)))))) (PreH2 : (0 <= ((string_length (payload)) + 1 ))) (PreH3 : (j_v >= n_v)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (payload = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH7 : (n_v = (Zlength (payload)))) (PreH8 : (0 <= j_v)) (PreH9 : (j_v <= n_v)) (PreH10 : (sum_v = (odd_digit_count_prefix_113 (payload) (j_v)))) (PreH11 : (valid_string payload )) (PreH12 : ((string_length (payload)) < INT_MAX)) (PreH13 : (0 <= i)) (PreH14 : (i < lst_size)) (PreH15 : (odd_count_state_113 rows i output_rows )) (PreH16 : (problem_113_pre_z rows )) (PreH17 : (rows_well_formed_113 rows lst_size )) (PreH18 : ((Zlength (output_rows)) = i)) (PreH19 : ((Zlength (output_ptrs)) = i)) ,
  ((( &( "row_out" ) )) # Ptr  |->_)
  **  (CharArray.full numbuf retval (decimal_digits_113 (sum_v)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full cur_v ((string_length (payload)) + 1 ) (c_string (payload)) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "sum" ) )) # Int  |-> sum_v)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> retval)
  **  ((( &( "outlen" ) )) # Int  |-> (56 + (4 * (retval - 1 ) ) ))
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (CharPtrArray2.missing_i lst lst_size i cur_v rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (((56 + (4 * (retval - 1 ) ) ) + 1 ) > 0) ” 
  &&  “ (((56 + (4 * (retval - 1 ) ) ) + 1 ) < INT_MAX) ”
) \/
(
forall (rows: (@list (@list Z))) (tpl: Z) (numbuf: Z) (lst: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (lst_size: Z) (i: Z) (payload: (@list Z)) (j_v: Z) (t_v: Z) (k_v: Z) (ch_v: Z) (sum_v: Z) (n_v: Z) (cur_v: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (lst_size <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (t_v <= INT_MAX)) (PreH4 : (k_v <= INT_MAX)) (PreH5 : ((56 + (4 * (retval - 1 ) ) ) <= INT_MAX)) (PreH6 : (retval <= INT_MAX)) (PreH7 : (ch_v <= INT_MAX)) (PreH8 : (sum_v <= INT_MAX)) (PreH9 : (n_v <= INT_MAX)) (PreH10 : (lst_size >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (t_v >= INT_MIN)) (PreH13 : (k_v >= INT_MIN)) (PreH14 : ((56 + (4 * (retval - 1 ) ) ) >= INT_MIN)) (PreH15 : (retval >= INT_MIN)) (PreH16 : (ch_v >= INT_MIN)) (PreH17 : (sum_v >= INT_MIN)) (PreH18 : (n_v >= INT_MIN)) (PreH19 : (0 <= 1)) (PreH20 : (0 <= retval)) (PreH21 : (retval = (Zlength ((decimal_digits_113 (sum_v)))))) (PreH22 : (0 <= ((string_length (payload)) + 1 ))) (PreH23 : (j_v >= n_v)) (PreH24 : (out <> 0)) (PreH25 : (data <> 0)) (PreH26 : (payload = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH27 : (n_v = (Zlength (payload)))) (PreH28 : (0 <= j_v)) (PreH29 : (j_v <= n_v)) (PreH30 : (sum_v = (odd_digit_count_prefix_113 (payload) (j_v)))) (PreH31 : (valid_string payload )) (PreH32 : ((string_length (payload)) < INT_MAX)) (PreH33 : (0 <= i)) (PreH34 : (i < lst_size)) (PreH35 : (odd_count_state_113 rows i output_rows )) (PreH36 : (problem_113_pre_z rows )) (PreH37 : (rows_well_formed_113 rows lst_size )) (PreH38 : ((Zlength (output_rows)) = i)) (PreH39 : ((Zlength (output_ptrs)) = i)) ,
  ((( &( "row_out" ) )) # Ptr  |->_)
  **  (CharArray.full numbuf retval (decimal_digits_113 (sum_v)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full cur_v ((string_length (payload)) + 1 ) (c_string (payload)) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "sum" ) )) # Int  |-> sum_v)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> retval)
  **  ((( &( "outlen" ) )) # Int  |-> (56 + (4 * (retval - 1 ) ) ))
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (CharPtrArray2.missing_i lst lst_size i cur_v rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (((56 + (4 * (retval - 1 ) ) ) + 1 ) < INT_MAX) ”
).

Definition odd_count_partial_solve_wit_7_pure_split_goal_1 := 
forall (rows: (@list (@list Z))) (tpl: Z) (numbuf: Z) (lst: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (lst_size: Z) (i: Z) (payload: (@list Z)) (j_v: Z) (t_v: Z) (k_v: Z) (ch_v: Z) (sum_v: Z) (n_v: Z) (cur_v: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (lst_size <= INT_MAX)) (PreH2 : (i <= INT_MAX)) (PreH3 : (t_v <= INT_MAX)) (PreH4 : (k_v <= INT_MAX)) (PreH5 : ((56 + (4 * (retval - 1 ) ) ) <= INT_MAX)) (PreH6 : (retval <= INT_MAX)) (PreH7 : (ch_v <= INT_MAX)) (PreH8 : (sum_v <= INT_MAX)) (PreH9 : (n_v <= INT_MAX)) (PreH10 : (lst_size >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (t_v >= INT_MIN)) (PreH13 : (k_v >= INT_MIN)) (PreH14 : ((56 + (4 * (retval - 1 ) ) ) >= INT_MIN)) (PreH15 : (retval >= INT_MIN)) (PreH16 : (ch_v >= INT_MIN)) (PreH17 : (sum_v >= INT_MIN)) (PreH18 : (n_v >= INT_MIN)) (PreH19 : (0 <= 1)) (PreH20 : (0 <= retval)) (PreH21 : (retval = (Zlength ((decimal_digits_113 (sum_v)))))) (PreH22 : (0 <= ((string_length (payload)) + 1 ))) (PreH23 : (j_v >= n_v)) (PreH24 : (out <> 0)) (PreH25 : (data <> 0)) (PreH26 : (payload = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH27 : (n_v = (Zlength (payload)))) (PreH28 : (0 <= j_v)) (PreH29 : (j_v <= n_v)) (PreH30 : (sum_v = (odd_digit_count_prefix_113 (payload) (j_v)))) (PreH31 : (valid_string payload )) (PreH32 : ((string_length (payload)) < INT_MAX)) (PreH33 : (0 <= i)) (PreH34 : (i < lst_size)) (PreH35 : (odd_count_state_113 rows i output_rows )) (PreH36 : (problem_113_pre_z rows )) (PreH37 : (rows_well_formed_113 rows lst_size )) (PreH38 : ((Zlength (output_rows)) = i)) (PreH39 : ((Zlength (output_ptrs)) = i)) ,
  ((( &( "row_out" ) )) # Ptr  |->_)
  **  (CharArray.full numbuf retval (decimal_digits_113 (sum_v)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full cur_v ((string_length (payload)) + 1 ) (c_string (payload)) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "cur" ) )) # Ptr  |-> cur_v)
  **  ((( &( "n" ) )) # Int  |-> n_v)
  **  ((( &( "sum" ) )) # Int  |-> sum_v)
  **  ((( &( "ch" ) )) # Int  |-> ch_v)
  **  ((( &( "numlen" ) )) # Int  |-> retval)
  **  ((( &( "outlen" ) )) # Int  |-> (56 + (4 * (retval - 1 ) ) ))
  **  ((( &( "k" ) )) # Int  |-> k_v)
  **  ((( &( "t" ) )) # Int  |-> t_v)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (CharPtrArray2.missing_i lst lst_size i cur_v rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (((56 + (4 * (retval - 1 ) ) ) + 1 ) < INT_MAX) ”
.

Definition odd_count_partial_solve_wit_7_aux := 
forall (rows: (@list (@list Z))) (tpl: Z) (numbuf: Z) (lst: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (lst_size: Z) (i: Z) (payload: (@list Z)) (j_v: Z) (sum_v: Z) (n_v: Z) (cur_v: Z) (data: Z) (out: Z) (retval: Z) (PreH1 : (retval = (Zlength ((decimal_digits_113 (sum_v)))))) (PreH2 : (0 <= ((string_length (payload)) + 1 ))) (PreH3 : (j_v >= n_v)) (PreH4 : (out <> 0)) (PreH5 : (data <> 0)) (PreH6 : (payload = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH7 : (n_v = (Zlength (payload)))) (PreH8 : (0 <= j_v)) (PreH9 : (j_v <= n_v)) (PreH10 : (sum_v = (odd_digit_count_prefix_113 (payload) (j_v)))) (PreH11 : (valid_string payload )) (PreH12 : ((string_length (payload)) < INT_MAX)) (PreH13 : (0 <= i)) (PreH14 : (i < lst_size)) (PreH15 : (odd_count_state_113 rows i output_rows )) (PreH16 : (problem_113_pre_z rows )) (PreH17 : (rows_well_formed_113 rows lst_size )) (PreH18 : ((Zlength (output_rows)) = i)) (PreH19 : ((Zlength (output_ptrs)) = i)) ,
  (CharArray.full numbuf retval (decimal_digits_113 (sum_v)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full cur_v ((string_length (payload)) + 1 ) (c_string (payload)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  (CharPtrArray2.missing_i lst lst_size i cur_v rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (((56 + (4 * (retval - 1 ) ) ) + 1 ) > 0) ” 
  &&  “ (((56 + (4 * (retval - 1 ) ) ) + 1 ) < INT_MAX) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval = (Zlength ((decimal_digits_113 (sum_v))))) ” 
  &&  “ (0 <= ((string_length (payload)) + 1 )) ” 
  &&  “ (j_v >= n_v) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (payload = (row_payload_z_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (n_v = (Zlength (payload))) ” 
  &&  “ (0 <= j_v) ” 
  &&  “ (j_v <= n_v) ” 
  &&  “ (sum_v = (odd_digit_count_prefix_113 (payload) (j_v))) ” 
  &&  “ (valid_string payload ) ” 
  &&  “ ((string_length (payload)) < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ (rows_well_formed_113 rows lst_size ) ” 
  &&  “ ((Zlength (output_rows)) = i) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ”
  &&  (CharArray.full numbuf retval (decimal_digits_113 (sum_v)) )
  **  (CharArray.full (numbuf + (retval * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (retval + 1 ) 32 )
  **  (CharArray.full cur_v ((string_length (payload)) + 1 ) (c_string (payload)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  (CharPtrArray2.missing_i lst lst_size i cur_v rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur_v)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
.

Definition odd_count_partial_solve_wit_7 := odd_count_partial_solve_wit_7_pure -> odd_count_partial_solve_wit_7_aux.

Definition odd_count_partial_solve_wit_8_pure := 
(
forall (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (payload: (@list Z)) (prefix: (@list Z)) (row_out_v: Z) (out: Z) (data: Z) (tpl: Z) (cur: Z) (ch: Z) (i: Z) (numlen: Z) (sum: Z) (n: Z) (outlen: Z) (k: Z) (t: Z) (lst_size: Z) (lst: Z) (numbuf: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (tpl = (LitMap (template_literal_113)))) (PreH4 : (cur <> 0)) (PreH5 : (row_out_v <> 0)) (PreH6 : (ch = 105)) (PreH7 : (payload = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH8 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH9 : (n = (Zlength (payload)))) (PreH10 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH11 : ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))))) (PreH12 : (template_fill_state_113 t (decimal_digits_113 (sum)) k prefix )) (PreH13 : (0 <= t)) (PreH14 : (t < template_len_113)) (PreH15 : ((k + numlen ) <= (outlen + 1 ))) (PreH16 : (0 <= i)) (PreH17 : (i < lst_size)) (PreH18 : (odd_count_state_113 rows i output_rows )) (PreH19 : (problem_113_pre_z rows )) (PreH20 : (rows_well_formed_113 rows lst_size )) (PreH21 : ((Zlength (output_rows)) = i)) (PreH22 : ((Zlength (output_ptrs)) = i)) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out_v)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (CharPtrArray2.missing_i lst lst_size i cur rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (store_string cur payload )
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full row_out_v k prefix )
  **  (CharArray.undef_full (row_out_v + (k * sizeof(CHAR) ) ) numlen )
  **  (CharArray.undef_seg row_out_v (k + numlen ) (outlen + 1 ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((Zlength ((decimal_digits_113 (sum)))) = numlen) ” 
  &&  “ (0 <= numlen) ” 
  &&  “ (numlen < INT_MAX) ” 
  &&  “ ((Zlength ((decimal_digits_113 (sum)))) < INT_MAX) ” 
  &&  “ (0 <= (Zlength ((decimal_digits_113 (sum))))) ” 
  &&  “ (all_ascii (decimal_digits_113 (sum)) ) ”
) \/
(
forall (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (payload: (@list Z)) (prefix: (@list Z)) (row_out_v: Z) (out: Z) (data: Z) (tpl: Z) (cur: Z) (ch: Z) (i: Z) (numlen: Z) (sum: Z) (n: Z) (outlen: Z) (k: Z) (t: Z) (lst_size: Z) (lst: Z) (numbuf: Z) (PreH1 : (lst_size <= INT_MAX)) (PreH2 : (t <= INT_MAX)) (PreH3 : (k <= INT_MAX)) (PreH4 : (outlen <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (sum <= INT_MAX)) (PreH7 : (numlen <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (ch <= INT_MAX)) (PreH10 : (lst_size >= INT_MIN)) (PreH11 : (t >= INT_MIN)) (PreH12 : (k >= INT_MIN)) (PreH13 : (outlen >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (sum >= INT_MIN)) (PreH16 : (numlen >= INT_MIN)) (PreH17 : (i >= INT_MIN)) (PreH18 : (ch >= INT_MIN)) (PreH19 : (0 <= ((string_length (payload)) + 1 ))) (PreH20 : (0 <= k)) (PreH21 : (0 <= 1)) (PreH22 : (0 <= numlen)) (PreH23 : (out <> 0)) (PreH24 : (data <> 0)) (PreH25 : (tpl = (LitMap (template_literal_113)))) (PreH26 : (cur <> 0)) (PreH27 : (row_out_v <> 0)) (PreH28 : (ch = 105)) (PreH29 : (payload = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH30 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH31 : (n = (Zlength (payload)))) (PreH32 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH33 : ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))))) (PreH34 : (template_fill_state_113 t (decimal_digits_113 (sum)) k prefix )) (PreH35 : (0 <= t)) (PreH36 : (t < template_len_113)) (PreH37 : ((k + numlen ) <= (outlen + 1 ))) (PreH38 : (0 <= i)) (PreH39 : (i < lst_size)) (PreH40 : (odd_count_state_113 rows i output_rows )) (PreH41 : (problem_113_pre_z rows )) (PreH42 : (rows_well_formed_113 rows lst_size )) (PreH43 : ((Zlength (output_rows)) = i)) (PreH44 : ((Zlength (output_ptrs)) = i)) ,
  (CharArray.full cur ((string_length (payload)) + 1 ) (c_string (payload)) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out_v)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (CharPtrArray2.missing_i lst lst_size i cur rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full row_out_v k prefix )
  **  (CharArray.undef_full (row_out_v + (k * sizeof(CHAR) ) ) numlen )
  **  (CharArray.undef_seg row_out_v (k + numlen ) (outlen + 1 ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (all_ascii (decimal_digits_113 (sum)) ) ”
).

Definition odd_count_partial_solve_wit_8_pure_split_goal_1 := 
forall (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (payload: (@list Z)) (prefix: (@list Z)) (row_out_v: Z) (out: Z) (data: Z) (tpl: Z) (cur: Z) (ch: Z) (i: Z) (numlen: Z) (sum: Z) (n: Z) (outlen: Z) (k: Z) (t: Z) (lst_size: Z) (lst: Z) (numbuf: Z) (PreH1 : (lst_size <= INT_MAX)) (PreH2 : (t <= INT_MAX)) (PreH3 : (k <= INT_MAX)) (PreH4 : (outlen <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (sum <= INT_MAX)) (PreH7 : (numlen <= INT_MAX)) (PreH8 : (i <= INT_MAX)) (PreH9 : (ch <= INT_MAX)) (PreH10 : (lst_size >= INT_MIN)) (PreH11 : (t >= INT_MIN)) (PreH12 : (k >= INT_MIN)) (PreH13 : (outlen >= INT_MIN)) (PreH14 : (n >= INT_MIN)) (PreH15 : (sum >= INT_MIN)) (PreH16 : (numlen >= INT_MIN)) (PreH17 : (i >= INT_MIN)) (PreH18 : (ch >= INT_MIN)) (PreH19 : (0 <= ((string_length (payload)) + 1 ))) (PreH20 : (0 <= k)) (PreH21 : (0 <= 1)) (PreH22 : (0 <= numlen)) (PreH23 : (out <> 0)) (PreH24 : (data <> 0)) (PreH25 : (tpl = (LitMap (template_literal_113)))) (PreH26 : (cur <> 0)) (PreH27 : (row_out_v <> 0)) (PreH28 : (ch = 105)) (PreH29 : (payload = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH30 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH31 : (n = (Zlength (payload)))) (PreH32 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH33 : ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))))) (PreH34 : (template_fill_state_113 t (decimal_digits_113 (sum)) k prefix )) (PreH35 : (0 <= t)) (PreH36 : (t < template_len_113)) (PreH37 : ((k + numlen ) <= (outlen + 1 ))) (PreH38 : (0 <= i)) (PreH39 : (i < lst_size)) (PreH40 : (odd_count_state_113 rows i output_rows )) (PreH41 : (problem_113_pre_z rows )) (PreH42 : (rows_well_formed_113 rows lst_size )) (PreH43 : ((Zlength (output_rows)) = i)) (PreH44 : ((Zlength (output_ptrs)) = i)) ,
  (CharArray.full cur ((string_length (payload)) + 1 ) (c_string (payload)) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((( &( "tpl" ) )) # Ptr  |-> tpl)
  **  ((( &( "cur" ) )) # Ptr  |-> cur)
  **  ((( &( "row_out" ) )) # Ptr  |-> row_out_v)
  **  ((( &( "ch" ) )) # Int  |-> ch)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "numlen" ) )) # Int  |-> numlen)
  **  ((( &( "sum" ) )) # Int  |-> sum)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "outlen" ) )) # Int  |-> outlen)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "lst_size" ) )) # Int  |-> lst_size)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (CharPtrArray2.missing_i lst lst_size i cur rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  ((( &( "numbuf" ) )) # Ptr  |-> numbuf)
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full row_out_v k prefix )
  **  (CharArray.undef_full (row_out_v + (k * sizeof(CHAR) ) ) numlen )
  **  (CharArray.undef_seg row_out_v (k + numlen ) (outlen + 1 ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (all_ascii (decimal_digits_113 (sum)) ) ”
.

Definition odd_count_partial_solve_wit_8_aux := 
forall (rows: (@list (@list Z))) (output_rows: (@list (@list Z))) (output_ptrs: (@list Z)) (payload: (@list Z)) (prefix: (@list Z)) (row_out_v: Z) (out: Z) (data: Z) (tpl: Z) (cur: Z) (ch: Z) (i: Z) (numlen: Z) (sum: Z) (n: Z) (outlen: Z) (k: Z) (t: Z) (lst_size: Z) (lst: Z) (numbuf: Z) (PreH1 : (out <> 0)) (PreH2 : (data <> 0)) (PreH3 : (tpl = (LitMap (template_literal_113)))) (PreH4 : (cur <> 0)) (PreH5 : (row_out_v <> 0)) (PreH6 : (ch = 105)) (PreH7 : (payload = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH8 : (numlen = (Zlength ((decimal_digits_113 (sum)))))) (PreH9 : (n = (Zlength (payload)))) (PreH10 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH11 : ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))))) (PreH12 : (template_fill_state_113 t (decimal_digits_113 (sum)) k prefix )) (PreH13 : (0 <= t)) (PreH14 : (t < template_len_113)) (PreH15 : ((k + numlen ) <= (outlen + 1 ))) (PreH16 : (0 <= i)) (PreH17 : (i < lst_size)) (PreH18 : (odd_count_state_113 rows i output_rows )) (PreH19 : (problem_113_pre_z rows )) (PreH20 : (rows_well_formed_113 rows lst_size )) (PreH21 : ((Zlength (output_rows)) = i)) (PreH22 : ((Zlength (output_ptrs)) = i)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  (CharPtrArray2.missing_i lst lst_size i cur rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (store_string cur payload )
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full row_out_v k prefix )
  **  (CharArray.undef_full (row_out_v + (k * sizeof(CHAR) ) ) numlen )
  **  (CharArray.undef_seg row_out_v (k + numlen ) (outlen + 1 ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ ((Zlength ((decimal_digits_113 (sum)))) = numlen) ” 
  &&  “ (0 <= numlen) ” 
  &&  “ (numlen < INT_MAX) ” 
  &&  “ ((Zlength ((decimal_digits_113 (sum)))) < INT_MAX) ” 
  &&  “ (0 <= (Zlength ((decimal_digits_113 (sum))))) ” 
  &&  “ (all_ascii (decimal_digits_113 (sum)) ) ” 
  &&  “ (0 <= ((string_length (payload)) + 1 )) ” 
  &&  “ (0 <= k) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (cur <> 0) ” 
  &&  “ (row_out_v <> 0) ” 
  &&  “ (ch = 105) ” 
  &&  “ (payload = (row_payload_z_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (numlen = (Zlength ((decimal_digits_113 (sum))))) ” 
  &&  “ (n = (Zlength (payload))) ” 
  &&  “ (outlen = (56 + (4 * (numlen - 1 ) ) )) ” 
  &&  “ ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (template_fill_state_113 t (decimal_digits_113 (sum)) k prefix ) ” 
  &&  “ (0 <= t) ” 
  &&  “ (t < template_len_113) ” 
  &&  “ ((k + numlen ) <= (outlen + 1 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ (rows_well_formed_113 rows lst_size ) ” 
  &&  “ ((Zlength (output_rows)) = i) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ”
  &&  (CharArray.undef_full (row_out_v + (k * sizeof(CHAR) ) ) numlen )
  **  (CharArray.full numbuf numlen (decimal_digits_113 (sum)) )
  **  (CharArray.full cur ((string_length (payload)) + 1 ) (c_string (payload)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  (CharPtrArray2.missing_i lst lst_size i cur rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full row_out_v k prefix )
  **  (CharArray.undef_seg row_out_v (k + numlen ) (outlen + 1 ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
.

Definition odd_count_partial_solve_wit_8 := odd_count_partial_solve_wit_8_pure -> odd_count_partial_solve_wit_8_aux.

Definition odd_count_partial_solve_wit_9 := 
forall (rows: (@list (@list Z))) (numbuf: Z) (lst: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (lst_size: Z) (ch_v: Z) (t_v: Z) (k_v: Z) (prefix: (@list Z)) (outlen: Z) (numlen: Z) (sum: Z) (digits: (@list Z)) (i: Z) (payload: (@list Z)) (row_out_v: Z) (cur: Z) (tpl: Z) (data: Z) (out: Z) (PreH1 : ((Znth t_v (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0) <> 105)) (PreH2 : (t_v < 56)) (PreH3 : (out <> 0)) (PreH4 : (data <> 0)) (PreH5 : (tpl = (LitMap (template_literal_113)))) (PreH6 : (cur <> 0)) (PreH7 : (row_out_v <> 0)) (PreH8 : (payload = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH9 : (digits = (decimal_digits_113 (sum)))) (PreH10 : (numlen = (Zlength (digits)))) (PreH11 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH12 : ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))))) (PreH13 : (template_fill_state_113 t_v digits k_v prefix )) (PreH14 : (0 <= ch_v)) (PreH15 : (ch_v <= 127)) (PreH16 : (0 <= t_v)) (PreH17 : (t_v <= template_len_113)) (PreH18 : (0 <= k_v)) (PreH19 : (k_v <= outlen)) (PreH20 : (0 <= i)) (PreH21 : (i < lst_size)) (PreH22 : (odd_count_state_113 rows i output_rows )) (PreH23 : (problem_113_pre_z rows )) (PreH24 : (rows_well_formed_113 rows lst_size )) (PreH25 : ((Zlength (output_rows)) = i)) (PreH26 : ((Zlength (output_ptrs)) = i)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  (CharPtrArray2.missing_i lst lst_size i cur rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (store_string cur payload )
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.full numbuf numlen digits )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full row_out_v k_v prefix )
  **  (CharArray.undef_seg row_out_v k_v (outlen + 1 ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (0 <= ((string_length (payload)) + 1 )) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (0 <= numlen) ” 
  &&  “ ((Znth t_v (StringToList (template_literal_113) (((StringLength (template_literal_113)) + 1 ))) 0) <> 105) ” 
  &&  “ (t_v < 56) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (cur <> 0) ” 
  &&  “ (row_out_v <> 0) ” 
  &&  “ (payload = (row_payload_z_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (digits = (decimal_digits_113 (sum))) ” 
  &&  “ (numlen = (Zlength (digits))) ” 
  &&  “ (outlen = (56 + (4 * (numlen - 1 ) ) )) ” 
  &&  “ ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (template_fill_state_113 t_v digits k_v prefix ) ” 
  &&  “ (0 <= ch_v) ” 
  &&  “ (ch_v <= 127) ” 
  &&  “ (0 <= t_v) ” 
  &&  “ (t_v <= template_len_113) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= outlen) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ (rows_well_formed_113 rows lst_size ) ” 
  &&  “ ((Zlength (output_rows)) = i) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ”
  &&  (((row_out_v + (k_v * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.full cur ((string_length (payload)) + 1 ) (c_string (payload)) )
  **  (CharArray.undef_missing_i row_out_v k_v k_v (outlen + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  (CharPtrArray2.missing_i lst lst_size i cur rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.full numbuf numlen digits )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full row_out_v k_v prefix )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
.

Definition odd_count_partial_solve_wit_10 := 
forall (rows: (@list (@list Z))) (numbuf: Z) (lst: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (lst_size: Z) (ch_v: Z) (t_v: Z) (k_v: Z) (prefix: (@list Z)) (outlen: Z) (numlen: Z) (sum: Z) (digits: (@list Z)) (i: Z) (payload: (@list Z)) (row_out_v: Z) (cur: Z) (tpl: Z) (data: Z) (out: Z) (PreH1 : (t_v >= 56)) (PreH2 : (out <> 0)) (PreH3 : (data <> 0)) (PreH4 : (tpl = (LitMap (template_literal_113)))) (PreH5 : (cur <> 0)) (PreH6 : (row_out_v <> 0)) (PreH7 : (payload = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH8 : (digits = (decimal_digits_113 (sum)))) (PreH9 : (numlen = (Zlength (digits)))) (PreH10 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH11 : ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))))) (PreH12 : (template_fill_state_113 t_v digits k_v prefix )) (PreH13 : (0 <= ch_v)) (PreH14 : (ch_v <= 127)) (PreH15 : (0 <= t_v)) (PreH16 : (t_v <= template_len_113)) (PreH17 : (0 <= k_v)) (PreH18 : (k_v <= outlen)) (PreH19 : (0 <= i)) (PreH20 : (i < lst_size)) (PreH21 : (odd_count_state_113 rows i output_rows )) (PreH22 : (problem_113_pre_z rows )) (PreH23 : (rows_well_formed_113 rows lst_size )) (PreH24 : ((Zlength (output_rows)) = i)) (PreH25 : ((Zlength (output_ptrs)) = i)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  (CharPtrArray2.missing_i lst lst_size i cur rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (store_string cur payload )
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.full numbuf numlen digits )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full row_out_v k_v prefix )
  **  (CharArray.undef_seg row_out_v k_v (outlen + 1 ) )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (0 <= ((string_length (payload)) + 1 )) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (0 <= numlen) ” 
  &&  “ (t_v >= 56) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (cur <> 0) ” 
  &&  “ (row_out_v <> 0) ” 
  &&  “ (payload = (row_payload_z_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (digits = (decimal_digits_113 (sum))) ” 
  &&  “ (numlen = (Zlength (digits))) ” 
  &&  “ (outlen = (56 + (4 * (numlen - 1 ) ) )) ” 
  &&  “ ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (template_fill_state_113 t_v digits k_v prefix ) ” 
  &&  “ (0 <= ch_v) ” 
  &&  “ (ch_v <= 127) ” 
  &&  “ (0 <= t_v) ” 
  &&  “ (t_v <= template_len_113) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= outlen) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ (rows_well_formed_113 rows lst_size ) ” 
  &&  “ ((Zlength (output_rows)) = i) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ”
  &&  (((row_out_v + (k_v * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.full cur ((string_length (payload)) + 1 ) (c_string (payload)) )
  **  (CharArray.undef_missing_i row_out_v k_v k_v (outlen + 1 ) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  (CharPtrArray2.missing_i lst lst_size i cur rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.full numbuf numlen digits )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (CharArray.full row_out_v k_v prefix )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
.

Definition odd_count_partial_solve_wit_11 := 
forall (rows: (@list (@list Z))) (numbuf: Z) (lst: Z) (output_ptrs: (@list Z)) (output_rows: (@list (@list Z))) (lst_size: Z) (ch_v: Z) (t_v: Z) (k_v: Z) (prefix: (@list Z)) (outlen: Z) (numlen: Z) (sum: Z) (digits: (@list Z)) (i: Z) (payload: (@list Z)) (row_out_v: Z) (cur: Z) (tpl: Z) (data: Z) (out: Z) (PreH1 : (0 <= ((string_length (payload)) + 1 ))) (PreH2 : (0 <= 1)) (PreH3 : (0 <= numlen)) (PreH4 : (t_v >= 56)) (PreH5 : (out <> 0)) (PreH6 : (data <> 0)) (PreH7 : (tpl = (LitMap (template_literal_113)))) (PreH8 : (cur <> 0)) (PreH9 : (row_out_v <> 0)) (PreH10 : (payload = (row_payload_z_113 ((row_at_113 (i) (rows)))))) (PreH11 : (digits = (decimal_digits_113 (sum)))) (PreH12 : (numlen = (Zlength (digits)))) (PreH13 : (outlen = (56 + (4 * (numlen - 1 ) ) ))) (PreH14 : ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows)))))))) (PreH15 : (template_fill_state_113 t_v digits k_v prefix )) (PreH16 : (0 <= ch_v)) (PreH17 : (ch_v <= 127)) (PreH18 : (0 <= t_v)) (PreH19 : (t_v <= template_len_113)) (PreH20 : (0 <= k_v)) (PreH21 : (k_v <= outlen)) (PreH22 : (0 <= i)) (PreH23 : (i < lst_size)) (PreH24 : (odd_count_state_113 rows i output_rows )) (PreH25 : (problem_113_pre_z rows )) (PreH26 : (rows_well_formed_113 rows lst_size )) (PreH27 : ((Zlength (output_rows)) = i)) (PreH28 : ((Zlength (output_ptrs)) = i)) ,
  (CharArray.full row_out_v (k_v + 1 ) (app (prefix) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg row_out_v (k_v + 1 ) (outlen + 1 ) )
  **  (CharArray.full cur ((string_length (payload)) + 1 ) (c_string (payload)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  (CharPtrArray2.missing_i lst lst_size i cur rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (PtrArray.undef_seg data i lst_size )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.full numbuf numlen digits )
  **  (CharArray.full (numbuf + (numlen * sizeof(CHAR) ) ) 1 (cons (0) ((@nil Z))) )
  **  (CharArray.undef_seg numbuf (numlen + 1 ) 32 )
  **  (store_stringLit tpl template_literal_113 )
  **  (GlobalStrings_missing LitMap (cons (template_literal_113) ((@nil string))) )
|--
  “ (0 <= (k_v + 1 )) ” 
  &&  “ (0 <= ((string_length (payload)) + 1 )) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (0 <= numlen) ” 
  &&  “ (t_v >= 56) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data <> 0) ” 
  &&  “ (tpl = (LitMap (template_literal_113))) ” 
  &&  “ (cur <> 0) ” 
  &&  “ (row_out_v <> 0) ” 
  &&  “ (payload = (row_payload_z_113 ((row_at_113 (i) (rows))))) ” 
  &&  “ (digits = (decimal_digits_113 (sum))) ” 
  &&  “ (numlen = (Zlength (digits))) ” 
  &&  “ (outlen = (56 + (4 * (numlen - 1 ) ) )) ” 
  &&  “ ((outlen + 1 ) = (Zlength ((odd_count_row_113 ((row_at_113 (i) (rows))))))) ” 
  &&  “ (template_fill_state_113 t_v digits k_v prefix ) ” 
  &&  “ (0 <= ch_v) ” 
  &&  “ (ch_v <= 127) ” 
  &&  “ (0 <= t_v) ” 
  &&  “ (t_v <= template_len_113) ” 
  &&  “ (0 <= k_v) ” 
  &&  “ (k_v <= outlen) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < lst_size) ” 
  &&  “ (odd_count_state_113 rows i output_rows ) ” 
  &&  “ (problem_113_pre_z rows ) ” 
  &&  “ (rows_well_formed_113 rows lst_size ) ” 
  &&  “ ((Zlength (output_rows)) = i) ” 
  &&  “ ((Zlength (output_ptrs)) = i) ”
  &&  (((data + (i * sizeof(PTR) ) )) # Ptr  |->_)
  **  (PtrArray.undef_seg data (i + 1 ) lst_size )
  **  (CharArray.full row_out_v (k_v + 1 ) (app (prefix) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg row_out_v (k_v + 1 ) (outlen + 1 ) )
  **  (CharArray.full cur ((string_length (payload)) + 1 ) (c_string (payload)) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> lst_size)
  **  (CharPtrArray2.missing_i lst lst_size i cur rows )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> cur)
  **  (PtrArray.seg data 0 i output_ptrs )
  **  (odd_count_rows_heap_113 output_ptrs output_rows )
  **  (CharArray.full numbuf numlen digits )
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
Axiom proof_of_odd_count_entail_wit_8_1 : odd_count_entail_wit_8_1.
Axiom proof_of_odd_count_entail_wit_8_2 : odd_count_entail_wit_8_2.
Axiom proof_of_odd_count_entail_wit_9 : odd_count_entail_wit_9.
Axiom proof_of_odd_count_entail_wit_10 : odd_count_entail_wit_10.
Axiom proof_of_odd_count_entail_wit_11 : odd_count_entail_wit_11.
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
