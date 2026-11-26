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
Require Import p044_change_base.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.

(*----- Function p044_change_base -----*)

Definition p044_change_base_safety_wit_1 := 
forall (base_pre: Z) (x_pre: Z) ,
  “ (0 <= x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (problem_44_pre x_pre base_pre ) ”
  &&  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p044_change_base_safety_wit_2 := 
forall (base_pre: Z) (x_pre: Z) ,
  “ (x_pre = 0) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (problem_44_pre x_pre base_pre ) ”
  &&  ((( &( "out0" ) )) # Ptr  |->_)
  **  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p044_change_base_safety_wit_3 := 
forall (base_pre: Z) (x_pre: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (x_pre = 0) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (problem_44_pre x_pre base_pre ) ”
  &&  (CharArray.undef_full retval 2 )
  **  ((( &( "out0" ) )) # Ptr  |-> retval)
  **  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p044_change_base_safety_wit_4 := 
forall (base_pre: Z) (x_pre: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (x_pre = 0) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (problem_44_pre x_pre base_pre ) ”
  &&  (CharArray.undef_full retval 2 )
  **  ((( &( "out0" ) )) # Ptr  |-> retval)
  **  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
|--
  “ (48 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 48) ”
.

Definition p044_change_base_safety_wit_5 := 
forall (base_pre: Z) (x_pre: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (x_pre = 0) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (problem_44_pre x_pre base_pre ) ”
  &&  (CharArray.undef_seg retval (0 + 1 ) 2 )
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 48)
  **  ((( &( "out0" ) )) # Ptr  |-> retval)
  **  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p044_change_base_safety_wit_6 := 
forall (base_pre: Z) (x_pre: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (x_pre = 0) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (problem_44_pre x_pre base_pre ) ”
  &&  (CharArray.undef_seg retval (0 + 1 ) 2 )
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 48)
  **  ((( &( "out0" ) )) # Ptr  |-> retval)
  **  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p044_change_base_safety_wit_7 := 
forall (base_pre: Z) (x_pre: Z) ,
  “ (x_pre <> 0) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (problem_44_pre x_pre base_pre ) ”
  &&  ((( &( "digits" ) )) # Int  |->_)
  **  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p044_change_base_safety_wit_8 := 
forall (base_pre: Z) (x_pre: Z) ,
  “ (x_pre <> 0) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (problem_44_pre x_pre base_pre ) ”
  &&  ((( &( "total" ) )) # Int  |->_)
  **  ((( &( "t" ) )) # Int  |-> x_pre)
  **  ((( &( "digits" ) )) # Int  |-> 0)
  **  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p044_change_base_safety_wit_9 := 
forall (base_pre: Z) (x_pre: Z) ,
  “ (x_pre <> 0) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (problem_44_pre x_pre base_pre ) ”
  &&  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "total" ) )) # Int  |-> 0)
  **  ((( &( "t" ) )) # Int  |-> x_pre)
  **  ((( &( "digits" ) )) # Int  |-> 0)
  **  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p044_change_base_safety_wit_10 := 
forall (base_pre: Z) (x_pre: Z) ,
  “ (x_pre <> 0) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (problem_44_pre x_pre base_pre ) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> 0)
  **  ((( &( "total" ) )) # Int  |-> 0)
  **  ((( &( "t" ) )) # Int  |-> x_pre)
  **  ((( &( "digits" ) )) # Int  |-> 0)
  **  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p044_change_base_safety_wit_11 := 
forall (base_pre: Z) (x_pre: Z) (digits: Z) (t: Z) (i: Z) (out: Z) (total: Z) ,
  “ (total = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (0 <= t) ” 
  &&  “ (t <= x_pre) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (digits < INT_MAX) ” 
  &&  “ (base_count_state x_pre base_pre t digits ) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "digits" ) )) # Int  |-> digits)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p044_change_base_safety_wit_12 := 
forall (base_pre: Z) (x_pre: Z) (digits: Z) (t: Z) (i: Z) (out: Z) (total: Z) ,
  “ (t > 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (0 <= t) ” 
  &&  “ (t <= x_pre) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (digits < INT_MAX) ” 
  &&  “ (base_count_state x_pre base_pre t digits ) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "digits" ) )) # Int  |-> digits)
|--
  “ ((digits + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (digits + 1 )) ”
.

Definition p044_change_base_safety_wit_13 := 
forall (base_pre: Z) (x_pre: Z) (digits: Z) (t: Z) (i: Z) (out: Z) (total: Z) ,
  “ (t > 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (0 <= t) ” 
  &&  “ (t <= x_pre) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (digits < INT_MAX) ” 
  &&  “ (base_count_state x_pre base_pre t digits ) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "digits" ) )) # Int  |-> digits)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p044_change_base_safety_wit_14 := 
forall (base_pre: Z) (x_pre: Z) (digits: Z) (t: Z) (i: Z) (out: Z) (total: Z) ,
  “ (t > 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (0 <= t) ” 
  &&  “ (t <= x_pre) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (digits < INT_MAX) ” 
  &&  “ (base_count_state x_pre base_pre t digits ) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "digits" ) )) # Int  |-> (digits + 1 ))
|--
  “ ((t <> (INT_MIN)) \/ (base_pre <> (-1))) ” 
  &&  “ (base_pre <> 0) ”
.

Definition p044_change_base_safety_wit_15 := 
forall (base_pre: Z) (x_pre: Z) (total: Z) (out: Z) (i: Z) (t: Z) (digits: Z) ,
  “ (total = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (t = 0) ” 
  &&  “ (1 <= digits) ” 
  &&  “ (digits < INT_MAX) ” 
  &&  “ (digits = (Zlength ((base_digits_pos (x_pre) (base_pre))))) ” 
  &&  “ (base_count_state x_pre base_pre t digits ) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "total" ) )) # Int  |-> digits)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "digits" ) )) # Int  |-> digits)
|--
  “ ((digits + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (digits + 1 )) ”
.

Definition p044_change_base_safety_wit_16 := 
forall (base_pre: Z) (x_pre: Z) (total: Z) (out: Z) (i: Z) (t: Z) (digits: Z) ,
  “ (total = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (t = 0) ” 
  &&  “ (1 <= digits) ” 
  &&  “ (digits < INT_MAX) ” 
  &&  “ (digits = (Zlength ((base_digits_pos (x_pre) (base_pre))))) ” 
  &&  “ (base_count_state x_pre base_pre t digits ) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "total" ) )) # Int  |-> digits)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "digits" ) )) # Int  |-> digits)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p044_change_base_safety_wit_17 := 
forall (base_pre: Z) (x_pre: Z) (total: Z) (out: Z) (i: Z) (t: Z) (digits: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (t = 0) ” 
  &&  “ (1 <= digits) ” 
  &&  “ (digits < INT_MAX) ” 
  &&  “ (digits = (Zlength ((base_digits_pos (x_pre) (base_pre))))) ” 
  &&  “ (base_count_state x_pre base_pre t digits ) ”
  &&  (CharArray.undef_full retval (digits + 1 ) )
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "total" ) )) # Int  |-> digits)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "digits" ) )) # Int  |-> digits)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p044_change_base_safety_wit_18 := 
forall (base_pre: Z) (x_pre: Z) (i: Z) (total: Z) (digits: Z) (out: Z) (t: Z) ,
  “ (i <= total) ” 
  &&  “ (t = 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= x_pre) ” 
  &&  “ (digits = total) ” 
  &&  “ (total = (Zlength ((base_digits_pos (x_pre) (base_pre))))) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (total + 1 )) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full out i (repeat_Z (0) (i)) )
  **  (CharArray.undef_seg out i (total + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p044_change_base_safety_wit_19 := 
forall (base_pre: Z) (x_pre: Z) (i: Z) (total: Z) (digits: Z) (out: Z) (t: Z) ,
  “ (i <= total) ” 
  &&  “ (t = 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= x_pre) ” 
  &&  “ (digits = total) ” 
  &&  “ (total = (Zlength ((base_digits_pos (x_pre) (base_pre))))) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (total + 1 )) ”
  &&  (CharArray.full out (i + 1 ) (app ((repeat_Z (0) (i))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (total + 1 ) )
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p044_change_base_safety_wit_20 := 
forall (base_pre: Z) (x_pre: Z) (out: Z) (out_l: (@list Z)) (digits: Z) (x: Z) (total: Z) (i: Z) (t: Z) ,
  “ (t = 0) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x <= x_pre) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (digits <= total) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (total = (Zlength ((base_digits_pos (x_pre) (base_pre))))) ” 
  &&  “ ((Zlength (out_l)) = total) ” 
  &&  “ (base_fill_full_state x_pre base_pre x digits out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < digits)) -> ((Znth (k) (out_l) (0)) = 0)) ” 
  &&  “ forall (k_2: Z) , (((digits <= k_2) /\ (k_2 < total)) -> ((Znth (k_2) (out_l) (0)) <> 0)) ” 
  &&  “ (out <> 0) ”
  &&  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (total + 1 ) (app (out_l) ((cons (0) (nil)))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p044_change_base_safety_wit_21 := 
forall (base_pre: Z) (x_pre: Z) (out: Z) (out_l: (@list Z)) (digits: Z) (x: Z) (total: Z) (i: Z) (t: Z) ,
  “ (x > 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x <= x_pre) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (digits <= total) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (total = (Zlength ((base_digits_pos (x_pre) (base_pre))))) ” 
  &&  “ ((Zlength (out_l)) = total) ” 
  &&  “ (base_fill_full_state x_pre base_pre x digits out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < digits)) -> ((Znth (k) (out_l) (0)) = 0)) ” 
  &&  “ forall (k_2: Z) , (((digits <= k_2) /\ (k_2 < total)) -> ((Znth (k_2) (out_l) (0)) <> 0)) ” 
  &&  “ (out <> 0) ”
  &&  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (total + 1 ) (app (out_l) ((cons (0) (nil)))) )
|--
  “ ((digits - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (digits - 1 )) ”
.

Definition p044_change_base_safety_wit_22 := 
forall (base_pre: Z) (x_pre: Z) (out: Z) (out_l: (@list Z)) (digits: Z) (x: Z) (total: Z) (i: Z) (t: Z) ,
  “ (x > 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x <= x_pre) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (digits <= total) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (total = (Zlength ((base_digits_pos (x_pre) (base_pre))))) ” 
  &&  “ ((Zlength (out_l)) = total) ” 
  &&  “ (base_fill_full_state x_pre base_pre x digits out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < digits)) -> ((Znth (k) (out_l) (0)) = 0)) ” 
  &&  “ forall (k_2: Z) , (((digits <= k_2) /\ (k_2 < total)) -> ((Znth (k_2) (out_l) (0)) <> 0)) ” 
  &&  “ (out <> 0) ”
  &&  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (total + 1 ) (app (out_l) ((cons (0) (nil)))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p044_change_base_safety_wit_23 := 
forall (base_pre: Z) (x_pre: Z) (out_l: (@list Z)) (t: Z) (i: Z) (total: Z) (x: Z) (digits: Z) (out: Z) ,
  “ (t = 0) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (0 < x) ” 
  &&  “ (x <= x_pre) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (digits < (total + 1 )) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (total = (Zlength ((base_digits_pos (x_pre) (base_pre))))) ” 
  &&  “ ((Zlength (out_l)) = total) ” 
  &&  “ (base_fill_full_state x_pre base_pre x (digits + 1 ) out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (digits + 1 ))) -> ((Znth (k) (out_l) (0)) = 0)) ” 
  &&  “ forall (k_2: Z) , ((((digits + 1 ) <= k_2) /\ (k_2 < total)) -> ((Znth (k_2) (out_l) (0)) <> 0)) ” 
  &&  “ (out <> 0) ”
  &&  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (total + 1 ) (app (out_l) ((cons (0) (nil)))) )
|--
  “ ((48 + (x % ( base_pre ) ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (48 + (x % ( base_pre ) ) )) ”
.

Definition p044_change_base_safety_wit_24 := 
forall (base_pre: Z) (x_pre: Z) (out_l: (@list Z)) (t: Z) (i: Z) (total: Z) (x: Z) (digits: Z) (out: Z) ,
  “ (t = 0) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (0 < x) ” 
  &&  “ (x <= x_pre) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (digits < (total + 1 )) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (total = (Zlength ((base_digits_pos (x_pre) (base_pre))))) ” 
  &&  “ ((Zlength (out_l)) = total) ” 
  &&  “ (base_fill_full_state x_pre base_pre x (digits + 1 ) out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (digits + 1 ))) -> ((Znth (k) (out_l) (0)) = 0)) ” 
  &&  “ forall (k_2: Z) , ((((digits + 1 ) <= k_2) /\ (k_2 < total)) -> ((Znth (k_2) (out_l) (0)) <> 0)) ” 
  &&  “ (out <> 0) ”
  &&  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (total + 1 ) (app (out_l) ((cons (0) (nil)))) )
|--
  “ ((x <> (INT_MIN)) \/ (base_pre <> (-1))) ” 
  &&  “ (base_pre <> 0) ”
.

Definition p044_change_base_safety_wit_25 := 
forall (base_pre: Z) (x_pre: Z) (out_l: (@list Z)) (t: Z) (i: Z) (total: Z) (x: Z) (digits: Z) (out: Z) ,
  “ (t = 0) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (0 < x) ” 
  &&  “ (x <= x_pre) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (digits < (total + 1 )) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (total = (Zlength ((base_digits_pos (x_pre) (base_pre))))) ” 
  &&  “ ((Zlength (out_l)) = total) ” 
  &&  “ (base_fill_full_state x_pre base_pre x (digits + 1 ) out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (digits + 1 ))) -> ((Znth (k) (out_l) (0)) = 0)) ” 
  &&  “ forall (k_2: Z) , ((((digits + 1 ) <= k_2) /\ (k_2 < total)) -> ((Znth (k_2) (out_l) (0)) <> 0)) ” 
  &&  “ (out <> 0) ”
  &&  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (total + 1 ) (app (out_l) ((cons (0) (nil)))) )
|--
  “ (48 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 48) ”
.

Definition p044_change_base_safety_wit_26 := 
forall (base_pre: Z) (x_pre: Z) (out_l: (@list Z)) (t: Z) (i: Z) (total: Z) (x: Z) (digits: Z) (out: Z) ,
  “ (0 <= (total + 1 )) ” 
  &&  “ (t = 0) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (0 < x) ” 
  &&  “ (x <= x_pre) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (digits < (total + 1 )) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (total = (Zlength ((base_digits_pos (x_pre) (base_pre))))) ” 
  &&  “ ((Zlength (out_l)) = total) ” 
  &&  “ (base_fill_full_state x_pre base_pre x (digits + 1 ) out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (digits + 1 ))) -> ((Znth (k) (out_l) (0)) = 0)) ” 
  &&  “ forall (k_2: Z) , ((((digits + 1 ) <= k_2) /\ (k_2 < total)) -> ((Znth (k_2) (out_l) (0)) <> 0)) ” 
  &&  “ (out <> 0) ”
  &&  (CharArray.full out (total + 1 ) (replace_Znth (digits) ((signed_last_nbits ((48 + (x % ( base_pre ) ) )) (8))) ((app (out_l) ((cons (0) (nil)))))) )
  **  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((x <> (INT_MIN)) \/ (base_pre <> (-1))) ” 
  &&  “ (base_pre <> 0) ”
.

Definition p044_change_base_entail_wit_1 := 
forall (base_pre: Z) (x_pre: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (x_pre = 0) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (problem_44_pre x_pre base_pre ) ”
  &&  (CharArray.undef_seg retval (1 + 1 ) 2 )
  **  (((retval + (1 * sizeof(CHAR) ) )) # Char  |-> 0)
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 48)
|--
  “ (x_pre = 0) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < 1)) -> ((Znth (k) ((cons (48) (nil))) (0)) <> 0)) ” 
  &&  “ ((Zlength ((cons (48) (nil)))) = 1) ” 
  &&  “ (problem_44_spec x_pre base_pre (cons (48) (nil)) ) ”
  &&  (CharArray.full retval 2 (app ((cons (48) (nil))) ((cons (0) (nil)))) )
.

Definition p044_change_base_entail_wit_2 := 
forall (base_pre: Z) (x_pre: Z) ,
  “ (x_pre <> 0) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (problem_44_pre x_pre base_pre ) ”
  &&  emp
|--
  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= x_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 < INT_MAX) ” 
  &&  “ (base_count_state x_pre base_pre x_pre 0 ) ”
  &&  emp
.

Definition p044_change_base_entail_wit_3 := 
forall (base_pre: Z) (x_pre: Z) (digits: Z) (t: Z) (i: Z) (out: Z) (total: Z) ,
  “ (t > 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (0 <= t) ” 
  &&  “ (t <= x_pre) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (digits < INT_MAX) ” 
  &&  “ (base_count_state x_pre base_pre t digits ) ”
  &&  emp
|--
  “ (total = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (0 <= (t ÷ base_pre )) ” 
  &&  “ ((t ÷ base_pre ) <= x_pre) ” 
  &&  “ (0 <= (digits + 1 )) ” 
  &&  “ ((digits + 1 ) < INT_MAX) ” 
  &&  “ (base_count_state x_pre base_pre (t ÷ base_pre ) (digits + 1 ) ) ”
  &&  emp
.

Definition p044_change_base_entail_wit_4 := 
forall (base_pre: Z) (x_pre: Z) (digits: Z) (t: Z) (i: Z) (out: Z) (total: Z) ,
  “ (t <= 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (0 <= t) ” 
  &&  “ (t <= x_pre) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (digits < INT_MAX) ” 
  &&  “ (base_count_state x_pre base_pre t digits ) ”
  &&  emp
|--
  “ (total = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (t = 0) ” 
  &&  “ (1 <= digits) ” 
  &&  “ (digits < INT_MAX) ” 
  &&  “ (digits = (Zlength ((base_digits_pos (x_pre) (base_pre))))) ” 
  &&  “ (base_count_state x_pre base_pre t digits ) ”
  &&  emp
.

Definition p044_change_base_entail_wit_5 := 
forall (base_pre: Z) (x_pre: Z) (total: Z) (out: Z) (i: Z) (t: Z) (digits: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (t = 0) ” 
  &&  “ (1 <= digits) ” 
  &&  “ (digits < INT_MAX) ” 
  &&  “ (digits = (Zlength ((base_digits_pos (x_pre) (base_pre))))) ” 
  &&  “ (base_count_state x_pre base_pre t digits ) ”
  &&  (CharArray.undef_full retval (digits + 1 ) )
|--
  “ (t = 0) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= x_pre) ” 
  &&  “ (digits = digits) ” 
  &&  “ (digits = (Zlength ((base_digits_pos (x_pre) (base_pre))))) ” 
  &&  “ (1 <= digits) ” 
  &&  “ (digits < INT_MAX) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (digits + 1 )) ”
  &&  (CharArray.full retval 0 (repeat_Z (0) (0)) )
  **  (CharArray.undef_seg retval 0 (digits + 1 ) )
.

Definition p044_change_base_entail_wit_6 := 
forall (base_pre: Z) (x_pre: Z) (i: Z) (total: Z) (digits: Z) (out: Z) (t: Z) ,
  “ (i <= total) ” 
  &&  “ (t = 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= x_pre) ” 
  &&  “ (digits = total) ” 
  &&  “ (total = (Zlength ((base_digits_pos (x_pre) (base_pre))))) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (total + 1 )) ”
  &&  (CharArray.full out (i + 1 ) (app ((repeat_Z (0) (i))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (total + 1 ) )
|--
  “ (t = 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= x_pre) ” 
  &&  “ (digits = total) ” 
  &&  “ (total = (Zlength ((base_digits_pos (x_pre) (base_pre))))) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= (total + 1 )) ”
  &&  (CharArray.full out (i + 1 ) (repeat_Z (0) ((i + 1 ))) )
  **  (CharArray.undef_seg out (i + 1 ) (total + 1 ) )
.

Definition p044_change_base_entail_wit_7 := 
forall (base_pre: Z) (x_pre: Z) (i: Z) (total: Z) (digits: Z) (out: Z) (t: Z) ,
  “ (i > total) ” 
  &&  “ (t = 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= x_pre) ” 
  &&  “ (digits = total) ” 
  &&  “ (total = (Zlength ((base_digits_pos (x_pre) (base_pre))))) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (total + 1 )) ”
  &&  (CharArray.full out i (repeat_Z (0) (i)) )
  **  (CharArray.undef_seg out i (total + 1 ) )
|--
  EX (out_l: (@list Z)) ,
  “ (t = 0) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= x_pre) ” 
  &&  “ (digits = total) ” 
  &&  “ (total = (Zlength ((base_digits_pos (x_pre) (base_pre))))) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ ((Zlength (out_l)) = total) ” 
  &&  “ (out_l = (repeat_Z (0) (total))) ” 
  &&  “ (base_fill_full_state x_pre base_pre x_pre digits out_l ) ”
  &&  (CharArray.full out (total + 1 ) (app (out_l) ((cons (0) (nil)))) )
.

Definition p044_change_base_entail_wit_8 := 
forall (base_pre: Z) (x_pre: Z) (out_l_2: (@list Z)) (t: Z) (i: Z) (total: Z) (out: Z) (digits: Z) ,
  “ (t = 0) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= x_pre) ” 
  &&  “ (digits = total) ” 
  &&  “ (total = (Zlength ((base_digits_pos (x_pre) (base_pre))))) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ ((Zlength (out_l_2)) = total) ” 
  &&  “ (out_l_2 = (repeat_Z (0) (total))) ” 
  &&  “ (base_fill_full_state x_pre base_pre x_pre digits out_l_2 ) ”
  &&  (CharArray.full out (total + 1 ) (app (out_l_2) ((cons (0) (nil)))) )
|--
  EX (out_l: (@list Z)) ,
  “ (t = 0) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= x_pre) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (digits <= total) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (total = (Zlength ((base_digits_pos (x_pre) (base_pre))))) ” 
  &&  “ ((Zlength (out_l)) = total) ” 
  &&  “ (base_fill_full_state x_pre base_pre x_pre digits out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < digits)) -> ((Znth (k) (out_l) (0)) = 0)) ” 
  &&  “ forall (k_2: Z) , (((digits <= k_2) /\ (k_2 < total)) -> ((Znth (k_2) (out_l) (0)) <> 0)) ” 
  &&  “ (out <> 0) ”
  &&  (CharArray.full out (total + 1 ) (app (out_l) ((cons (0) (nil)))) )
.

Definition p044_change_base_entail_wit_9 := 
forall (base_pre: Z) (x_pre: Z) (out: Z) (out_l_2: (@list Z)) (digits: Z) (x: Z) (total: Z) (i: Z) (t: Z) ,
  “ (x > 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x <= x_pre) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (digits <= total) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (total = (Zlength ((base_digits_pos (x_pre) (base_pre))))) ” 
  &&  “ ((Zlength (out_l_2)) = total) ” 
  &&  “ (base_fill_full_state x_pre base_pre x digits out_l_2 ) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < digits)) -> ((Znth (k_3) (out_l_2) (0)) = 0)) ” 
  &&  “ forall (k_4: Z) , (((digits <= k_4) /\ (k_4 < total)) -> ((Znth (k_4) (out_l_2) (0)) <> 0)) ” 
  &&  “ (out <> 0) ”
  &&  (CharArray.full out (total + 1 ) (app (out_l_2) ((cons (0) (nil)))) )
|--
  EX (out_l: (@list Z)) ,
  “ (t = 0) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (0 < x) ” 
  &&  “ (x <= x_pre) ” 
  &&  “ (0 <= (digits - 1 )) ” 
  &&  “ ((digits - 1 ) < (total + 1 )) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (total = (Zlength ((base_digits_pos (x_pre) (base_pre))))) ” 
  &&  “ ((Zlength (out_l)) = total) ” 
  &&  “ (base_fill_full_state x_pre base_pre x ((digits - 1 ) + 1 ) out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < ((digits - 1 ) + 1 ))) -> ((Znth (k) (out_l) (0)) = 0)) ” 
  &&  “ forall (k_2: Z) , (((((digits - 1 ) + 1 ) <= k_2) /\ (k_2 < total)) -> ((Znth (k_2) (out_l) (0)) <> 0)) ” 
  &&  “ (out <> 0) ”
  &&  (CharArray.full out (total + 1 ) (app (out_l) ((cons (0) (nil)))) )
.

Definition p044_change_base_entail_wit_10 := 
forall (base_pre: Z) (x_pre: Z) (out_l_2: (@list Z)) (t: Z) (i: Z) (total: Z) (x: Z) (digits: Z) (out: Z) ,
  “ (0 <= (total + 1 )) ” 
  &&  “ (t = 0) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (0 < x) ” 
  &&  “ (x <= x_pre) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (digits < (total + 1 )) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (total = (Zlength ((base_digits_pos (x_pre) (base_pre))))) ” 
  &&  “ ((Zlength (out_l_2)) = total) ” 
  &&  “ (base_fill_full_state x_pre base_pre x (digits + 1 ) out_l_2 ) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < (digits + 1 ))) -> ((Znth (k_3) (out_l_2) (0)) = 0)) ” 
  &&  “ forall (k_4: Z) , ((((digits + 1 ) <= k_4) /\ (k_4 < total)) -> ((Znth (k_4) (out_l_2) (0)) <> 0)) ” 
  &&  “ (out <> 0) ”
  &&  (CharArray.full out (total + 1 ) (replace_Znth (digits) ((signed_last_nbits ((48 + (x % ( base_pre ) ) )) (8))) ((app (out_l_2) ((cons (0) (nil)))))) )
|--
  EX (out_l: (@list Z)) ,
  “ (t = 0) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (0 <= (x ÷ base_pre )) ” 
  &&  “ ((x ÷ base_pre ) <= x_pre) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (digits <= total) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (total = (Zlength ((base_digits_pos (x_pre) (base_pre))))) ” 
  &&  “ ((Zlength (out_l)) = total) ” 
  &&  “ (base_fill_full_state x_pre base_pre (x ÷ base_pre ) digits out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < digits)) -> ((Znth (k) (out_l) (0)) = 0)) ” 
  &&  “ forall (k_2: Z) , (((digits <= k_2) /\ (k_2 < total)) -> ((Znth (k_2) (out_l) (0)) <> 0)) ” 
  &&  “ (out <> 0) ”
  &&  (CharArray.full out (total + 1 ) (app (out_l) ((cons (0) (nil)))) )
.

Definition p044_change_base_entail_wit_11 := 
forall (base_pre: Z) (x_pre: Z) (out: Z) (out_l_2: (@list Z)) (digits: Z) (x: Z) (total: Z) (i: Z) (t: Z) ,
  “ (x <= 0) ” 
  &&  “ (t = 0) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x <= x_pre) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (digits <= total) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (total = (Zlength ((base_digits_pos (x_pre) (base_pre))))) ” 
  &&  “ ((Zlength (out_l_2)) = total) ” 
  &&  “ (base_fill_full_state x_pre base_pre x digits out_l_2 ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < digits)) -> ((Znth (k_2) (out_l_2) (0)) = 0)) ” 
  &&  “ forall (k_3: Z) , (((digits <= k_3) /\ (k_3 < total)) -> ((Znth (k_3) (out_l_2) (0)) <> 0)) ” 
  &&  “ (out <> 0) ”
  &&  (CharArray.full out (total + 1 ) (app (out_l_2) ((cons (0) (nil)))) )
|--
  EX (out_l: (@list Z)) ,
  “ (t = 0) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (x = 0) ” 
  &&  “ (digits = 0) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (total = (Zlength ((base_digits_pos (x_pre) (base_pre))))) ” 
  &&  “ ((Zlength (out_l)) = total) ” 
  &&  “ (base_fill_full_state x_pre base_pre x digits out_l ) ” 
  &&  “ (problem_44_spec x_pre base_pre out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < total)) -> ((Znth (k) (out_l) (0)) <> 0)) ”
  &&  (CharArray.full out (total + 1 ) (app (out_l) ((cons (0) (nil)))) )
.

Definition p044_change_base_return_wit_1 := 
forall (base_pre: Z) (x_pre: Z) (out_l_2: (@list Z)) (t: Z) (i: Z) (total: Z) (out: Z) (x: Z) (digits: Z) ,
  “ (t = 0) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (out <> 0) ” 
  &&  “ (x = 0) ” 
  &&  “ (digits = 0) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (total = (Zlength ((base_digits_pos (x_pre) (base_pre))))) ” 
  &&  “ ((Zlength (out_l_2)) = total) ” 
  &&  “ (base_fill_full_state x_pre base_pre x digits out_l_2 ) ” 
  &&  “ (problem_44_spec x_pre base_pre out_l_2 ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < total)) -> ((Znth (k_2) (out_l_2) (0)) <> 0)) ”
  &&  (CharArray.full out (total + 1 ) (app (out_l_2) ((cons (0) (nil)))) )
|--
  EX (out_l: (@list Z))  (len: Z) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (out_l) (0)) <> 0)) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (out_l)) = len) ” 
  &&  “ (problem_44_spec x_pre base_pre out_l ) ”
  &&  (CharArray.full out (len + 1 ) (app (out_l) ((cons (0) (nil)))) )
.

Definition p044_change_base_return_wit_2 := 
forall (base_pre: Z) (x_pre: Z) (out0: Z) ,
  “ (x_pre = 0) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < 1)) -> ((Znth (k_2) ((cons (48) (nil))) (0)) <> 0)) ” 
  &&  “ ((Zlength ((cons (48) (nil)))) = 1) ” 
  &&  “ (problem_44_spec x_pre base_pre (cons (48) (nil)) ) ”
  &&  (CharArray.full out0 2 (app ((cons (48) (nil))) ((cons (0) (nil)))) )
|--
  EX (out_l: (@list Z))  (len: Z) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (out_l) (0)) <> 0)) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (out_l)) = len) ” 
  &&  “ (problem_44_spec x_pre base_pre out_l ) ”
  &&  (CharArray.full out0 (len + 1 ) (app (out_l) ((cons (0) (nil)))) )
.

Definition p044_change_base_partial_solve_wit_1_pure := 
forall (base_pre: Z) (x_pre: Z) ,
  “ (x_pre = 0) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (problem_44_pre x_pre base_pre ) ”
  &&  ((( &( "out0" ) )) # Ptr  |->_)
  **  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
|--
  “ (2 > 0) ”
.

Definition p044_change_base_partial_solve_wit_1_aux := 
forall (base_pre: Z) (x_pre: Z) ,
  “ (x_pre = 0) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (problem_44_pre x_pre base_pre ) ”
  &&  emp
|--
  “ (2 > 0) ” 
  &&  “ (x_pre = 0) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (problem_44_pre x_pre base_pre ) ”
  &&  emp
.

Definition p044_change_base_partial_solve_wit_1 := p044_change_base_partial_solve_wit_1_pure -> p044_change_base_partial_solve_wit_1_aux.

Definition p044_change_base_partial_solve_wit_2 := 
forall (base_pre: Z) (x_pre: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (x_pre = 0) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (problem_44_pre x_pre base_pre ) ”
  &&  (CharArray.undef_full retval 2 )
|--
  “ (retval <> 0) ” 
  &&  “ (x_pre = 0) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (problem_44_pre x_pre base_pre ) ”
  &&  (((retval + (0 * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i retval 0 0 2 )
.

Definition p044_change_base_partial_solve_wit_3 := 
forall (base_pre: Z) (x_pre: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (x_pre = 0) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (problem_44_pre x_pre base_pre ) ”
  &&  (CharArray.undef_seg retval (0 + 1 ) 2 )
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 48)
|--
  “ (retval <> 0) ” 
  &&  “ (x_pre = 0) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (problem_44_pre x_pre base_pre ) ”
  &&  (((retval + (1 * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i retval 1 (0 + 1 ) 2 )
  **  (((retval + (0 * sizeof(CHAR) ) )) # Char  |-> 48)
.

Definition p044_change_base_partial_solve_wit_4_pure := 
forall (base_pre: Z) (x_pre: Z) (total: Z) (out: Z) (i: Z) (t: Z) (digits: Z) ,
  “ (total = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (t = 0) ” 
  &&  “ (1 <= digits) ” 
  &&  “ (digits < INT_MAX) ” 
  &&  “ (digits = (Zlength ((base_digits_pos (x_pre) (base_pre))))) ” 
  &&  “ (base_count_state x_pre base_pre t digits ) ”
  &&  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "total" ) )) # Int  |-> digits)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "digits" ) )) # Int  |-> digits)
|--
  “ ((digits + 1 ) > 0) ”
.

Definition p044_change_base_partial_solve_wit_4_aux := 
forall (base_pre: Z) (x_pre: Z) (total: Z) (out: Z) (i: Z) (t: Z) (digits: Z) ,
  “ (total = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (t = 0) ” 
  &&  “ (1 <= digits) ” 
  &&  “ (digits < INT_MAX) ” 
  &&  “ (digits = (Zlength ((base_digits_pos (x_pre) (base_pre))))) ” 
  &&  “ (base_count_state x_pre base_pre t digits ) ”
  &&  emp
|--
  “ ((digits + 1 ) > 0) ” 
  &&  “ (total = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (t = 0) ” 
  &&  “ (1 <= digits) ” 
  &&  “ (digits < INT_MAX) ” 
  &&  “ (digits = (Zlength ((base_digits_pos (x_pre) (base_pre))))) ” 
  &&  “ (base_count_state x_pre base_pre t digits ) ”
  &&  emp
.

Definition p044_change_base_partial_solve_wit_4 := p044_change_base_partial_solve_wit_4_pure -> p044_change_base_partial_solve_wit_4_aux.

Definition p044_change_base_partial_solve_wit_5 := 
forall (base_pre: Z) (x_pre: Z) (i: Z) (total: Z) (digits: Z) (out: Z) (t: Z) ,
  “ (i <= total) ” 
  &&  “ (t = 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= x_pre) ” 
  &&  “ (digits = total) ” 
  &&  “ (total = (Zlength ((base_digits_pos (x_pre) (base_pre))))) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (total + 1 )) ”
  &&  (CharArray.full out i (repeat_Z (0) (i)) )
  **  (CharArray.undef_seg out i (total + 1 ) )
|--
  “ (i <= total) ” 
  &&  “ (t = 0) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre <= x_pre) ” 
  &&  “ (digits = total) ” 
  &&  “ (total = (Zlength ((base_digits_pos (x_pre) (base_pre))))) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (total + 1 )) ”
  &&  (((out + (i * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out i i (total + 1 ) )
  **  (CharArray.full out i (repeat_Z (0) (i)) )
.

Definition p044_change_base_partial_solve_wit_6 := 
forall (base_pre: Z) (x_pre: Z) (out_l: (@list Z)) (t: Z) (i: Z) (total: Z) (x: Z) (digits: Z) (out: Z) ,
  “ (t = 0) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (0 < x) ” 
  &&  “ (x <= x_pre) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (digits < (total + 1 )) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (total = (Zlength ((base_digits_pos (x_pre) (base_pre))))) ” 
  &&  “ ((Zlength (out_l)) = total) ” 
  &&  “ (base_fill_full_state x_pre base_pre x (digits + 1 ) out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (digits + 1 ))) -> ((Znth (k) (out_l) (0)) = 0)) ” 
  &&  “ forall (k_2: Z) , ((((digits + 1 ) <= k_2) /\ (k_2 < total)) -> ((Znth (k_2) (out_l) (0)) <> 0)) ” 
  &&  “ (out <> 0) ”
  &&  (CharArray.full out (total + 1 ) (app (out_l) ((cons (0) (nil)))) )
|--
  “ (0 <= (total + 1 )) ” 
  &&  “ (t = 0) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (0 < x) ” 
  &&  “ (x <= x_pre) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (digits < (total + 1 )) ” 
  &&  “ (1 <= total) ” 
  &&  “ (total < INT_MAX) ” 
  &&  “ (total = (Zlength ((base_digits_pos (x_pre) (base_pre))))) ” 
  &&  “ ((Zlength (out_l)) = total) ” 
  &&  “ (base_fill_full_state x_pre base_pre x (digits + 1 ) out_l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (digits + 1 ))) -> ((Znth (k) (out_l) (0)) = 0)) ” 
  &&  “ forall (k_2: Z) , ((((digits + 1 ) <= k_2) /\ (k_2 < total)) -> ((Znth (k_2) (out_l) (0)) <> 0)) ” 
  &&  “ (out <> 0) ”
  &&  (((out + (digits * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.missing_i out digits 0 (total + 1 ) (app (out_l) ((cons (0) (nil)))) )
.

Module Type VC_Correct.

Include char_array_Strategy_Correct.

Axiom proof_of_p044_change_base_safety_wit_1 : p044_change_base_safety_wit_1.
Axiom proof_of_p044_change_base_safety_wit_2 : p044_change_base_safety_wit_2.
Axiom proof_of_p044_change_base_safety_wit_3 : p044_change_base_safety_wit_3.
Axiom proof_of_p044_change_base_safety_wit_4 : p044_change_base_safety_wit_4.
Axiom proof_of_p044_change_base_safety_wit_5 : p044_change_base_safety_wit_5.
Axiom proof_of_p044_change_base_safety_wit_6 : p044_change_base_safety_wit_6.
Axiom proof_of_p044_change_base_safety_wit_7 : p044_change_base_safety_wit_7.
Axiom proof_of_p044_change_base_safety_wit_8 : p044_change_base_safety_wit_8.
Axiom proof_of_p044_change_base_safety_wit_9 : p044_change_base_safety_wit_9.
Axiom proof_of_p044_change_base_safety_wit_10 : p044_change_base_safety_wit_10.
Axiom proof_of_p044_change_base_safety_wit_11 : p044_change_base_safety_wit_11.
Axiom proof_of_p044_change_base_safety_wit_12 : p044_change_base_safety_wit_12.
Axiom proof_of_p044_change_base_safety_wit_13 : p044_change_base_safety_wit_13.
Axiom proof_of_p044_change_base_safety_wit_14 : p044_change_base_safety_wit_14.
Axiom proof_of_p044_change_base_safety_wit_15 : p044_change_base_safety_wit_15.
Axiom proof_of_p044_change_base_safety_wit_16 : p044_change_base_safety_wit_16.
Axiom proof_of_p044_change_base_safety_wit_17 : p044_change_base_safety_wit_17.
Axiom proof_of_p044_change_base_safety_wit_18 : p044_change_base_safety_wit_18.
Axiom proof_of_p044_change_base_safety_wit_19 : p044_change_base_safety_wit_19.
Axiom proof_of_p044_change_base_safety_wit_20 : p044_change_base_safety_wit_20.
Axiom proof_of_p044_change_base_safety_wit_21 : p044_change_base_safety_wit_21.
Axiom proof_of_p044_change_base_safety_wit_22 : p044_change_base_safety_wit_22.
Axiom proof_of_p044_change_base_safety_wit_23 : p044_change_base_safety_wit_23.
Axiom proof_of_p044_change_base_safety_wit_24 : p044_change_base_safety_wit_24.
Axiom proof_of_p044_change_base_safety_wit_25 : p044_change_base_safety_wit_25.
Axiom proof_of_p044_change_base_safety_wit_26 : p044_change_base_safety_wit_26.
Axiom proof_of_p044_change_base_entail_wit_1 : p044_change_base_entail_wit_1.
Axiom proof_of_p044_change_base_entail_wit_2 : p044_change_base_entail_wit_2.
Axiom proof_of_p044_change_base_entail_wit_3 : p044_change_base_entail_wit_3.
Axiom proof_of_p044_change_base_entail_wit_4 : p044_change_base_entail_wit_4.
Axiom proof_of_p044_change_base_entail_wit_5 : p044_change_base_entail_wit_5.
Axiom proof_of_p044_change_base_entail_wit_6 : p044_change_base_entail_wit_6.
Axiom proof_of_p044_change_base_entail_wit_7 : p044_change_base_entail_wit_7.
Axiom proof_of_p044_change_base_entail_wit_8 : p044_change_base_entail_wit_8.
Axiom proof_of_p044_change_base_entail_wit_9 : p044_change_base_entail_wit_9.
Axiom proof_of_p044_change_base_entail_wit_10 : p044_change_base_entail_wit_10.
Axiom proof_of_p044_change_base_entail_wit_11 : p044_change_base_entail_wit_11.
Axiom proof_of_p044_change_base_return_wit_1 : p044_change_base_return_wit_1.
Axiom proof_of_p044_change_base_return_wit_2 : p044_change_base_return_wit_2.
Axiom proof_of_p044_change_base_partial_solve_wit_1_pure : p044_change_base_partial_solve_wit_1_pure.
Axiom proof_of_p044_change_base_partial_solve_wit_1 : p044_change_base_partial_solve_wit_1.
Axiom proof_of_p044_change_base_partial_solve_wit_2 : p044_change_base_partial_solve_wit_2.
Axiom proof_of_p044_change_base_partial_solve_wit_3 : p044_change_base_partial_solve_wit_3.
Axiom proof_of_p044_change_base_partial_solve_wit_4_pure : p044_change_base_partial_solve_wit_4_pure.
Axiom proof_of_p044_change_base_partial_solve_wit_4 : p044_change_base_partial_solve_wit_4.
Axiom proof_of_p044_change_base_partial_solve_wit_5 : p044_change_base_partial_solve_wit_5.
Axiom proof_of_p044_change_base_partial_solve_wit_6 : p044_change_base_partial_solve_wit_6.

End VC_Correct.
