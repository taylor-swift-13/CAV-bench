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
Require Import string_bridge.
Require Import p044_change_base.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.

(*----- Function p044_change_base -----*)

Definition p044_change_base_safety_wit_1 := 
forall (base_pre: Z) (x_pre: Z) (PreH1 : (0 <= x_pre)) (PreH2 : (x_pre < INT_MAX)) (PreH3 : (2 <= base_pre)) (PreH4 : (base_pre < 10)) (PreH5 : (problem_44_pre x_pre base_pre )) ,
  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "base" ) )) # Int  |-> base_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p044_change_base_safety_wit_2 := 
forall (base_pre: Z) (x_pre: Z) (PreH1 : (x_pre = 0)) (PreH2 : (0 <= x_pre)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : (2 <= base_pre)) (PreH5 : (base_pre < 10)) (PreH6 : (problem_44_pre x_pre base_pre )) ,
  ((( &( "out0" ) )) # Ptr  |->_)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "base" ) )) # Int  |-> base_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p044_change_base_safety_wit_3 := 
forall (base_pre: Z) (x_pre: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (x_pre = 0)) (PreH3 : (0 <= x_pre)) (PreH4 : (x_pre < INT_MAX)) (PreH5 : (2 <= base_pre)) (PreH6 : (base_pre < 10)) (PreH7 : (problem_44_pre x_pre base_pre )) ,
  (CharArray.undef_full retval 2 )
  **  ((( &( "out0" ) )) # Ptr  |-> retval)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "base" ) )) # Int  |-> base_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p044_change_base_safety_wit_4 := 
forall (base_pre: Z) (x_pre: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (x_pre = 0)) (PreH3 : (0 <= x_pre)) (PreH4 : (x_pre < INT_MAX)) (PreH5 : (2 <= base_pre)) (PreH6 : (base_pre < 10)) (PreH7 : (problem_44_pre x_pre base_pre )) ,
  (CharArray.undef_full retval 2 )
  **  ((( &( "out0" ) )) # Ptr  |-> retval)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "base" ) )) # Int  |-> base_pre)
|--
  “ (48 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 48) ”
.

Definition p044_change_base_safety_wit_5 := 
forall (base_pre: Z) (x_pre: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (x_pre = 0)) (PreH3 : (0 <= x_pre)) (PreH4 : (x_pre < INT_MAX)) (PreH5 : (2 <= base_pre)) (PreH6 : (base_pre < 10)) (PreH7 : (problem_44_pre x_pre base_pre )) ,
  (((retval + (0 * sizeof(CHAR)))) # Char  |-> 48)
  **  (CharArray.undef_seg retval 1 2 )
  **  ((( &( "out0" ) )) # Ptr  |-> retval)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "base" ) )) # Int  |-> base_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p044_change_base_safety_wit_6 := 
forall (base_pre: Z) (x_pre: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (x_pre = 0)) (PreH3 : (0 <= x_pre)) (PreH4 : (x_pre < INT_MAX)) (PreH5 : (2 <= base_pre)) (PreH6 : (base_pre < 10)) (PreH7 : (problem_44_pre x_pre base_pre )) ,
  (((retval + (0 * sizeof(CHAR)))) # Char  |-> 48)
  **  (CharArray.undef_seg retval 1 2 )
  **  ((( &( "out0" ) )) # Ptr  |-> retval)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "base" ) )) # Int  |-> base_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p044_change_base_safety_wit_7 := 
forall (base_pre: Z) (x_pre: Z) (PreH1 : (x_pre <> 0)) (PreH2 : (0 <= x_pre)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : (2 <= base_pre)) (PreH5 : (base_pre < 10)) (PreH6 : (problem_44_pre x_pre base_pre )) ,
  ((( &( "digits" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "base" ) )) # Int  |-> base_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p044_change_base_safety_wit_8 := 
forall (base_pre: Z) (x_pre: Z) (PreH1 : (x_pre <> 0)) (PreH2 : (0 <= x_pre)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : (2 <= base_pre)) (PreH5 : (base_pre < 10)) (PreH6 : (problem_44_pre x_pre base_pre )) ,
  ((( &( "total" ) )) # Int  |->_)
  **  ((( &( "t" ) )) # Int  |-> x_pre)
  **  ((( &( "digits" ) )) # Int  |-> 0)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "base" ) )) # Int  |-> base_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p044_change_base_safety_wit_9 := 
forall (base_pre: Z) (x_pre: Z) (PreH1 : (x_pre <> 0)) (PreH2 : (0 <= x_pre)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : (2 <= base_pre)) (PreH5 : (base_pre < 10)) (PreH6 : (problem_44_pre x_pre base_pre )) ,
  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "total" ) )) # Int  |-> 0)
  **  ((( &( "t" ) )) # Int  |-> x_pre)
  **  ((( &( "digits" ) )) # Int  |-> 0)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "base" ) )) # Int  |-> base_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p044_change_base_safety_wit_10 := 
forall (base_pre: Z) (x_pre: Z) (PreH1 : (x_pre <> 0)) (PreH2 : (0 <= x_pre)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : (2 <= base_pre)) (PreH5 : (base_pre < 10)) (PreH6 : (problem_44_pre x_pre base_pre )) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> 0)
  **  ((( &( "total" ) )) # Int  |-> 0)
  **  ((( &( "t" ) )) # Int  |-> x_pre)
  **  ((( &( "digits" ) )) # Int  |-> 0)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "base" ) )) # Int  |-> base_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p044_change_base_safety_wit_11 := 
forall (base_pre: Z) (x_pre: Z) (i: Z) (out: Z) (total: Z) (digits: Z) (t: Z) (PreH1 : (0 < x_pre)) (PreH2 : (x_pre < INT_MAX)) (PreH3 : (2 <= base_pre)) (PreH4 : (base_pre < 10)) (PreH5 : (0 <= t)) (PreH6 : (0 <= digits)) (PreH7 : (digits < INT_MAX)) (PreH8 : (total = 0)) (PreH9 : (out = 0)) (PreH10 : (i = 0)) (PreH11 : (base_count_state x_pre base_pre t digits )) ,
  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p044_change_base_safety_wit_12 := 
forall (base_pre: Z) (x_pre: Z) (i: Z) (out: Z) (total: Z) (digits: Z) (t: Z) (PreH1 : (t > 0)) (PreH2 : (0 < x_pre)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : (2 <= base_pre)) (PreH5 : (base_pre < 10)) (PreH6 : (0 <= t)) (PreH7 : (0 <= digits)) (PreH8 : (digits < INT_MAX)) (PreH9 : (total = 0)) (PreH10 : (out = 0)) (PreH11 : (i = 0)) (PreH12 : (base_count_state x_pre base_pre t digits )) ,
  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((digits + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (digits + 1 )) ”
.

Definition p044_change_base_safety_wit_13 := 
forall (base_pre: Z) (x_pre: Z) (i: Z) (out: Z) (total: Z) (digits: Z) (t: Z) (PreH1 : (t > 0)) (PreH2 : (0 < x_pre)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : (2 <= base_pre)) (PreH5 : (base_pre < 10)) (PreH6 : (0 <= t)) (PreH7 : (0 <= digits)) (PreH8 : (digits < INT_MAX)) (PreH9 : (total = 0)) (PreH10 : (out = 0)) (PreH11 : (i = 0)) (PreH12 : (base_count_state x_pre base_pre t digits )) ,
  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p044_change_base_safety_wit_14 := 
forall (base_pre: Z) (x_pre: Z) (i: Z) (out: Z) (total: Z) (digits: Z) (t: Z) (PreH1 : (t > 0)) (PreH2 : (0 < x_pre)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : (2 <= base_pre)) (PreH5 : (base_pre < 10)) (PreH6 : (0 <= t)) (PreH7 : (0 <= digits)) (PreH8 : (digits < INT_MAX)) (PreH9 : (total = 0)) (PreH10 : (out = 0)) (PreH11 : (i = 0)) (PreH12 : (base_count_state x_pre base_pre t digits )) ,
  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "digits" ) )) # Int  |-> (digits + 1 ))
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((t <> (INT_MIN)) \/ (base_pre <> (-1))) ” 
  &&  “ (base_pre <> 0) ”
.

Definition p044_change_base_safety_wit_15 := 
forall (base_pre: Z) (x_pre: Z) (i: Z) (out: Z) (total: Z) (digits: Z) (t: Z) (PreH1 : (t <= 0)) (PreH2 : (0 < x_pre)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : (2 <= base_pre)) (PreH5 : (base_pre < 10)) (PreH6 : (0 <= t)) (PreH7 : (0 <= digits)) (PreH8 : (digits < INT_MAX)) (PreH9 : (total = 0)) (PreH10 : (out = 0)) (PreH11 : (i = 0)) (PreH12 : (base_count_state x_pre base_pre t digits )) ,
  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "total" ) )) # Int  |-> digits)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((digits + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (digits + 1 )) ”
.

Definition p044_change_base_safety_wit_16 := 
forall (base_pre: Z) (x_pre: Z) (i: Z) (out: Z) (total: Z) (digits: Z) (t: Z) (PreH1 : (t <= 0)) (PreH2 : (0 < x_pre)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : (2 <= base_pre)) (PreH5 : (base_pre < 10)) (PreH6 : (0 <= t)) (PreH7 : (0 <= digits)) (PreH8 : (digits < INT_MAX)) (PreH9 : (total = 0)) (PreH10 : (out = 0)) (PreH11 : (i = 0)) (PreH12 : (base_count_state x_pre base_pre t digits )) ,
  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "total" ) )) # Int  |-> digits)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p044_change_base_safety_wit_17 := 
forall (base_pre: Z) (x_pre: Z) (i: Z) (out: Z) (total: Z) (digits: Z) (t: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (t <= 0)) (PreH3 : (0 < x_pre)) (PreH4 : (x_pre < INT_MAX)) (PreH5 : (2 <= base_pre)) (PreH6 : (base_pre < 10)) (PreH7 : (0 <= t)) (PreH8 : (0 <= digits)) (PreH9 : (digits < INT_MAX)) (PreH10 : (total = 0)) (PreH11 : (out = 0)) (PreH12 : (i = 0)) (PreH13 : (base_count_state x_pre base_pre t digits )) ,
  (CharArray.undef_full retval (digits + 1 ) )
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "total" ) )) # Int  |-> digits)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p044_change_base_safety_wit_18 := 
forall (base_pre: Z) (x_pre: Z) (out: Z) (i: Z) (digits: Z) (total: Z) (t: Z) (PreH1 : (i <= total)) (PreH2 : (x_pre > 0)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : (2 <= base_pre)) (PreH5 : (base_pre < 10)) (PreH6 : (t = 0)) (PreH7 : (total = (Zlength ((base_digits (x_pre) (base_pre)))))) (PreH8 : (digits = total)) (PreH9 : (0 <= i)) (PreH10 : (i <= (total + 1 ))) ,
  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i (repeat_Z (0) (i)) )
  **  (CharArray.undef_seg out i (total + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p044_change_base_safety_wit_19 := 
(
forall (base_pre: Z) (x_pre: Z) (out: Z) (i: Z) (digits: Z) (total: Z) (t: Z) (PreH1 : (i <= total)) (PreH2 : (x_pre > 0)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : (2 <= base_pre)) (PreH5 : (base_pre < 10)) (PreH6 : (t = 0)) (PreH7 : (total = (Zlength ((base_digits (x_pre) (base_pre)))))) (PreH8 : (digits = total)) (PreH9 : (0 <= i)) (PreH10 : (i <= (total + 1 ))) ,
  (CharArray.full out (i + 1 ) (app ((repeat_Z (0) (i))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (total + 1 ) )
  **  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
) \/
(
forall (base_pre: Z) (x_pre: Z) (out: Z) (i: Z) (digits: Z) (total: Z) (t: Z) (PreH1 : (i <= total)) (PreH2 : (x_pre > 0)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : (2 <= base_pre)) (PreH5 : (base_pre < 10)) (PreH6 : (t = 0)) (PreH7 : (total = (Zlength ((base_digits (x_pre) (base_pre)))))) (PreH8 : (digits = total)) (PreH9 : (0 <= i)) (PreH10 : (i <= (total + 1 ))) ,
  (CharArray.full out (i + 1 ) (app ((repeat_Z (0) (i))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (total + 1 ) )
  **  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
).

Definition p044_change_base_safety_wit_19_split_goal_1 := 
forall (base_pre: Z) (x_pre: Z) (out: Z) (i: Z) (digits: Z) (total: Z) (t: Z) (PreH1 : (i <= total)) (PreH2 : (x_pre > 0)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : (2 <= base_pre)) (PreH5 : (base_pre < 10)) (PreH6 : (t = 0)) (PreH7 : (total = (Zlength ((base_digits (x_pre) (base_pre)))))) (PreH8 : (digits = total)) (PreH9 : (0 <= i)) (PreH10 : (i <= (total + 1 ))) ,
  (CharArray.full out (i + 1 ) (app ((repeat_Z (0) (i))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (total + 1 ) )
  **  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((i + 1 ) <= INT_MAX) ”
.

Definition p044_change_base_safety_wit_19_split_goal_2 := 
forall (base_pre: Z) (x_pre: Z) (out: Z) (i: Z) (digits: Z) (total: Z) (t: Z) (PreH1 : (i <= total)) (PreH2 : (x_pre > 0)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : (2 <= base_pre)) (PreH5 : (base_pre < 10)) (PreH6 : (t = 0)) (PreH7 : (total = (Zlength ((base_digits (x_pre) (base_pre)))))) (PreH8 : (digits = total)) (PreH9 : (0 <= i)) (PreH10 : (i <= (total + 1 ))) ,
  (CharArray.full out (i + 1 ) (app ((repeat_Z (0) (i))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (total + 1 ) )
  **  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p044_change_base_safety_wit_20 := 
forall (base_pre: Z) (x_pre: Z) (out: Z) (out_l: (@list Z)) (x: Z) (digits: Z) (total: Z) (i: Z) (t: Z) (PreH1 : (x_pre > 0)) (PreH2 : (x_pre < INT_MAX)) (PreH3 : (2 <= base_pre)) (PreH4 : (base_pre < 10)) (PreH5 : (t = 0)) (PreH6 : (i = (total + 1 ))) (PreH7 : (total = (Zlength ((base_digits (x_pre) (base_pre)))))) (PreH8 : (0 <= digits)) (PreH9 : (digits <= total)) (PreH10 : (0 <= x)) (PreH11 : ((Zlength (out_l)) = total)) (PreH12 : (base_fill_full_state x_pre base_pre x digits out_l )) ,
  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (total + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p044_change_base_safety_wit_21 := 
forall (base_pre: Z) (x_pre: Z) (out: Z) (out_l: (@list Z)) (x: Z) (digits: Z) (total: Z) (i: Z) (t: Z) (PreH1 : (x > 0)) (PreH2 : (x_pre > 0)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : (2 <= base_pre)) (PreH5 : (base_pre < 10)) (PreH6 : (t = 0)) (PreH7 : (i = (total + 1 ))) (PreH8 : (total = (Zlength ((base_digits (x_pre) (base_pre)))))) (PreH9 : (0 <= digits)) (PreH10 : (digits <= total)) (PreH11 : (0 <= x)) (PreH12 : ((Zlength (out_l)) = total)) (PreH13 : (base_fill_full_state x_pre base_pre x digits out_l )) ,
  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (total + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
|--
  “ ((digits - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (digits - 1 )) ”
.

Definition p044_change_base_safety_wit_22 := 
forall (base_pre: Z) (x_pre: Z) (out: Z) (out_l: (@list Z)) (x: Z) (digits: Z) (total: Z) (i: Z) (t: Z) (PreH1 : (x > 0)) (PreH2 : (x_pre > 0)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : (2 <= base_pre)) (PreH5 : (base_pre < 10)) (PreH6 : (t = 0)) (PreH7 : (i = (total + 1 ))) (PreH8 : (total = (Zlength ((base_digits (x_pre) (base_pre)))))) (PreH9 : (0 <= digits)) (PreH10 : (digits <= total)) (PreH11 : (0 <= x)) (PreH12 : ((Zlength (out_l)) = total)) (PreH13 : (base_fill_full_state x_pre base_pre x digits out_l )) ,
  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (total + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p044_change_base_safety_wit_23 := 
(
forall (base_pre: Z) (x_pre: Z) (out_l: (@list Z)) (t: Z) (i: Z) (total: Z) (digits: Z) (x: Z) (out: Z) (PreH1 : (x_pre > 0)) (PreH2 : (x_pre < INT_MAX)) (PreH3 : (2 <= base_pre)) (PreH4 : (base_pre < 10)) (PreH5 : (t = 0)) (PreH6 : (i = (total + 1 ))) (PreH7 : (total = (Zlength ((base_digits (x_pre) (base_pre)))))) (PreH8 : (0 <= digits)) (PreH9 : (digits < total)) (PreH10 : (0 < x)) (PreH11 : ((Zlength (out_l)) = total)) (PreH12 : (base_fill_full_state x_pre base_pre x (digits + 1 ) out_l )) ,
  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (total + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
|--
  “ ((48 + (x % ( base_pre ) ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (48 + (x % ( base_pre ) ) )) ”
) \/
(
forall (base_pre: Z) (x_pre: Z) (out_l: (@list Z)) (t: Z) (i: Z) (total: Z) (digits: Z) (x: Z) (out: Z) (PreH1 : (x_pre > 0)) (PreH2 : (x_pre < INT_MAX)) (PreH3 : (2 <= base_pre)) (PreH4 : (base_pre < 10)) (PreH5 : (t = 0)) (PreH6 : (i = (total + 1 ))) (PreH7 : (total = (Zlength ((base_digits (x_pre) (base_pre)))))) (PreH8 : (0 <= digits)) (PreH9 : (digits < total)) (PreH10 : (0 < x)) (PreH11 : ((Zlength (out_l)) = total)) (PreH12 : (base_fill_full_state x_pre base_pre x (digits + 1 ) out_l )) ,
  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (total + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
|--
  “ ((48 + (x % ( base_pre ) ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (48 + (x % ( base_pre ) ) )) ”
).

Definition p044_change_base_safety_wit_23_split_goal_1 := 
forall (base_pre: Z) (x_pre: Z) (out_l: (@list Z)) (t: Z) (i: Z) (total: Z) (digits: Z) (x: Z) (out: Z) (PreH1 : (x_pre > 0)) (PreH2 : (x_pre < INT_MAX)) (PreH3 : (2 <= base_pre)) (PreH4 : (base_pre < 10)) (PreH5 : (t = 0)) (PreH6 : (i = (total + 1 ))) (PreH7 : (total = (Zlength ((base_digits (x_pre) (base_pre)))))) (PreH8 : (0 <= digits)) (PreH9 : (digits < total)) (PreH10 : (0 < x)) (PreH11 : ((Zlength (out_l)) = total)) (PreH12 : (base_fill_full_state x_pre base_pre x (digits + 1 ) out_l )) ,
  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (total + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
|--
  “ ((48 + (x % ( base_pre ) ) ) <= INT_MAX) ”
.

Definition p044_change_base_safety_wit_23_split_goal_2 := 
forall (base_pre: Z) (x_pre: Z) (out_l: (@list Z)) (t: Z) (i: Z) (total: Z) (digits: Z) (x: Z) (out: Z) (PreH1 : (x_pre > 0)) (PreH2 : (x_pre < INT_MAX)) (PreH3 : (2 <= base_pre)) (PreH4 : (base_pre < 10)) (PreH5 : (t = 0)) (PreH6 : (i = (total + 1 ))) (PreH7 : (total = (Zlength ((base_digits (x_pre) (base_pre)))))) (PreH8 : (0 <= digits)) (PreH9 : (digits < total)) (PreH10 : (0 < x)) (PreH11 : ((Zlength (out_l)) = total)) (PreH12 : (base_fill_full_state x_pre base_pre x (digits + 1 ) out_l )) ,
  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (total + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
|--
  “ ((INT_MIN) <= (48 + (x % ( base_pre ) ) )) ”
.

Definition p044_change_base_safety_wit_24 := 
forall (base_pre: Z) (x_pre: Z) (out_l: (@list Z)) (t: Z) (i: Z) (total: Z) (digits: Z) (x: Z) (out: Z) (PreH1 : (x_pre > 0)) (PreH2 : (x_pre < INT_MAX)) (PreH3 : (2 <= base_pre)) (PreH4 : (base_pre < 10)) (PreH5 : (t = 0)) (PreH6 : (i = (total + 1 ))) (PreH7 : (total = (Zlength ((base_digits (x_pre) (base_pre)))))) (PreH8 : (0 <= digits)) (PreH9 : (digits < total)) (PreH10 : (0 < x)) (PreH11 : ((Zlength (out_l)) = total)) (PreH12 : (base_fill_full_state x_pre base_pre x (digits + 1 ) out_l )) ,
  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (total + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
|--
  “ ((x <> (INT_MIN)) \/ (base_pre <> (-1))) ” 
  &&  “ (base_pre <> 0) ”
.

Definition p044_change_base_safety_wit_25 := 
forall (base_pre: Z) (x_pre: Z) (out_l: (@list Z)) (t: Z) (i: Z) (total: Z) (digits: Z) (x: Z) (out: Z) (PreH1 : (x_pre > 0)) (PreH2 : (x_pre < INT_MAX)) (PreH3 : (2 <= base_pre)) (PreH4 : (base_pre < 10)) (PreH5 : (t = 0)) (PreH6 : (i = (total + 1 ))) (PreH7 : (total = (Zlength ((base_digits (x_pre) (base_pre)))))) (PreH8 : (0 <= digits)) (PreH9 : (digits < total)) (PreH10 : (0 < x)) (PreH11 : ((Zlength (out_l)) = total)) (PreH12 : (base_fill_full_state x_pre base_pre x (digits + 1 ) out_l )) ,
  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (total + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
|--
  “ (48 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 48) ”
.

Definition p044_change_base_safety_wit_26 := 
forall (base_pre: Z) (x_pre: Z) (out_l: (@list Z)) (t: Z) (i: Z) (total: Z) (digits: Z) (x: Z) (out: Z) (PreH1 : (0 <= (total + 1 ))) (PreH2 : (x_pre > 0)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : (2 <= base_pre)) (PreH5 : (base_pre < 10)) (PreH6 : (t = 0)) (PreH7 : (i = (total + 1 ))) (PreH8 : (total = (Zlength ((base_digits (x_pre) (base_pre)))))) (PreH9 : (0 <= digits)) (PreH10 : (digits < total)) (PreH11 : (0 < x)) (PreH12 : ((Zlength (out_l)) = total)) (PreH13 : (base_fill_full_state x_pre base_pre x (digits + 1 ) out_l )) ,
  (CharArray.full out (total + 1 ) (replace_Znth (digits) ((signed_last_nbits ((48 + (x % ( base_pre ) ) )) (8))) ((app (out_l) ((cons (0) ((@nil Z))))))) )
  **  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((x <> (INT_MIN)) \/ (base_pre <> (-1))) ” 
  &&  “ (base_pre <> 0) ”
.

Definition p044_change_base_entail_wit_1 := 
(
forall (base_pre: Z) (x_pre: Z) (PreH1 : (x_pre <> 0)) (PreH2 : (0 <= x_pre)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : (2 <= base_pre)) (PreH5 : (base_pre < 10)) (PreH6 : (problem_44_pre x_pre base_pre )) ,
  TT && emp 
|--
  “ (0 < x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 < INT_MAX) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (base_count_state x_pre base_pre x_pre 0 ) ”
  &&  emp
) \/
(
forall (base_pre: Z) (x_pre: Z) (PreH1 : (x_pre <> 0)) (PreH2 : (0 <= x_pre)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : (2 <= base_pre)) (PreH5 : (base_pre < 10)) (PreH6 : (problem_44_pre x_pre base_pre )) ,
  TT && emp 
|--
  “ (base_count_state x_pre base_pre x_pre 0 ) ”
  &&  emp
).

Definition p044_change_base_entail_wit_1_split_goal_1 := 
forall (base_pre: Z) (x_pre: Z) (PreH1 : (x_pre <> 0)) (PreH2 : (0 <= x_pre)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : (2 <= base_pre)) (PreH5 : (base_pre < 10)) (PreH6 : (problem_44_pre x_pre base_pre )) ,
  (base_count_state x_pre base_pre x_pre 0 )
.

Definition p044_change_base_entail_wit_2 := 
(
forall (base_pre: Z) (x_pre: Z) (i: Z) (out: Z) (total: Z) (digits: Z) (t: Z) (PreH1 : (t > 0)) (PreH2 : (0 < x_pre)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : (2 <= base_pre)) (PreH5 : (base_pre < 10)) (PreH6 : (0 <= t)) (PreH7 : (0 <= digits)) (PreH8 : (digits < INT_MAX)) (PreH9 : (total = 0)) (PreH10 : (out = 0)) (PreH11 : (i = 0)) (PreH12 : (base_count_state x_pre base_pre t digits )) ,
  TT && emp 
|--
  “ (0 < x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (0 <= (t ÷ base_pre )) ” 
  &&  “ (0 <= (digits + 1 )) ” 
  &&  “ ((digits + 1 ) < INT_MAX) ” 
  &&  “ (total = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (base_count_state x_pre base_pre (t ÷ base_pre ) (digits + 1 ) ) ”
  &&  emp
) \/
(
forall (base_pre: Z) (x_pre: Z) (i: Z) (out: Z) (total: Z) (digits: Z) (t: Z) (PreH1 : (t > 0)) (PreH2 : (0 < x_pre)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : (2 <= base_pre)) (PreH5 : (base_pre < 10)) (PreH6 : (0 <= t)) (PreH7 : (0 <= digits)) (PreH8 : (digits < INT_MAX)) (PreH9 : (total = 0)) (PreH10 : (out = 0)) (PreH11 : (i = 0)) (PreH12 : (base_count_state x_pre base_pre t digits )) ,
  TT && emp 
|--
  “ (base_count_state x_pre base_pre (t ÷ base_pre ) (digits + 1 ) ) ” 
  &&  “ ((digits + 1 ) < INT_MAX) ” 
  &&  “ (0 <= (t ÷ base_pre )) ”
  &&  emp
).

Definition p044_change_base_entail_wit_2_split_goal_1 := 
forall (base_pre: Z) (x_pre: Z) (i: Z) (out: Z) (total: Z) (digits: Z) (t: Z) (PreH1 : (t > 0)) (PreH2 : (0 < x_pre)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : (2 <= base_pre)) (PreH5 : (base_pre < 10)) (PreH6 : (0 <= t)) (PreH7 : (0 <= digits)) (PreH8 : (digits < INT_MAX)) (PreH9 : (total = 0)) (PreH10 : (out = 0)) (PreH11 : (i = 0)) (PreH12 : (base_count_state x_pre base_pre t digits )) ,
  (base_count_state x_pre base_pre (t ÷ base_pre ) (digits + 1 ) )
.

Definition p044_change_base_entail_wit_2_split_goal_2 := 
forall (base_pre: Z) (x_pre: Z) (i: Z) (out: Z) (total: Z) (digits: Z) (t: Z) (PreH1 : (t > 0)) (PreH2 : (0 < x_pre)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : (2 <= base_pre)) (PreH5 : (base_pre < 10)) (PreH6 : (0 <= t)) (PreH7 : (0 <= digits)) (PreH8 : (digits < INT_MAX)) (PreH9 : (total = 0)) (PreH10 : (out = 0)) (PreH11 : (i = 0)) (PreH12 : (base_count_state x_pre base_pre t digits )) ,
  ((digits + 1 ) < INT_MAX)
.

Definition p044_change_base_entail_wit_2_split_goal_3 := 
forall (base_pre: Z) (x_pre: Z) (i: Z) (out: Z) (total: Z) (digits: Z) (t: Z) (PreH1 : (t > 0)) (PreH2 : (0 < x_pre)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : (2 <= base_pre)) (PreH5 : (base_pre < 10)) (PreH6 : (0 <= t)) (PreH7 : (0 <= digits)) (PreH8 : (digits < INT_MAX)) (PreH9 : (total = 0)) (PreH10 : (out = 0)) (PreH11 : (i = 0)) (PreH12 : (base_count_state x_pre base_pre t digits )) ,
  (0 <= (t ÷ base_pre ))
.

Definition p044_change_base_entail_wit_3 := 
(
forall (base_pre: Z) (x_pre: Z) (i: Z) (out: Z) (total: Z) (digits: Z) (t: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (t <= 0)) (PreH3 : (0 < x_pre)) (PreH4 : (x_pre < INT_MAX)) (PreH5 : (2 <= base_pre)) (PreH6 : (base_pre < 10)) (PreH7 : (0 <= t)) (PreH8 : (0 <= digits)) (PreH9 : (digits < INT_MAX)) (PreH10 : (total = 0)) (PreH11 : (out = 0)) (PreH12 : (i = 0)) (PreH13 : (base_count_state x_pre base_pre t digits )) ,
  (CharArray.undef_full retval (digits + 1 ) )
|--
  “ (x_pre > 0) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (t = 0) ” 
  &&  “ (digits = (Zlength ((base_digits (x_pre) (base_pre))))) ” 
  &&  “ (digits = digits) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (digits + 1 )) ”
  &&  (CharArray.full retval 0 (repeat_Z (0) (0)) )
  **  (CharArray.undef_seg retval 0 (digits + 1 ) )
) \/
(
forall (base_pre: Z) (x_pre: Z) (i: Z) (out: Z) (total: Z) (digits: Z) (t: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (t <= 0)) (PreH3 : (0 < x_pre)) (PreH4 : (x_pre < INT_MAX)) (PreH5 : (2 <= base_pre)) (PreH6 : (base_pre < 10)) (PreH7 : (0 <= t)) (PreH8 : (0 <= digits)) (PreH9 : (digits < INT_MAX)) (PreH10 : (total = 0)) (PreH11 : (out = 0)) (PreH12 : (i = 0)) (PreH13 : (base_count_state x_pre base_pre t digits )) ,
  TT && emp 
|--
  “ (digits = (Zlength ((base_digits (x_pre) (base_pre))))) ” 
  &&  “ ((repeat_Z (0) (0)) = (@nil Z)) ”
  &&  emp
).

Definition p044_change_base_entail_wit_3_split_goal_1 := 
forall (base_pre: Z) (x_pre: Z) (i: Z) (out: Z) (total: Z) (digits: Z) (t: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (t <= 0)) (PreH3 : (0 < x_pre)) (PreH4 : (x_pre < INT_MAX)) (PreH5 : (2 <= base_pre)) (PreH6 : (base_pre < 10)) (PreH7 : (0 <= t)) (PreH8 : (0 <= digits)) (PreH9 : (digits < INT_MAX)) (PreH10 : (total = 0)) (PreH11 : (out = 0)) (PreH12 : (i = 0)) (PreH13 : (base_count_state x_pre base_pre t digits )) ,
  (digits = (Zlength ((base_digits (x_pre) (base_pre)))))
.

Definition p044_change_base_entail_wit_3_split_goal_2 := 
forall (base_pre: Z) (x_pre: Z) (i: Z) (out: Z) (total: Z) (digits: Z) (t: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (t <= 0)) (PreH3 : (0 < x_pre)) (PreH4 : (x_pre < INT_MAX)) (PreH5 : (2 <= base_pre)) (PreH6 : (base_pre < 10)) (PreH7 : (0 <= t)) (PreH8 : (0 <= digits)) (PreH9 : (digits < INT_MAX)) (PreH10 : (total = 0)) (PreH11 : (out = 0)) (PreH12 : (i = 0)) (PreH13 : (base_count_state x_pre base_pre t digits )) ,
  ((repeat_Z (0) (0)) = (@nil Z))
.

Definition p044_change_base_entail_wit_4 := 
(
forall (base_pre: Z) (x_pre: Z) (out: Z) (i: Z) (digits: Z) (total: Z) (t: Z) (PreH1 : (i <= total)) (PreH2 : (x_pre > 0)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : (2 <= base_pre)) (PreH5 : (base_pre < 10)) (PreH6 : (t = 0)) (PreH7 : (total = (Zlength ((base_digits (x_pre) (base_pre)))))) (PreH8 : (digits = total)) (PreH9 : (0 <= i)) (PreH10 : (i <= (total + 1 ))) ,
  (CharArray.full out (i + 1 ) (app ((repeat_Z (0) (i))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg out (i + 1 ) (total + 1 ) )
|--
  “ (x_pre > 0) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = (Zlength ((base_digits (x_pre) (base_pre))))) ” 
  &&  “ (digits = total) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= (total + 1 )) ”
  &&  (CharArray.full out (i + 1 ) (repeat_Z (0) ((i + 1 ))) )
  **  (CharArray.undef_seg out (i + 1 ) (total + 1 ) )
) \/
(
forall (base_pre: Z) (x_pre: Z) (i: Z) (digits: Z) (total: Z) (t: Z) (PreH1 : (i <= total)) (PreH2 : (x_pre > 0)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : (2 <= base_pre)) (PreH5 : (base_pre < 10)) (PreH6 : (t = 0)) (PreH7 : (total = (Zlength ((base_digits (x_pre) (base_pre)))))) (PreH8 : (digits = total)) (PreH9 : (0 <= i)) (PreH10 : (i <= (total + 1 ))) ,
  TT && emp 
|--
  “ ((app ((repeat_Z (0) (i))) ((cons (0) ((@nil Z))))) = (repeat_Z (0) ((i + 1 )))) ”
  &&  emp
).

Definition p044_change_base_entail_wit_4_split_goal_1 := 
forall (base_pre: Z) (x_pre: Z) (i: Z) (digits: Z) (total: Z) (t: Z) (PreH1 : (i <= total)) (PreH2 : (x_pre > 0)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : (2 <= base_pre)) (PreH5 : (base_pre < 10)) (PreH6 : (t = 0)) (PreH7 : (total = (Zlength ((base_digits (x_pre) (base_pre)))))) (PreH8 : (digits = total)) (PreH9 : (0 <= i)) (PreH10 : (i <= (total + 1 ))) ,
  ((app ((repeat_Z (0) (i))) ((cons (0) ((@nil Z))))) = (repeat_Z (0) ((i + 1 ))))
.

Definition p044_change_base_entail_wit_5 := 
(
forall (base_pre: Z) (x_pre: Z) (out: Z) (i: Z) (digits: Z) (total: Z) (t: Z) (PreH1 : (i > total)) (PreH2 : (x_pre > 0)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : (2 <= base_pre)) (PreH5 : (base_pre < 10)) (PreH6 : (t = 0)) (PreH7 : (total = (Zlength ((base_digits (x_pre) (base_pre)))))) (PreH8 : (digits = total)) (PreH9 : (0 <= i)) (PreH10 : (i <= (total + 1 ))) ,
  (CharArray.full out i (repeat_Z (0) (i)) )
  **  (CharArray.undef_seg out i (total + 1 ) )
|--
  EX (out_l: (@list Z)) ,
  “ (x_pre > 0) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (t = 0) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (total = (Zlength ((base_digits (x_pre) (base_pre))))) ” 
  &&  “ (digits = total) ” 
  &&  “ ((Zlength (out_l)) = total) ” 
  &&  “ (base_fill_full_state x_pre base_pre x_pre digits out_l ) ”
  &&  (CharArray.full out (total + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (base_pre: Z) (x_pre: Z) (out: Z) (i: Z) (digits: Z) (total: Z) (t: Z) (PreH1 : (i > total)) (PreH2 : (x_pre > 0)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : (2 <= base_pre)) (PreH5 : (base_pre < 10)) (PreH6 : (t = 0)) (PreH7 : (total = (Zlength ((base_digits (x_pre) (base_pre)))))) (PreH8 : (digits = total)) (PreH9 : (0 <= i)) (PreH10 : (i <= (total + 1 ))) ,
  (CharArray.full out i (repeat_Z (0) (i)) )
|--
  EX (out_l: (@list Z)) ,
  “ (x_pre > 0) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (t = 0) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (total = (Zlength ((base_digits (x_pre) (base_pre))))) ” 
  &&  “ (digits = total) ” 
  &&  “ ((Zlength (out_l)) = total) ” 
  &&  “ (base_fill_full_state x_pre base_pre x_pre digits out_l ) ”
  &&  (CharArray.full out (total + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
).

Definition p044_change_base_entail_wit_6 := 
(
forall (base_pre: Z) (x_pre: Z) (out_l_2: (@list Z)) (t: Z) (i: Z) (total: Z) (digits: Z) (out: Z) (PreH1 : (x_pre > 0)) (PreH2 : (x_pre < INT_MAX)) (PreH3 : (2 <= base_pre)) (PreH4 : (base_pre < 10)) (PreH5 : (t = 0)) (PreH6 : (i = (total + 1 ))) (PreH7 : (total = (Zlength ((base_digits (x_pre) (base_pre)))))) (PreH8 : (digits = total)) (PreH9 : ((Zlength (out_l_2)) = total)) (PreH10 : (base_fill_full_state x_pre base_pre x_pre digits out_l_2 )) ,
  (CharArray.full out (total + 1 ) (app (out_l_2) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z)) ,
  “ (x_pre > 0) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (t = 0) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (total = (Zlength ((base_digits (x_pre) (base_pre))))) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (digits <= total) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ ((Zlength (out_l)) = total) ” 
  &&  “ (base_fill_full_state x_pre base_pre x_pre digits out_l ) ”
  &&  (CharArray.full out (total + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (base_pre: Z) (x_pre: Z) (out_l_2: (@list Z)) (t: Z) (i: Z) (total: Z) (digits: Z) (PreH1 : (x_pre > 0)) (PreH2 : (x_pre < INT_MAX)) (PreH3 : (2 <= base_pre)) (PreH4 : (base_pre < 10)) (PreH5 : (t = 0)) (PreH6 : (i = (total + 1 ))) (PreH7 : (total = (Zlength ((base_digits (x_pre) (base_pre)))))) (PreH8 : (digits = total)) (PreH9 : ((Zlength (out_l_2)) = total)) (PreH10 : (base_fill_full_state x_pre base_pre x_pre digits out_l_2 )) ,
  TT && emp 
|--
  EX (out_l: (@list Z)) ,
  “ ((app (out_l_2) ((cons (0) ((@nil Z))))) = (app (out_l) ((cons (0) ((@nil Z)))))) ” 
  &&  “ (0 <= (Zlength (out_l_2))) ” 
  &&  “ ((Zlength (out_l_2)) <= (Zlength ((base_digits (x_pre) (base_pre))))) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ ((Zlength (out_l)) = (Zlength ((base_digits (x_pre) (base_pre))))) ” 
  &&  “ (base_fill_full_state x_pre base_pre x_pre (Zlength (out_l_2)) out_l ) ”
  &&  emp
).

Definition p044_change_base_entail_wit_7 := 
(
forall (base_pre: Z) (x_pre: Z) (out: Z) (out_l_2: (@list Z)) (x: Z) (digits: Z) (total: Z) (i: Z) (t: Z) (PreH1 : (x > 0)) (PreH2 : (x_pre > 0)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : (2 <= base_pre)) (PreH5 : (base_pre < 10)) (PreH6 : (t = 0)) (PreH7 : (i = (total + 1 ))) (PreH8 : (total = (Zlength ((base_digits (x_pre) (base_pre)))))) (PreH9 : (0 <= digits)) (PreH10 : (digits <= total)) (PreH11 : (0 <= x)) (PreH12 : ((Zlength (out_l_2)) = total)) (PreH13 : (base_fill_full_state x_pre base_pre x digits out_l_2 )) ,
  (CharArray.full out (total + 1 ) (app (out_l_2) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z)) ,
  “ (x_pre > 0) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (t = 0) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (total = (Zlength ((base_digits (x_pre) (base_pre))))) ” 
  &&  “ (0 <= (digits - 1 )) ” 
  &&  “ ((digits - 1 ) < total) ” 
  &&  “ (0 < x) ” 
  &&  “ ((Zlength (out_l)) = total) ” 
  &&  “ (base_fill_full_state x_pre base_pre x ((digits - 1 ) + 1 ) out_l ) ”
  &&  (CharArray.full out (total + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (base_pre: Z) (x_pre: Z) (out_l_2: (@list Z)) (x: Z) (digits: Z) (total: Z) (i: Z) (t: Z) (PreH1 : (x > 0)) (PreH2 : (x_pre > 0)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : (2 <= base_pre)) (PreH5 : (base_pre < 10)) (PreH6 : (t = 0)) (PreH7 : (i = (total + 1 ))) (PreH8 : (total = (Zlength ((base_digits (x_pre) (base_pre)))))) (PreH9 : (0 <= digits)) (PreH10 : (digits <= total)) (PreH11 : (0 <= x)) (PreH12 : ((Zlength (out_l_2)) = total)) (PreH13 : (base_fill_full_state x_pre base_pre x digits out_l_2 )) ,
  TT && emp 
|--
  EX (out_l: (@list Z)) ,
  “ ((app (out_l_2) ((cons (0) ((@nil Z))))) = (app (out_l) ((cons (0) ((@nil Z)))))) ” 
  &&  “ (0 <= (digits - 1 )) ” 
  &&  “ ((digits - 1 ) < (Zlength ((base_digits (x_pre) (base_pre))))) ” 
  &&  “ (0 < x) ” 
  &&  “ ((Zlength (out_l)) = (Zlength ((base_digits (x_pre) (base_pre))))) ” 
  &&  “ (base_fill_full_state x_pre base_pre x ((digits - 1 ) + 1 ) out_l ) ”
  &&  emp
).

Definition p044_change_base_entail_wit_8 := 
(
forall (base_pre: Z) (x_pre: Z) (out_l_2: (@list Z)) (t: Z) (i: Z) (total: Z) (digits: Z) (x: Z) (out: Z) (PreH1 : (0 <= (total + 1 ))) (PreH2 : (x_pre > 0)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : (2 <= base_pre)) (PreH5 : (base_pre < 10)) (PreH6 : (t = 0)) (PreH7 : (i = (total + 1 ))) (PreH8 : (total = (Zlength ((base_digits (x_pre) (base_pre)))))) (PreH9 : (0 <= digits)) (PreH10 : (digits < total)) (PreH11 : (0 < x)) (PreH12 : ((Zlength (out_l_2)) = total)) (PreH13 : (base_fill_full_state x_pre base_pre x (digits + 1 ) out_l_2 )) ,
  (CharArray.full out (total + 1 ) (replace_Znth (digits) ((signed_last_nbits ((48 + (x % ( base_pre ) ) )) (8))) ((app (out_l_2) ((cons (0) ((@nil Z))))))) )
|--
  EX (out_l: (@list Z)) ,
  “ (x_pre > 0) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (t = 0) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (total = (Zlength ((base_digits (x_pre) (base_pre))))) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (digits <= total) ” 
  &&  “ (0 <= (x ÷ base_pre )) ” 
  &&  “ ((Zlength (out_l)) = total) ” 
  &&  “ (base_fill_full_state x_pre base_pre (x ÷ base_pre ) digits out_l ) ”
  &&  (CharArray.full out (total + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (base_pre: Z) (x_pre: Z) (out_l_2: (@list Z)) (t: Z) (i: Z) (total: Z) (digits: Z) (x: Z) (PreH1 : (0 <= (total + 1 ))) (PreH2 : (x_pre > 0)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : (2 <= base_pre)) (PreH5 : (base_pre < 10)) (PreH6 : (t = 0)) (PreH7 : (i = (total + 1 ))) (PreH8 : (total = (Zlength ((base_digits (x_pre) (base_pre)))))) (PreH9 : (0 <= digits)) (PreH10 : (digits < total)) (PreH11 : (0 < x)) (PreH12 : ((Zlength (out_l_2)) = total)) (PreH13 : (base_fill_full_state x_pre base_pre x (digits + 1 ) out_l_2 )) ,
  TT && emp 
|--
  EX (out_l: (@list Z)) ,
  “ ((replace_Znth (digits) ((signed_last_nbits ((48 + (x % ( base_pre ) ) )) (8))) ((app (out_l_2) ((cons (0) ((@nil Z))))))) = (app (out_l) ((cons (0) ((@nil Z)))))) ” 
  &&  “ (digits <= (Zlength ((base_digits (x_pre) (base_pre))))) ” 
  &&  “ (0 <= (x ÷ base_pre )) ” 
  &&  “ ((Zlength (out_l)) = (Zlength ((base_digits (x_pre) (base_pre))))) ” 
  &&  “ (base_fill_full_state x_pre base_pre (x ÷ base_pre ) digits out_l ) ”
  &&  emp
).

Definition p044_change_base_return_wit_1 := 
(
forall (base_pre: Z) (x_pre: Z) (out: Z) (out_l_2: (@list Z)) (x: Z) (digits: Z) (total: Z) (i: Z) (t: Z) (PreH1 : (x <= 0)) (PreH2 : (x_pre > 0)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : (2 <= base_pre)) (PreH5 : (base_pre < 10)) (PreH6 : (t = 0)) (PreH7 : (i = (total + 1 ))) (PreH8 : (total = (Zlength ((base_digits (x_pre) (base_pre)))))) (PreH9 : (0 <= digits)) (PreH10 : (digits <= total)) (PreH11 : (0 <= x)) (PreH12 : ((Zlength (out_l_2)) = total)) (PreH13 : (base_fill_full_state x_pre base_pre x digits out_l_2 )) ,
  (CharArray.full out (total + 1 ) (app (out_l_2) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z))  (len: Z) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (out_l) (0)) <> 0)) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (out_l)) = len) ” 
  &&  “ (problem_44_spec x_pre base_pre out_l ) ”
  &&  (CharArray.full out (len + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (base_pre: Z) (x_pre: Z) (out: Z) (out_l_2: (@list Z)) (x: Z) (digits: Z) (total: Z) (i: Z) (t: Z) (PreH1 : (0 <= (total + 1 ))) (PreH2 : (x <= 0)) (PreH3 : (x_pre > 0)) (PreH4 : (x_pre < INT_MAX)) (PreH5 : (2 <= base_pre)) (PreH6 : (base_pre < 10)) (PreH7 : (t = 0)) (PreH8 : (i = (total + 1 ))) (PreH9 : (total = (Zlength ((base_digits (x_pre) (base_pre)))))) (PreH10 : (0 <= digits)) (PreH11 : (digits <= total)) (PreH12 : (0 <= x)) (PreH13 : ((Zlength (out_l_2)) = total)) (PreH14 : (base_fill_full_state x_pre base_pre x digits out_l_2 )) ,
  (CharArray.full out (total + 1 ) (app (out_l_2) ((cons (0) ((@nil Z))))) )
|--
  EX (out_l: (@list Z)) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (out_l)))) -> ((Znth (k) (out_l) (0)) <> 0)) ” 
  &&  “ (1 <= (Zlength (out_l))) ” 
  &&  “ ((Zlength (out_l)) < INT_MAX) ” 
  &&  “ (problem_44_spec x_pre base_pre out_l ) ”
  &&  (CharArray.full out ((Zlength (out_l)) + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
).

Definition p044_change_base_return_wit_2 := 
(
forall (base_pre: Z) (x_pre: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (x_pre = 0)) (PreH3 : (0 <= x_pre)) (PreH4 : (x_pre < INT_MAX)) (PreH5 : (2 <= base_pre)) (PreH6 : (base_pre < 10)) (PreH7 : (problem_44_pre x_pre base_pre )) ,
  (CharArray.undef_seg retval (1 + 1 ) 2 )
  **  (((retval + (1 * sizeof(CHAR)))) # Char  |-> 0)
  **  (((retval + (0 * sizeof(CHAR)))) # Char  |-> 48)
|--
  EX (out_l: (@list Z))  (len: Z) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (out_l) (0)) <> 0)) ” 
  &&  “ (1 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (out_l)) = len) ” 
  &&  “ (problem_44_spec x_pre base_pre out_l ) ”
  &&  (CharArray.full retval (len + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (base_pre: Z) (x_pre: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (x_pre = 0)) (PreH3 : (0 <= x_pre)) (PreH4 : (x_pre < INT_MAX)) (PreH5 : (2 <= base_pre)) (PreH6 : (base_pre < 10)) (PreH7 : (problem_44_pre x_pre base_pre )) ,
  (((retval + (1 * sizeof(CHAR)))) # Char  |-> 0)
  **  (((retval + (0 * sizeof(CHAR)))) # Char  |-> 48)
|--
  EX (out_l: (@list Z)) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < (Zlength (out_l)))) -> ((Znth (k) (out_l) (0)) <> 0)) ” 
  &&  “ (1 <= (Zlength (out_l))) ” 
  &&  “ ((Zlength (out_l)) < INT_MAX) ” 
  &&  “ (problem_44_spec x_pre base_pre out_l ) ”
  &&  (CharArray.full retval ((Zlength (out_l)) + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
).

Definition p044_change_base_partial_solve_wit_1_pure := 
forall (base_pre: Z) (x_pre: Z) (PreH1 : (x_pre = 0)) (PreH2 : (0 <= x_pre)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : (2 <= base_pre)) (PreH5 : (base_pre < 10)) (PreH6 : (problem_44_pre x_pre base_pre )) ,
  ((( &( "out0" ) )) # Ptr  |->_)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "base" ) )) # Int  |-> base_pre)
|--
  “ (2 > 0) ”
.

Definition p044_change_base_partial_solve_wit_1_aux := 
forall (base_pre: Z) (x_pre: Z) (PreH1 : (x_pre = 0)) (PreH2 : (0 <= x_pre)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : (2 <= base_pre)) (PreH5 : (base_pre < 10)) (PreH6 : (problem_44_pre x_pre base_pre )) ,
  TT && emp 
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
forall (base_pre: Z) (x_pre: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (x_pre = 0)) (PreH3 : (0 <= x_pre)) (PreH4 : (x_pre < INT_MAX)) (PreH5 : (2 <= base_pre)) (PreH6 : (base_pre < 10)) (PreH7 : (problem_44_pre x_pre base_pre )) ,
  (CharArray.undef_full retval 2 )
|--
  “ (retval <> 0) ” 
  &&  “ (x_pre = 0) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (problem_44_pre x_pre base_pre ) ”
  &&  (((retval + (0 * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_seg retval 1 2 )
.

Definition p044_change_base_partial_solve_wit_3 := 
forall (base_pre: Z) (x_pre: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (x_pre = 0)) (PreH3 : (0 <= x_pre)) (PreH4 : (x_pre < INT_MAX)) (PreH5 : (2 <= base_pre)) (PreH6 : (base_pre < 10)) (PreH7 : (problem_44_pre x_pre base_pre )) ,
  (((retval + (0 * sizeof(CHAR)))) # Char  |-> 48)
  **  (CharArray.undef_seg retval 1 2 )
|--
  “ (retval <> 0) ” 
  &&  “ (x_pre = 0) ” 
  &&  “ (0 <= x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (problem_44_pre x_pre base_pre ) ”
  &&  (((retval + (1 * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i retval 1 1 2 )
  **  (((retval + (0 * sizeof(CHAR)))) # Char  |-> 48)
.

Definition p044_change_base_partial_solve_wit_4_pure := 
forall (base_pre: Z) (x_pre: Z) (i: Z) (out: Z) (total: Z) (digits: Z) (t: Z) (PreH1 : (t <= 0)) (PreH2 : (0 < x_pre)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : (2 <= base_pre)) (PreH5 : (base_pre < 10)) (PreH6 : (0 <= t)) (PreH7 : (0 <= digits)) (PreH8 : (digits < INT_MAX)) (PreH9 : (total = 0)) (PreH10 : (out = 0)) (PreH11 : (i = 0)) (PreH12 : (base_count_state x_pre base_pre t digits )) ,
  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "base" ) )) # Int  |-> base_pre)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "digits" ) )) # Int  |-> digits)
  **  ((( &( "total" ) )) # Int  |-> digits)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((digits + 1 ) > 0) ”
.

Definition p044_change_base_partial_solve_wit_4_aux := 
forall (base_pre: Z) (x_pre: Z) (i: Z) (out: Z) (total: Z) (digits: Z) (t: Z) (PreH1 : (t <= 0)) (PreH2 : (0 < x_pre)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : (2 <= base_pre)) (PreH5 : (base_pre < 10)) (PreH6 : (0 <= t)) (PreH7 : (0 <= digits)) (PreH8 : (digits < INT_MAX)) (PreH9 : (total = 0)) (PreH10 : (out = 0)) (PreH11 : (i = 0)) (PreH12 : (base_count_state x_pre base_pre t digits )) ,
  TT && emp 
|--
  “ ((digits + 1 ) > 0) ” 
  &&  “ (t <= 0) ” 
  &&  “ (0 < x_pre) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (0 <= t) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (digits < INT_MAX) ” 
  &&  “ (total = 0) ” 
  &&  “ (out = 0) ” 
  &&  “ (i = 0) ” 
  &&  “ (base_count_state x_pre base_pre t digits ) ”
  &&  emp
.

Definition p044_change_base_partial_solve_wit_4 := p044_change_base_partial_solve_wit_4_pure -> p044_change_base_partial_solve_wit_4_aux.

Definition p044_change_base_partial_solve_wit_5 := 
forall (base_pre: Z) (x_pre: Z) (out: Z) (i: Z) (digits: Z) (total: Z) (t: Z) (PreH1 : (i <= total)) (PreH2 : (x_pre > 0)) (PreH3 : (x_pre < INT_MAX)) (PreH4 : (2 <= base_pre)) (PreH5 : (base_pre < 10)) (PreH6 : (t = 0)) (PreH7 : (total = (Zlength ((base_digits (x_pre) (base_pre)))))) (PreH8 : (digits = total)) (PreH9 : (0 <= i)) (PreH10 : (i <= (total + 1 ))) ,
  (CharArray.full out i (repeat_Z (0) (i)) )
  **  (CharArray.undef_seg out i (total + 1 ) )
|--
  “ (i <= total) ” 
  &&  “ (x_pre > 0) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (t = 0) ” 
  &&  “ (total = (Zlength ((base_digits (x_pre) (base_pre))))) ” 
  &&  “ (digits = total) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (total + 1 )) ”
  &&  (((out + (i * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i out i i (total + 1 ) )
  **  (CharArray.full out i (repeat_Z (0) (i)) )
.

Definition p044_change_base_partial_solve_wit_6 := 
forall (base_pre: Z) (x_pre: Z) (out_l: (@list Z)) (t: Z) (i: Z) (total: Z) (digits: Z) (x: Z) (out: Z) (PreH1 : (x_pre > 0)) (PreH2 : (x_pre < INT_MAX)) (PreH3 : (2 <= base_pre)) (PreH4 : (base_pre < 10)) (PreH5 : (t = 0)) (PreH6 : (i = (total + 1 ))) (PreH7 : (total = (Zlength ((base_digits (x_pre) (base_pre)))))) (PreH8 : (0 <= digits)) (PreH9 : (digits < total)) (PreH10 : (0 < x)) (PreH11 : ((Zlength (out_l)) = total)) (PreH12 : (base_fill_full_state x_pre base_pre x (digits + 1 ) out_l )) ,
  (CharArray.full out (total + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= (total + 1 )) ” 
  &&  “ (x_pre > 0) ” 
  &&  “ (x_pre < INT_MAX) ” 
  &&  “ (2 <= base_pre) ” 
  &&  “ (base_pre < 10) ” 
  &&  “ (t = 0) ” 
  &&  “ (i = (total + 1 )) ” 
  &&  “ (total = (Zlength ((base_digits (x_pre) (base_pre))))) ” 
  &&  “ (0 <= digits) ” 
  &&  “ (digits < total) ” 
  &&  “ (0 < x) ” 
  &&  “ ((Zlength (out_l)) = total) ” 
  &&  “ (base_fill_full_state x_pre base_pre x (digits + 1 ) out_l ) ”
  &&  (((out + (digits * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.missing_i out digits 0 (total + 1 ) (app (out_l) ((cons (0) ((@nil Z))))) )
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
