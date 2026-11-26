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
Require Import p046_fib4.
Local Open Scope sac.

(*----- Function p046_fib4 -----*)

Definition p046_fib4_safety_wit_1 := 
forall (n_pre: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre < 100)) (PreH3 : (problem_46_pre n_pre )) (PreH4 : (fib4_step_int_range n_pre )) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p046_fib4_safety_wit_2 := 
forall (n_pre: Z) (PreH1 : (n_pre = 0)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre < 100)) (PreH4 : (problem_46_pre n_pre )) (PreH5 : (fib4_step_int_range n_pre )) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p046_fib4_safety_wit_3 := 
forall (n_pre: Z) (PreH1 : (n_pre <> 0)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre < 100)) (PreH4 : (problem_46_pre n_pre )) (PreH5 : (fib4_step_int_range n_pre )) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p046_fib4_safety_wit_4 := 
forall (n_pre: Z) (PreH1 : (n_pre = 1)) (PreH2 : (n_pre <> 0)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre < 100)) (PreH5 : (problem_46_pre n_pre )) (PreH6 : (fib4_step_int_range n_pre )) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p046_fib4_safety_wit_5 := 
forall (n_pre: Z) (PreH1 : (n_pre <> 1)) (PreH2 : (n_pre <> 0)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre < 100)) (PreH5 : (problem_46_pre n_pre )) (PreH6 : (fib4_step_int_range n_pre )) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p046_fib4_safety_wit_6 := 
forall (n_pre: Z) (PreH1 : (n_pre = 2)) (PreH2 : (n_pre <> 1)) (PreH3 : (n_pre <> 0)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre < 100)) (PreH6 : (problem_46_pre n_pre )) (PreH7 : (fib4_step_int_range n_pre )) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p046_fib4_safety_wit_7 := 
forall (n_pre: Z) (PreH1 : (n_pre <> 2)) (PreH2 : (n_pre <> 1)) (PreH3 : (n_pre <> 0)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre < 100)) (PreH6 : (problem_46_pre n_pre )) (PreH7 : (fib4_step_int_range n_pre )) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (3 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 3) ”
.

Definition p046_fib4_safety_wit_8 := 
forall (n_pre: Z) (PreH1 : (n_pre = 3)) (PreH2 : (n_pre <> 2)) (PreH3 : (n_pre <> 1)) (PreH4 : (n_pre <> 0)) (PreH5 : (0 <= n_pre)) (PreH6 : (n_pre < 100)) (PreH7 : (problem_46_pre n_pre )) (PreH8 : (fib4_step_int_range n_pre )) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p046_fib4_safety_wit_9 := 
forall (n_pre: Z) (PreH1 : (n_pre <> 3)) (PreH2 : (n_pre <> 2)) (PreH3 : (n_pre <> 1)) (PreH4 : (n_pre <> 0)) (PreH5 : (0 <= n_pre)) (PreH6 : (n_pre < 100)) (PreH7 : (problem_46_pre n_pre )) (PreH8 : (fib4_step_int_range n_pre )) ,
  ((( &( "a" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p046_fib4_safety_wit_10 := 
forall (n_pre: Z) (PreH1 : (n_pre <> 3)) (PreH2 : (n_pre <> 2)) (PreH3 : (n_pre <> 1)) (PreH4 : (n_pre <> 0)) (PreH5 : (0 <= n_pre)) (PreH6 : (n_pre < 100)) (PreH7 : (problem_46_pre n_pre )) (PreH8 : (fib4_step_int_range n_pre )) ,
  ((( &( "b" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p046_fib4_safety_wit_11 := 
forall (n_pre: Z) (PreH1 : (n_pre <> 3)) (PreH2 : (n_pre <> 2)) (PreH3 : (n_pre <> 1)) (PreH4 : (n_pre <> 0)) (PreH5 : (0 <= n_pre)) (PreH6 : (n_pre < 100)) (PreH7 : (problem_46_pre n_pre )) (PreH8 : (fib4_step_int_range n_pre )) ,
  ((( &( "c" ) )) # Int  |->_)
  **  ((( &( "b" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p046_fib4_safety_wit_12 := 
forall (n_pre: Z) (PreH1 : (n_pre <> 3)) (PreH2 : (n_pre <> 2)) (PreH3 : (n_pre <> 1)) (PreH4 : (n_pre <> 0)) (PreH5 : (0 <= n_pre)) (PreH6 : (n_pre < 100)) (PreH7 : (problem_46_pre n_pre )) (PreH8 : (fib4_step_int_range n_pre )) ,
  ((( &( "d" ) )) # Int  |->_)
  **  ((( &( "c" ) )) # Int  |-> 2)
  **  ((( &( "b" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p046_fib4_safety_wit_13 := 
forall (n_pre: Z) (PreH1 : (n_pre <> 3)) (PreH2 : (n_pre <> 2)) (PreH3 : (n_pre <> 1)) (PreH4 : (n_pre <> 0)) (PreH5 : (0 <= n_pre)) (PreH6 : (n_pre < 100)) (PreH7 : (problem_46_pre n_pre )) (PreH8 : (fib4_step_int_range n_pre )) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "next" ) )) # Int  |->_)
  **  ((( &( "d" ) )) # Int  |-> 0)
  **  ((( &( "c" ) )) # Int  |-> 2)
  **  ((( &( "b" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (4 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 4) ”
.

Definition p046_fib4_safety_wit_14 := 
(
forall (n_pre: Z) (d: Z) (c: Z) (b: Z) (a: Z) (i: Z) (PreH1 : (i <= n_pre)) (PreH2 : (4 <= i)) (PreH3 : (i <= (n_pre + 1 ))) (PreH4 : (4 <= n_pre)) (PreH5 : (n_pre < 100)) (PreH6 : (fib4_step_int_range n_pre )) (PreH7 : (a = (fib4 ((i - 4 ))))) (PreH8 : (b = (fib4 ((i - 3 ))))) (PreH9 : (c = (fib4 ((i - 2 ))))) (PreH10 : (d = (fib4 ((i - 1 ))))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "next" ) )) # Int  |->_)
|--
  “ ((((a + b ) + c ) + d ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (((a + b ) + c ) + d )) ”
) \/
(
forall (n_pre: Z) (d: Z) (c: Z) (b: Z) (a: Z) (i: Z) (PreH1 : (i <= n_pre)) (PreH2 : (4 <= i)) (PreH3 : (i <= (n_pre + 1 ))) (PreH4 : (4 <= n_pre)) (PreH5 : (n_pre < 100)) (PreH6 : (fib4_step_int_range n_pre )) (PreH7 : (a = (fib4 ((i - 4 ))))) (PreH8 : (b = (fib4 ((i - 3 ))))) (PreH9 : (c = (fib4 ((i - 2 ))))) (PreH10 : (d = (fib4 ((i - 1 ))))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "next" ) )) # Int  |->_)
|--
  “ ((((a + b ) + c ) + d ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (((a + b ) + c ) + d )) ”
).

Definition p046_fib4_safety_wit_14_split_goal_1 := 
forall (n_pre: Z) (d: Z) (c: Z) (b: Z) (a: Z) (i: Z) (PreH1 : (i <= n_pre)) (PreH2 : (4 <= i)) (PreH3 : (i <= (n_pre + 1 ))) (PreH4 : (4 <= n_pre)) (PreH5 : (n_pre < 100)) (PreH6 : (fib4_step_int_range n_pre )) (PreH7 : (a = (fib4 ((i - 4 ))))) (PreH8 : (b = (fib4 ((i - 3 ))))) (PreH9 : (c = (fib4 ((i - 2 ))))) (PreH10 : (d = (fib4 ((i - 1 ))))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "next" ) )) # Int  |->_)
|--
  “ ((((a + b ) + c ) + d ) <= INT_MAX) ”
.

Definition p046_fib4_safety_wit_14_split_goal_2 := 
forall (n_pre: Z) (d: Z) (c: Z) (b: Z) (a: Z) (i: Z) (PreH1 : (i <= n_pre)) (PreH2 : (4 <= i)) (PreH3 : (i <= (n_pre + 1 ))) (PreH4 : (4 <= n_pre)) (PreH5 : (n_pre < 100)) (PreH6 : (fib4_step_int_range n_pre )) (PreH7 : (a = (fib4 ((i - 4 ))))) (PreH8 : (b = (fib4 ((i - 3 ))))) (PreH9 : (c = (fib4 ((i - 2 ))))) (PreH10 : (d = (fib4 ((i - 1 ))))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "next" ) )) # Int  |->_)
|--
  “ ((INT_MIN) <= (((a + b ) + c ) + d )) ”
.

Definition p046_fib4_safety_wit_15 := 
(
forall (n_pre: Z) (d: Z) (c: Z) (b: Z) (a: Z) (i: Z) (PreH1 : (i <= n_pre)) (PreH2 : (4 <= i)) (PreH3 : (i <= (n_pre + 1 ))) (PreH4 : (4 <= n_pre)) (PreH5 : (n_pre < 100)) (PreH6 : (fib4_step_int_range n_pre )) (PreH7 : (a = (fib4 ((i - 4 ))))) (PreH8 : (b = (fib4 ((i - 3 ))))) (PreH9 : (c = (fib4 ((i - 2 ))))) (PreH10 : (d = (fib4 ((i - 1 ))))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "next" ) )) # Int  |->_)
|--
  “ (((a + b ) + c ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((a + b ) + c )) ”
) \/
(
forall (n_pre: Z) (d: Z) (c: Z) (b: Z) (a: Z) (i: Z) (PreH1 : (i <= n_pre)) (PreH2 : (4 <= i)) (PreH3 : (i <= (n_pre + 1 ))) (PreH4 : (4 <= n_pre)) (PreH5 : (n_pre < 100)) (PreH6 : (fib4_step_int_range n_pre )) (PreH7 : (a = (fib4 ((i - 4 ))))) (PreH8 : (b = (fib4 ((i - 3 ))))) (PreH9 : (c = (fib4 ((i - 2 ))))) (PreH10 : (d = (fib4 ((i - 1 ))))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "next" ) )) # Int  |->_)
|--
  “ (((a + b ) + c ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((a + b ) + c )) ”
).

Definition p046_fib4_safety_wit_15_split_goal_1 := 
forall (n_pre: Z) (d: Z) (c: Z) (b: Z) (a: Z) (i: Z) (PreH1 : (i <= n_pre)) (PreH2 : (4 <= i)) (PreH3 : (i <= (n_pre + 1 ))) (PreH4 : (4 <= n_pre)) (PreH5 : (n_pre < 100)) (PreH6 : (fib4_step_int_range n_pre )) (PreH7 : (a = (fib4 ((i - 4 ))))) (PreH8 : (b = (fib4 ((i - 3 ))))) (PreH9 : (c = (fib4 ((i - 2 ))))) (PreH10 : (d = (fib4 ((i - 1 ))))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "next" ) )) # Int  |->_)
|--
  “ (((a + b ) + c ) <= INT_MAX) ”
.

Definition p046_fib4_safety_wit_15_split_goal_2 := 
forall (n_pre: Z) (d: Z) (c: Z) (b: Z) (a: Z) (i: Z) (PreH1 : (i <= n_pre)) (PreH2 : (4 <= i)) (PreH3 : (i <= (n_pre + 1 ))) (PreH4 : (4 <= n_pre)) (PreH5 : (n_pre < 100)) (PreH6 : (fib4_step_int_range n_pre )) (PreH7 : (a = (fib4 ((i - 4 ))))) (PreH8 : (b = (fib4 ((i - 3 ))))) (PreH9 : (c = (fib4 ((i - 2 ))))) (PreH10 : (d = (fib4 ((i - 1 ))))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "next" ) )) # Int  |->_)
|--
  “ ((INT_MIN) <= ((a + b ) + c )) ”
.

Definition p046_fib4_safety_wit_16 := 
(
forall (n_pre: Z) (d: Z) (c: Z) (b: Z) (a: Z) (i: Z) (PreH1 : (i <= n_pre)) (PreH2 : (4 <= i)) (PreH3 : (i <= (n_pre + 1 ))) (PreH4 : (4 <= n_pre)) (PreH5 : (n_pre < 100)) (PreH6 : (fib4_step_int_range n_pre )) (PreH7 : (a = (fib4 ((i - 4 ))))) (PreH8 : (b = (fib4 ((i - 3 ))))) (PreH9 : (c = (fib4 ((i - 2 ))))) (PreH10 : (d = (fib4 ((i - 1 ))))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "next" ) )) # Int  |->_)
|--
  “ ((a + b ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (a + b )) ”
) \/
(
forall (n_pre: Z) (d: Z) (c: Z) (b: Z) (a: Z) (i: Z) (PreH1 : (i <= n_pre)) (PreH2 : (4 <= i)) (PreH3 : (i <= (n_pre + 1 ))) (PreH4 : (4 <= n_pre)) (PreH5 : (n_pre < 100)) (PreH6 : (fib4_step_int_range n_pre )) (PreH7 : (a = (fib4 ((i - 4 ))))) (PreH8 : (b = (fib4 ((i - 3 ))))) (PreH9 : (c = (fib4 ((i - 2 ))))) (PreH10 : (d = (fib4 ((i - 1 ))))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "next" ) )) # Int  |->_)
|--
  “ ((a + b ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (a + b )) ”
).

Definition p046_fib4_safety_wit_16_split_goal_1 := 
forall (n_pre: Z) (d: Z) (c: Z) (b: Z) (a: Z) (i: Z) (PreH1 : (i <= n_pre)) (PreH2 : (4 <= i)) (PreH3 : (i <= (n_pre + 1 ))) (PreH4 : (4 <= n_pre)) (PreH5 : (n_pre < 100)) (PreH6 : (fib4_step_int_range n_pre )) (PreH7 : (a = (fib4 ((i - 4 ))))) (PreH8 : (b = (fib4 ((i - 3 ))))) (PreH9 : (c = (fib4 ((i - 2 ))))) (PreH10 : (d = (fib4 ((i - 1 ))))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "next" ) )) # Int  |->_)
|--
  “ ((a + b ) <= INT_MAX) ”
.

Definition p046_fib4_safety_wit_16_split_goal_2 := 
forall (n_pre: Z) (d: Z) (c: Z) (b: Z) (a: Z) (i: Z) (PreH1 : (i <= n_pre)) (PreH2 : (4 <= i)) (PreH3 : (i <= (n_pre + 1 ))) (PreH4 : (4 <= n_pre)) (PreH5 : (n_pre < 100)) (PreH6 : (fib4_step_int_range n_pre )) (PreH7 : (a = (fib4 ((i - 4 ))))) (PreH8 : (b = (fib4 ((i - 3 ))))) (PreH9 : (c = (fib4 ((i - 2 ))))) (PreH10 : (d = (fib4 ((i - 1 ))))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "next" ) )) # Int  |->_)
|--
  “ ((INT_MIN) <= (a + b )) ”
.

Definition p046_fib4_safety_wit_17 := 
forall (n_pre: Z) (d: Z) (c: Z) (b: Z) (a: Z) (i: Z) (PreH1 : (i <= n_pre)) (PreH2 : (4 <= i)) (PreH3 : (i <= (n_pre + 1 ))) (PreH4 : (4 <= n_pre)) (PreH5 : (n_pre < 100)) (PreH6 : (fib4_step_int_range n_pre )) (PreH7 : (a = (fib4 ((i - 4 ))))) (PreH8 : (b = (fib4 ((i - 3 ))))) (PreH9 : (c = (fib4 ((i - 2 ))))) (PreH10 : (d = (fib4 ((i - 1 ))))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> b)
  **  ((( &( "b" ) )) # Int  |-> c)
  **  ((( &( "c" ) )) # Int  |-> d)
  **  ((( &( "d" ) )) # Int  |-> (((a + b ) + c ) + d ))
  **  ((( &( "next" ) )) # Int  |-> (((a + b ) + c ) + d ))
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p046_fib4_entail_wit_1 := 
(
forall (n_pre: Z) (PreH1 : (n_pre <> 3)) (PreH2 : (n_pre <> 2)) (PreH3 : (n_pre <> 1)) (PreH4 : (n_pre <> 0)) (PreH5 : (0 <= n_pre)) (PreH6 : (n_pre < 100)) (PreH7 : (problem_46_pre n_pre )) (PreH8 : (fib4_step_int_range n_pre )) ,
  TT && emp 
|--
  “ (4 <= 4) ” 
  &&  “ (4 <= (n_pre + 1 )) ” 
  &&  “ (4 <= n_pre) ” 
  &&  “ (n_pre < 100) ” 
  &&  “ (fib4_step_int_range n_pre ) ” 
  &&  “ (0 = (fib4 ((4 - 4 )))) ” 
  &&  “ (0 = (fib4 ((4 - 3 )))) ” 
  &&  “ (2 = (fib4 ((4 - 2 )))) ” 
  &&  “ (0 = (fib4 ((4 - 1 )))) ”
  &&  emp
) \/
(
forall (n_pre: Z) (PreH1 : (n_pre <> 3)) (PreH2 : (n_pre <> 2)) (PreH3 : (n_pre <> 1)) (PreH4 : (n_pre <> 0)) (PreH5 : (0 <= n_pre)) (PreH6 : (n_pre < 100)) (PreH7 : (problem_46_pre n_pre )) (PreH8 : (fib4_step_int_range n_pre )) ,
  TT && emp 
|--
  “ (0 = (fib4 ((4 - 1 )))) ” 
  &&  “ (2 = (fib4 ((4 - 2 )))) ” 
  &&  “ (0 = (fib4 ((4 - 3 )))) ” 
  &&  “ (0 = (fib4 ((4 - 4 )))) ”
  &&  emp
).

Definition p046_fib4_entail_wit_1_split_goal_1 := 
forall (n_pre: Z) (PreH1 : (n_pre <> 3)) (PreH2 : (n_pre <> 2)) (PreH3 : (n_pre <> 1)) (PreH4 : (n_pre <> 0)) (PreH5 : (0 <= n_pre)) (PreH6 : (n_pre < 100)) (PreH7 : (problem_46_pre n_pre )) (PreH8 : (fib4_step_int_range n_pre )) ,
  (0 = (fib4 ((4 - 1 ))))
.

Definition p046_fib4_entail_wit_1_split_goal_2 := 
forall (n_pre: Z) (PreH1 : (n_pre <> 3)) (PreH2 : (n_pre <> 2)) (PreH3 : (n_pre <> 1)) (PreH4 : (n_pre <> 0)) (PreH5 : (0 <= n_pre)) (PreH6 : (n_pre < 100)) (PreH7 : (problem_46_pre n_pre )) (PreH8 : (fib4_step_int_range n_pre )) ,
  (2 = (fib4 ((4 - 2 ))))
.

Definition p046_fib4_entail_wit_1_split_goal_3 := 
forall (n_pre: Z) (PreH1 : (n_pre <> 3)) (PreH2 : (n_pre <> 2)) (PreH3 : (n_pre <> 1)) (PreH4 : (n_pre <> 0)) (PreH5 : (0 <= n_pre)) (PreH6 : (n_pre < 100)) (PreH7 : (problem_46_pre n_pre )) (PreH8 : (fib4_step_int_range n_pre )) ,
  (0 = (fib4 ((4 - 3 ))))
.

Definition p046_fib4_entail_wit_1_split_goal_4 := 
forall (n_pre: Z) (PreH1 : (n_pre <> 3)) (PreH2 : (n_pre <> 2)) (PreH3 : (n_pre <> 1)) (PreH4 : (n_pre <> 0)) (PreH5 : (0 <= n_pre)) (PreH6 : (n_pre < 100)) (PreH7 : (problem_46_pre n_pre )) (PreH8 : (fib4_step_int_range n_pre )) ,
  (0 = (fib4 ((4 - 4 ))))
.

Definition p046_fib4_entail_wit_2 := 
(
forall (n_pre: Z) (d: Z) (c: Z) (b: Z) (a: Z) (i: Z) (PreH1 : (i <= n_pre)) (PreH2 : (4 <= i)) (PreH3 : (i <= (n_pre + 1 ))) (PreH4 : (4 <= n_pre)) (PreH5 : (n_pre < 100)) (PreH6 : (fib4_step_int_range n_pre )) (PreH7 : (a = (fib4 ((i - 4 ))))) (PreH8 : (b = (fib4 ((i - 3 ))))) (PreH9 : (c = (fib4 ((i - 2 ))))) (PreH10 : (d = (fib4 ((i - 1 ))))) ,
  ((( &( "next" ) )) # Int  |-> (((a + b ) + c ) + d ))
|--
  “ (4 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= (n_pre + 1 )) ” 
  &&  “ (4 <= n_pre) ” 
  &&  “ (n_pre < 100) ” 
  &&  “ (fib4_step_int_range n_pre ) ” 
  &&  “ (b = (fib4 (((i + 1 ) - 4 )))) ” 
  &&  “ (c = (fib4 (((i + 1 ) - 3 )))) ” 
  &&  “ (d = (fib4 (((i + 1 ) - 2 )))) ” 
  &&  “ ((((a + b ) + c ) + d ) = (fib4 (((i + 1 ) - 1 )))) ”
  &&  ((( &( "next" ) )) # Int  |->_)
) \/
(
forall (n_pre: Z) (d: Z) (c: Z) (b: Z) (a: Z) (i: Z) (PreH1 : (i <= n_pre)) (PreH2 : (4 <= i)) (PreH3 : (i <= (n_pre + 1 ))) (PreH4 : (4 <= n_pre)) (PreH5 : (n_pre < 100)) (PreH6 : (fib4_step_int_range n_pre )) (PreH7 : (a = (fib4 ((i - 4 ))))) (PreH8 : (b = (fib4 ((i - 3 ))))) (PreH9 : (c = (fib4 ((i - 2 ))))) (PreH10 : (d = (fib4 ((i - 1 ))))) ,
  TT && emp 
|--
  “ ((((a + b ) + c ) + d ) = (fib4 (((i + 1 ) - 1 )))) ” 
  &&  “ (d = (fib4 (((i + 1 ) - 2 )))) ” 
  &&  “ (c = (fib4 (((i + 1 ) - 3 )))) ” 
  &&  “ (b = (fib4 (((i + 1 ) - 4 )))) ”
  &&  emp
).

Definition p046_fib4_entail_wit_2_split_goal_1 := 
forall (n_pre: Z) (d: Z) (c: Z) (b: Z) (a: Z) (i: Z) (PreH1 : (i <= n_pre)) (PreH2 : (4 <= i)) (PreH3 : (i <= (n_pre + 1 ))) (PreH4 : (4 <= n_pre)) (PreH5 : (n_pre < 100)) (PreH6 : (fib4_step_int_range n_pre )) (PreH7 : (a = (fib4 ((i - 4 ))))) (PreH8 : (b = (fib4 ((i - 3 ))))) (PreH9 : (c = (fib4 ((i - 2 ))))) (PreH10 : (d = (fib4 ((i - 1 ))))) ,
  ((((a + b ) + c ) + d ) = (fib4 (((i + 1 ) - 1 ))))
.

Definition p046_fib4_entail_wit_2_split_goal_2 := 
forall (n_pre: Z) (d: Z) (c: Z) (b: Z) (a: Z) (i: Z) (PreH1 : (i <= n_pre)) (PreH2 : (4 <= i)) (PreH3 : (i <= (n_pre + 1 ))) (PreH4 : (4 <= n_pre)) (PreH5 : (n_pre < 100)) (PreH6 : (fib4_step_int_range n_pre )) (PreH7 : (a = (fib4 ((i - 4 ))))) (PreH8 : (b = (fib4 ((i - 3 ))))) (PreH9 : (c = (fib4 ((i - 2 ))))) (PreH10 : (d = (fib4 ((i - 1 ))))) ,
  (d = (fib4 (((i + 1 ) - 2 ))))
.

Definition p046_fib4_entail_wit_2_split_goal_3 := 
forall (n_pre: Z) (d: Z) (c: Z) (b: Z) (a: Z) (i: Z) (PreH1 : (i <= n_pre)) (PreH2 : (4 <= i)) (PreH3 : (i <= (n_pre + 1 ))) (PreH4 : (4 <= n_pre)) (PreH5 : (n_pre < 100)) (PreH6 : (fib4_step_int_range n_pre )) (PreH7 : (a = (fib4 ((i - 4 ))))) (PreH8 : (b = (fib4 ((i - 3 ))))) (PreH9 : (c = (fib4 ((i - 2 ))))) (PreH10 : (d = (fib4 ((i - 1 ))))) ,
  (c = (fib4 (((i + 1 ) - 3 ))))
.

Definition p046_fib4_entail_wit_2_split_goal_4 := 
forall (n_pre: Z) (d: Z) (c: Z) (b: Z) (a: Z) (i: Z) (PreH1 : (i <= n_pre)) (PreH2 : (4 <= i)) (PreH3 : (i <= (n_pre + 1 ))) (PreH4 : (4 <= n_pre)) (PreH5 : (n_pre < 100)) (PreH6 : (fib4_step_int_range n_pre )) (PreH7 : (a = (fib4 ((i - 4 ))))) (PreH8 : (b = (fib4 ((i - 3 ))))) (PreH9 : (c = (fib4 ((i - 2 ))))) (PreH10 : (d = (fib4 ((i - 1 ))))) ,
  (b = (fib4 (((i + 1 ) - 4 ))))
.

Definition p046_fib4_return_wit_1 := 
(
forall (n_pre: Z) (d: Z) (c: Z) (b: Z) (a: Z) (i: Z) (PreH1 : (i > n_pre)) (PreH2 : (4 <= i)) (PreH3 : (i <= (n_pre + 1 ))) (PreH4 : (4 <= n_pre)) (PreH5 : (n_pre < 100)) (PreH6 : (fib4_step_int_range n_pre )) (PreH7 : (a = (fib4 ((i - 4 ))))) (PreH8 : (b = (fib4 ((i - 3 ))))) (PreH9 : (c = (fib4 ((i - 2 ))))) (PreH10 : (d = (fib4 ((i - 1 ))))) ,
  TT && emp 
|--
  “ (problem_46_spec n_pre d ) ”
  &&  emp
) \/
(
forall (n_pre: Z) (d: Z) (c: Z) (b: Z) (a: Z) (i: Z) (PreH1 : (i > n_pre)) (PreH2 : (4 <= i)) (PreH3 : (i <= (n_pre + 1 ))) (PreH4 : (4 <= n_pre)) (PreH5 : (n_pre < 100)) (PreH6 : (fib4_step_int_range n_pre )) (PreH7 : (a = (fib4 ((i - 4 ))))) (PreH8 : (b = (fib4 ((i - 3 ))))) (PreH9 : (c = (fib4 ((i - 2 ))))) (PreH10 : (d = (fib4 ((i - 1 ))))) ,
  TT && emp 
|--
  “ (problem_46_spec n_pre d ) ”
  &&  emp
).

Definition p046_fib4_return_wit_1_split_goal_1 := 
forall (n_pre: Z) (d: Z) (c: Z) (b: Z) (a: Z) (i: Z) (PreH1 : (i > n_pre)) (PreH2 : (4 <= i)) (PreH3 : (i <= (n_pre + 1 ))) (PreH4 : (4 <= n_pre)) (PreH5 : (n_pre < 100)) (PreH6 : (fib4_step_int_range n_pre )) (PreH7 : (a = (fib4 ((i - 4 ))))) (PreH8 : (b = (fib4 ((i - 3 ))))) (PreH9 : (c = (fib4 ((i - 2 ))))) (PreH10 : (d = (fib4 ((i - 1 ))))) ,
  (problem_46_spec n_pre d )
.

Definition p046_fib4_return_wit_2 := 
(
forall (n_pre: Z) (PreH1 : (n_pre = 3)) (PreH2 : (n_pre <> 2)) (PreH3 : (n_pre <> 1)) (PreH4 : (n_pre <> 0)) (PreH5 : (0 <= n_pre)) (PreH6 : (n_pre < 100)) (PreH7 : (problem_46_pre n_pre )) (PreH8 : (fib4_step_int_range n_pre )) ,
  TT && emp 
|--
  “ (problem_46_spec n_pre 0 ) ”
  &&  emp
) \/
(
forall (n_pre: Z) (PreH1 : (n_pre = 3)) (PreH2 : (n_pre <> 2)) (PreH3 : (n_pre <> 1)) (PreH4 : (n_pre <> 0)) (PreH5 : (0 <= n_pre)) (PreH6 : (n_pre < 100)) (PreH7 : (problem_46_pre n_pre )) (PreH8 : (fib4_step_int_range n_pre )) ,
  TT && emp 
|--
  “ (problem_46_spec 3 0 ) ”
  &&  emp
).

Definition p046_fib4_return_wit_2_split_goal_1 := 
forall (n_pre: Z) (PreH1 : (n_pre = 3)) (PreH2 : (n_pre <> 2)) (PreH3 : (n_pre <> 1)) (PreH4 : (n_pre <> 0)) (PreH5 : (0 <= n_pre)) (PreH6 : (n_pre < 100)) (PreH7 : (problem_46_pre n_pre )) (PreH8 : (fib4_step_int_range n_pre )) ,
  (problem_46_spec 3 0 )
.

Definition p046_fib4_return_wit_3 := 
(
forall (n_pre: Z) (PreH1 : (n_pre = 2)) (PreH2 : (n_pre <> 1)) (PreH3 : (n_pre <> 0)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre < 100)) (PreH6 : (problem_46_pre n_pre )) (PreH7 : (fib4_step_int_range n_pre )) ,
  TT && emp 
|--
  “ (problem_46_spec n_pre 2 ) ”
  &&  emp
) \/
(
forall (n_pre: Z) (PreH1 : (n_pre = 2)) (PreH2 : (n_pre <> 1)) (PreH3 : (n_pre <> 0)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre < 100)) (PreH6 : (problem_46_pre n_pre )) (PreH7 : (fib4_step_int_range n_pre )) ,
  TT && emp 
|--
  “ (problem_46_spec 2 2 ) ”
  &&  emp
).

Definition p046_fib4_return_wit_3_split_goal_1 := 
forall (n_pre: Z) (PreH1 : (n_pre = 2)) (PreH2 : (n_pre <> 1)) (PreH3 : (n_pre <> 0)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre < 100)) (PreH6 : (problem_46_pre n_pre )) (PreH7 : (fib4_step_int_range n_pre )) ,
  (problem_46_spec 2 2 )
.

Definition p046_fib4_return_wit_4 := 
(
forall (n_pre: Z) (PreH1 : (n_pre = 1)) (PreH2 : (n_pre <> 0)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre < 100)) (PreH5 : (problem_46_pre n_pre )) (PreH6 : (fib4_step_int_range n_pre )) ,
  TT && emp 
|--
  “ (problem_46_spec n_pre 0 ) ”
  &&  emp
) \/
(
forall (n_pre: Z) (PreH1 : (n_pre = 1)) (PreH2 : (n_pre <> 0)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre < 100)) (PreH5 : (problem_46_pre n_pre )) (PreH6 : (fib4_step_int_range n_pre )) ,
  TT && emp 
|--
  “ (problem_46_spec 1 0 ) ”
  &&  emp
).

Definition p046_fib4_return_wit_4_split_goal_1 := 
forall (n_pre: Z) (PreH1 : (n_pre = 1)) (PreH2 : (n_pre <> 0)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre < 100)) (PreH5 : (problem_46_pre n_pre )) (PreH6 : (fib4_step_int_range n_pre )) ,
  (problem_46_spec 1 0 )
.

Definition p046_fib4_return_wit_5 := 
(
forall (n_pre: Z) (PreH1 : (n_pre = 0)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre < 100)) (PreH4 : (problem_46_pre n_pre )) (PreH5 : (fib4_step_int_range n_pre )) ,
  TT && emp 
|--
  “ (problem_46_spec n_pre 0 ) ”
  &&  emp
) \/
(
forall (n_pre: Z) (PreH1 : (n_pre = 0)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre < 100)) (PreH4 : (problem_46_pre n_pre )) (PreH5 : (fib4_step_int_range n_pre )) ,
  TT && emp 
|--
  “ (problem_46_spec 0 0 ) ”
  &&  emp
).

Definition p046_fib4_return_wit_5_split_goal_1 := 
forall (n_pre: Z) (PreH1 : (n_pre = 0)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre < 100)) (PreH4 : (problem_46_pre n_pre )) (PreH5 : (fib4_step_int_range n_pre )) ,
  (problem_46_spec 0 0 )
.

Module Type VC_Correct.


Axiom proof_of_p046_fib4_safety_wit_1 : p046_fib4_safety_wit_1.
Axiom proof_of_p046_fib4_safety_wit_2 : p046_fib4_safety_wit_2.
Axiom proof_of_p046_fib4_safety_wit_3 : p046_fib4_safety_wit_3.
Axiom proof_of_p046_fib4_safety_wit_4 : p046_fib4_safety_wit_4.
Axiom proof_of_p046_fib4_safety_wit_5 : p046_fib4_safety_wit_5.
Axiom proof_of_p046_fib4_safety_wit_6 : p046_fib4_safety_wit_6.
Axiom proof_of_p046_fib4_safety_wit_7 : p046_fib4_safety_wit_7.
Axiom proof_of_p046_fib4_safety_wit_8 : p046_fib4_safety_wit_8.
Axiom proof_of_p046_fib4_safety_wit_9 : p046_fib4_safety_wit_9.
Axiom proof_of_p046_fib4_safety_wit_10 : p046_fib4_safety_wit_10.
Axiom proof_of_p046_fib4_safety_wit_11 : p046_fib4_safety_wit_11.
Axiom proof_of_p046_fib4_safety_wit_12 : p046_fib4_safety_wit_12.
Axiom proof_of_p046_fib4_safety_wit_13 : p046_fib4_safety_wit_13.
Axiom proof_of_p046_fib4_safety_wit_14 : p046_fib4_safety_wit_14.
Axiom proof_of_p046_fib4_safety_wit_15 : p046_fib4_safety_wit_15.
Axiom proof_of_p046_fib4_safety_wit_16 : p046_fib4_safety_wit_16.
Axiom proof_of_p046_fib4_safety_wit_17 : p046_fib4_safety_wit_17.
Axiom proof_of_p046_fib4_entail_wit_1 : p046_fib4_entail_wit_1.
Axiom proof_of_p046_fib4_entail_wit_2 : p046_fib4_entail_wit_2.
Axiom proof_of_p046_fib4_return_wit_1 : p046_fib4_return_wit_1.
Axiom proof_of_p046_fib4_return_wit_2 : p046_fib4_return_wit_2.
Axiom proof_of_p046_fib4_return_wit_3 : p046_fib4_return_wit_3.
Axiom proof_of_p046_fib4_return_wit_4 : p046_fib4_return_wit_4.
Axiom proof_of_p046_fib4_return_wit_5 : p046_fib4_return_wit_5.

End VC_Correct.
