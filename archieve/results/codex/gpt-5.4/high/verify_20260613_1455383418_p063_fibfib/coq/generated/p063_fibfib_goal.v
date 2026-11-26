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
Require Import SimpleC.EE.CAV.verify_20260613_1455383418_p063_fibfib.deps.p063_fibfib.
Local Open Scope sac.

(*----- Function p063_fibfib -----*)

Definition p063_fibfib_safety_wit_1 := 
forall (n_pre: Z) ,
  “ (0 <= n_pre) ” 
  &&  “ (n_pre < 100) ” 
  &&  “ (problem_63_pre n_pre ) ” 
  &&  “ (fibfib_step_int_range n_pre ) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p063_fibfib_safety_wit_2 := 
forall (n_pre: Z) ,
  “ (n_pre = 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < 100) ” 
  &&  “ (problem_63_pre n_pre ) ” 
  &&  “ (fibfib_step_int_range n_pre ) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p063_fibfib_safety_wit_3 := 
forall (n_pre: Z) ,
  “ (n_pre <> 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < 100) ” 
  &&  “ (problem_63_pre n_pre ) ” 
  &&  “ (fibfib_step_int_range n_pre ) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p063_fibfib_safety_wit_4 := 
forall (n_pre: Z) ,
  “ (n_pre = 1) ” 
  &&  “ (n_pre <> 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < 100) ” 
  &&  “ (problem_63_pre n_pre ) ” 
  &&  “ (fibfib_step_int_range n_pre ) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p063_fibfib_safety_wit_5 := 
forall (n_pre: Z) ,
  “ (n_pre <> 1) ” 
  &&  “ (n_pre <> 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < 100) ” 
  &&  “ (problem_63_pre n_pre ) ” 
  &&  “ (fibfib_step_int_range n_pre ) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p063_fibfib_safety_wit_6 := 
forall (n_pre: Z) ,
  “ (n_pre = 2) ” 
  &&  “ (n_pre <> 1) ” 
  &&  “ (n_pre <> 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < 100) ” 
  &&  “ (problem_63_pre n_pre ) ” 
  &&  “ (fibfib_step_int_range n_pre ) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p063_fibfib_safety_wit_7 := 
forall (n_pre: Z) ,
  “ (n_pre <> 2) ” 
  &&  “ (n_pre <> 1) ” 
  &&  “ (n_pre <> 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < 100) ” 
  &&  “ (problem_63_pre n_pre ) ” 
  &&  “ (fibfib_step_int_range n_pre ) ”
  &&  ((( &( "a" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p063_fibfib_safety_wit_8 := 
forall (n_pre: Z) ,
  “ (n_pre <> 2) ” 
  &&  “ (n_pre <> 1) ” 
  &&  “ (n_pre <> 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < 100) ” 
  &&  “ (problem_63_pre n_pre ) ” 
  &&  “ (fibfib_step_int_range n_pre ) ”
  &&  ((( &( "b" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p063_fibfib_safety_wit_9 := 
forall (n_pre: Z) ,
  “ (n_pre <> 2) ” 
  &&  “ (n_pre <> 1) ” 
  &&  “ (n_pre <> 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < 100) ” 
  &&  “ (problem_63_pre n_pre ) ” 
  &&  “ (fibfib_step_int_range n_pre ) ”
  &&  ((( &( "c" ) )) # Int  |->_)
  **  ((( &( "b" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p063_fibfib_safety_wit_10 := 
forall (n_pre: Z) ,
  “ (n_pre <> 2) ” 
  &&  “ (n_pre <> 1) ” 
  &&  “ (n_pre <> 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < 100) ” 
  &&  “ (problem_63_pre n_pre ) ” 
  &&  “ (fibfib_step_int_range n_pre ) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "next" ) )) # Int  |->_)
  **  ((( &( "c" ) )) # Int  |-> 1)
  **  ((( &( "b" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (3 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 3) ”
.

Definition p063_fibfib_safety_wit_11 := 
forall (n_pre: Z) (c: Z) (b: Z) (a: Z) (i: Z) ,
  “ (i > n_pre) ” 
  &&  “ (3 <= n_pre) ” 
  &&  “ (n_pre < 100) ” 
  &&  “ (fibfib_step_int_range n_pre ) ” 
  &&  “ (3 <= i) ” 
  &&  “ (i <= (n_pre + 1 )) ” 
  &&  “ (a = (fibfib ((i - 3 )))) ” 
  &&  “ (b = (fibfib ((i - 2 )))) ” 
  &&  “ (c = (fibfib ((i - 1 )))) ” 
  &&  “ (i = 3) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "next" ) )) # Int  |->_)
|--
  “ False ”
.

Definition p063_fibfib_safety_wit_12 := 
forall (n_pre: Z) (i: Z) (a: Z) (b: Z) (c: Z) ,
  “ (3 <= n_pre) ” 
  &&  “ (n_pre < 100) ” 
  &&  “ (fibfib_step_int_range n_pre ) ” 
  &&  “ (3 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (a = (fibfib ((i - 3 )))) ” 
  &&  “ (b = (fibfib ((i - 2 )))) ” 
  &&  “ (c = (fibfib ((i - 1 )))) ” 
  &&  “ (i = 3) ” 
  &&  “ (INT_MIN <= (a + b )) ” 
  &&  “ ((a + b ) <= INT_MAX) ” 
  &&  “ (INT_MIN <= ((a + b ) + c )) ” 
  &&  “ (((a + b ) + c ) <= INT_MAX) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "next" ) )) # Int  |->_)
|--
  “ (((a + b ) + c ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((a + b ) + c )) ”
.

Definition p063_fibfib_safety_wit_13 := 
forall (n_pre: Z) (i: Z) (a: Z) (b: Z) (c: Z) ,
  “ (3 <= n_pre) ” 
  &&  “ (n_pre < 100) ” 
  &&  “ (fibfib_step_int_range n_pre ) ” 
  &&  “ (3 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (a = (fibfib ((i - 3 )))) ” 
  &&  “ (b = (fibfib ((i - 2 )))) ” 
  &&  “ (c = (fibfib ((i - 1 )))) ” 
  &&  “ (i = 3) ” 
  &&  “ (INT_MIN <= (a + b )) ” 
  &&  “ ((a + b ) <= INT_MAX) ” 
  &&  “ (INT_MIN <= ((a + b ) + c )) ” 
  &&  “ (((a + b ) + c ) <= INT_MAX) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "next" ) )) # Int  |->_)
|--
  “ ((a + b ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (a + b )) ”
.

Definition p063_fibfib_safety_wit_14 := 
forall (n_pre: Z) (i: Z) (a: Z) (b: Z) (c: Z) (next: Z) ,
  “ (3 <= n_pre) ” 
  &&  “ (n_pre < 100) ” 
  &&  “ (fibfib_step_int_range n_pre ) ” 
  &&  “ (3 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (a = (fibfib ((i - 3 )))) ” 
  &&  “ (b = (fibfib ((i - 2 )))) ” 
  &&  “ (c = (fibfib ((i - 1 )))) ” 
  &&  “ (4 <= i) ” 
  &&  “ (next = (fibfib ((i - 1 )))) ” 
  &&  “ (INT_MIN <= (a + b )) ” 
  &&  “ ((a + b ) <= INT_MAX) ” 
  &&  “ (INT_MIN <= ((a + b ) + c )) ” 
  &&  “ (((a + b ) + c ) <= INT_MAX) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "next" ) )) # Int  |-> next)
|--
  “ (((a + b ) + c ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((a + b ) + c )) ”
.

Definition p063_fibfib_safety_wit_15 := 
forall (n_pre: Z) (i: Z) (a: Z) (b: Z) (c: Z) (next: Z) ,
  “ (3 <= n_pre) ” 
  &&  “ (n_pre < 100) ” 
  &&  “ (fibfib_step_int_range n_pre ) ” 
  &&  “ (3 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (a = (fibfib ((i - 3 )))) ” 
  &&  “ (b = (fibfib ((i - 2 )))) ” 
  &&  “ (c = (fibfib ((i - 1 )))) ” 
  &&  “ (4 <= i) ” 
  &&  “ (next = (fibfib ((i - 1 )))) ” 
  &&  “ (INT_MIN <= (a + b )) ” 
  &&  “ ((a + b ) <= INT_MAX) ” 
  &&  “ (INT_MIN <= ((a + b ) + c )) ” 
  &&  “ (((a + b ) + c ) <= INT_MAX) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "next" ) )) # Int  |-> next)
|--
  “ ((a + b ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (a + b )) ”
.

Definition p063_fibfib_safety_wit_16 := 
forall (n_pre: Z) (i: Z) (a: Z) (b: Z) (c: Z) (next: Z) ,
  “ (3 <= n_pre) ” 
  &&  “ (n_pre < 100) ” 
  &&  “ (fibfib_step_int_range n_pre ) ” 
  &&  “ (3 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (a = (fibfib ((i - 2 )))) ” 
  &&  “ (b = (fibfib ((i - 1 )))) ” 
  &&  “ (c = (fibfib (i))) ” 
  &&  “ (next = (fibfib (i))) ”
  &&  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "next" ) )) # Int  |-> next)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p063_fibfib_entail_wit_1 := 
forall (n_pre: Z) ,
  “ (n_pre <> 2) ” 
  &&  “ (n_pre <> 1) ” 
  &&  “ (n_pre <> 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < 100) ” 
  &&  “ (problem_63_pre n_pre ) ” 
  &&  “ (fibfib_step_int_range n_pre ) ”
  &&  ((( &( "next" ) )) # Int  |->_)
|--
  (“ (3 <= n_pre) ” 
  &&  “ (n_pre < 100) ” 
  &&  “ (fibfib_step_int_range n_pre ) ” 
  &&  “ (3 <= 3) ” 
  &&  “ (3 <= (n_pre + 1 )) ” 
  &&  “ (0 = (fibfib ((3 - 3 )))) ” 
  &&  “ (0 = (fibfib ((3 - 2 )))) ” 
  &&  “ (1 = (fibfib ((3 - 1 )))) ” 
  &&  “ (3 = 3) ”
  &&  ((( &( "next" ) )) # Int  |->_))
  ||
  (EX (next: Z) ,
  “ (3 <= n_pre) ” 
  &&  “ (n_pre < 100) ” 
  &&  “ (fibfib_step_int_range n_pre ) ” 
  &&  “ (3 <= 3) ” 
  &&  “ (3 <= (n_pre + 1 )) ” 
  &&  “ (0 = (fibfib ((3 - 3 )))) ” 
  &&  “ (0 = (fibfib ((3 - 2 )))) ” 
  &&  “ (1 = (fibfib ((3 - 1 )))) ” 
  &&  “ (4 <= 3) ” 
  &&  “ (next = (fibfib ((3 - 1 )))) ”
  &&  ((( &( "next" ) )) # Int  |-> next))
.

Definition p063_fibfib_entail_wit_2_1 := 
forall (n_pre: Z) (c: Z) (b: Z) (a: Z) (i: Z) ,
  “ (i <= n_pre) ” 
  &&  “ (3 <= n_pre) ” 
  &&  “ (n_pre < 100) ” 
  &&  “ (fibfib_step_int_range n_pre ) ” 
  &&  “ (3 <= i) ” 
  &&  “ (i <= (n_pre + 1 )) ” 
  &&  “ (a = (fibfib ((i - 3 )))) ” 
  &&  “ (b = (fibfib ((i - 2 )))) ” 
  &&  “ (c = (fibfib ((i - 1 )))) ” 
  &&  “ (i = 3) ”
  &&  ((( &( "next" ) )) # Int  |->_)
|--
  (“ (3 <= n_pre) ” 
  &&  “ (n_pre < 100) ” 
  &&  “ (fibfib_step_int_range n_pre ) ” 
  &&  “ (3 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (a = (fibfib ((i - 3 )))) ” 
  &&  “ (b = (fibfib ((i - 2 )))) ” 
  &&  “ (c = (fibfib ((i - 1 )))) ” 
  &&  “ (i = 3) ” 
  &&  “ (INT_MIN <= (a + b )) ” 
  &&  “ ((a + b ) <= INT_MAX) ” 
  &&  “ (INT_MIN <= ((a + b ) + c )) ” 
  &&  “ (((a + b ) + c ) <= INT_MAX) ”
  &&  ((( &( "next" ) )) # Int  |->_))
  ||
  (EX (next: Z) ,
  “ (3 <= n_pre) ” 
  &&  “ (n_pre < 100) ” 
  &&  “ (fibfib_step_int_range n_pre ) ” 
  &&  “ (3 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (a = (fibfib ((i - 3 )))) ” 
  &&  “ (b = (fibfib ((i - 2 )))) ” 
  &&  “ (c = (fibfib ((i - 1 )))) ” 
  &&  “ (4 <= i) ” 
  &&  “ (next = (fibfib ((i - 1 )))) ” 
  &&  “ (INT_MIN <= (a + b )) ” 
  &&  “ ((a + b ) <= INT_MAX) ” 
  &&  “ (INT_MIN <= ((a + b ) + c )) ” 
  &&  “ (((a + b ) + c ) <= INT_MAX) ”
  &&  ((( &( "next" ) )) # Int  |-> next))
.

Definition p063_fibfib_entail_wit_2_2 := 
forall (n_pre: Z) (next_2: Z) (c: Z) (b: Z) (a: Z) (i: Z) ,
  “ (i <= n_pre) ” 
  &&  “ (3 <= n_pre) ” 
  &&  “ (n_pre < 100) ” 
  &&  “ (fibfib_step_int_range n_pre ) ” 
  &&  “ (3 <= i) ” 
  &&  “ (i <= (n_pre + 1 )) ” 
  &&  “ (a = (fibfib ((i - 3 )))) ” 
  &&  “ (b = (fibfib ((i - 2 )))) ” 
  &&  “ (c = (fibfib ((i - 1 )))) ” 
  &&  “ (4 <= i) ” 
  &&  “ (next_2 = (fibfib ((i - 1 )))) ”
  &&  ((( &( "next" ) )) # Int  |-> next_2)
|--
  (“ (3 <= n_pre) ” 
  &&  “ (n_pre < 100) ” 
  &&  “ (fibfib_step_int_range n_pre ) ” 
  &&  “ (3 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (a = (fibfib ((i - 3 )))) ” 
  &&  “ (b = (fibfib ((i - 2 )))) ” 
  &&  “ (c = (fibfib ((i - 1 )))) ” 
  &&  “ (i = 3) ” 
  &&  “ (INT_MIN <= (a + b )) ” 
  &&  “ ((a + b ) <= INT_MAX) ” 
  &&  “ (INT_MIN <= ((a + b ) + c )) ” 
  &&  “ (((a + b ) + c ) <= INT_MAX) ”
  &&  ((( &( "next" ) )) # Int  |->_))
  ||
  (EX (next: Z) ,
  “ (3 <= n_pre) ” 
  &&  “ (n_pre < 100) ” 
  &&  “ (fibfib_step_int_range n_pre ) ” 
  &&  “ (3 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (a = (fibfib ((i - 3 )))) ” 
  &&  “ (b = (fibfib ((i - 2 )))) ” 
  &&  “ (c = (fibfib ((i - 1 )))) ” 
  &&  “ (4 <= i) ” 
  &&  “ (next = (fibfib ((i - 1 )))) ” 
  &&  “ (INT_MIN <= (a + b )) ” 
  &&  “ ((a + b ) <= INT_MAX) ” 
  &&  “ (INT_MIN <= ((a + b ) + c )) ” 
  &&  “ (((a + b ) + c ) <= INT_MAX) ”
  &&  ((( &( "next" ) )) # Int  |-> next))
.

Definition p063_fibfib_entail_wit_3_1 := 
forall (n_pre: Z) (i: Z) (a: Z) (b: Z) (c: Z) (next: Z) ,
  “ (3 <= n_pre) ” 
  &&  “ (n_pre < 100) ” 
  &&  “ (fibfib_step_int_range n_pre ) ” 
  &&  “ (3 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (a = (fibfib ((i - 3 )))) ” 
  &&  “ (b = (fibfib ((i - 2 )))) ” 
  &&  “ (c = (fibfib ((i - 1 )))) ” 
  &&  “ (4 <= i) ” 
  &&  “ (next = (fibfib ((i - 1 )))) ” 
  &&  “ (INT_MIN <= (a + b )) ” 
  &&  “ ((a + b ) <= INT_MAX) ” 
  &&  “ (INT_MIN <= ((a + b ) + c )) ” 
  &&  “ (((a + b ) + c ) <= INT_MAX) ”
  &&  emp
|--
  “ (3 <= n_pre) ” 
  &&  “ (n_pre < 100) ” 
  &&  “ (fibfib_step_int_range n_pre ) ” 
  &&  “ (3 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (b = (fibfib ((i - 2 )))) ” 
  &&  “ (c = (fibfib ((i - 1 )))) ” 
  &&  “ (((a + b ) + c ) = (fibfib (i))) ” 
  &&  “ (((a + b ) + c ) = (fibfib (i))) ”
  &&  emp
.

Definition p063_fibfib_entail_wit_3_2 := 
forall (n_pre: Z) (i: Z) (a: Z) (b: Z) (c: Z) ,
  “ (3 <= n_pre) ” 
  &&  “ (n_pre < 100) ” 
  &&  “ (fibfib_step_int_range n_pre ) ” 
  &&  “ (3 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (a = (fibfib ((i - 3 )))) ” 
  &&  “ (b = (fibfib ((i - 2 )))) ” 
  &&  “ (c = (fibfib ((i - 1 )))) ” 
  &&  “ (i = 3) ” 
  &&  “ (INT_MIN <= (a + b )) ” 
  &&  “ ((a + b ) <= INT_MAX) ” 
  &&  “ (INT_MIN <= ((a + b ) + c )) ” 
  &&  “ (((a + b ) + c ) <= INT_MAX) ”
  &&  emp
|--
  “ (3 <= n_pre) ” 
  &&  “ (n_pre < 100) ” 
  &&  “ (fibfib_step_int_range n_pre ) ” 
  &&  “ (3 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (b = (fibfib ((i - 2 )))) ” 
  &&  “ (c = (fibfib ((i - 1 )))) ” 
  &&  “ (((a + b ) + c ) = (fibfib (i))) ” 
  &&  “ (((a + b ) + c ) = (fibfib (i))) ”
  &&  emp
.

Definition p063_fibfib_entail_wit_4 := 
forall (n_pre: Z) (i: Z) (a: Z) (b: Z) (c: Z) (next_2: Z) ,
  “ (3 <= n_pre) ” 
  &&  “ (n_pre < 100) ” 
  &&  “ (fibfib_step_int_range n_pre ) ” 
  &&  “ (3 <= i) ” 
  &&  “ (i <= n_pre) ” 
  &&  “ (a = (fibfib ((i - 2 )))) ” 
  &&  “ (b = (fibfib ((i - 1 )))) ” 
  &&  “ (c = (fibfib (i))) ” 
  &&  “ (next_2 = (fibfib (i))) ”
  &&  ((( &( "next" ) )) # Int  |-> next_2)
|--
  (“ (3 <= n_pre) ” 
  &&  “ (n_pre < 100) ” 
  &&  “ (fibfib_step_int_range n_pre ) ” 
  &&  “ (3 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= (n_pre + 1 )) ” 
  &&  “ (a = (fibfib (((i + 1 ) - 3 )))) ” 
  &&  “ (b = (fibfib (((i + 1 ) - 2 )))) ” 
  &&  “ (c = (fibfib (((i + 1 ) - 1 )))) ” 
  &&  “ ((i + 1 ) = 3) ”
  &&  ((( &( "next" ) )) # Int  |->_))
  ||
  (EX (next: Z) ,
  “ (3 <= n_pre) ” 
  &&  “ (n_pre < 100) ” 
  &&  “ (fibfib_step_int_range n_pre ) ” 
  &&  “ (3 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= (n_pre + 1 )) ” 
  &&  “ (a = (fibfib (((i + 1 ) - 3 )))) ” 
  &&  “ (b = (fibfib (((i + 1 ) - 2 )))) ” 
  &&  “ (c = (fibfib (((i + 1 ) - 1 )))) ” 
  &&  “ (4 <= (i + 1 )) ” 
  &&  “ (next = (fibfib (((i + 1 ) - 1 )))) ”
  &&  ((( &( "next" ) )) # Int  |-> next))
.

Definition p063_fibfib_entail_wit_5 := 
forall (n_pre: Z) (next: Z) (c: Z) (b: Z) (a: Z) (i: Z) ,
  “ (i > n_pre) ” 
  &&  “ (3 <= n_pre) ” 
  &&  “ (n_pre < 100) ” 
  &&  “ (fibfib_step_int_range n_pre ) ” 
  &&  “ (3 <= i) ” 
  &&  “ (i <= (n_pre + 1 )) ” 
  &&  “ (a = (fibfib ((i - 3 )))) ” 
  &&  “ (b = (fibfib ((i - 2 )))) ” 
  &&  “ (c = (fibfib ((i - 1 )))) ” 
  &&  “ (4 <= i) ” 
  &&  “ (next = (fibfib ((i - 1 )))) ”
  &&  emp
|--
  “ (3 <= n_pre) ” 
  &&  “ (n_pre < 100) ” 
  &&  “ (fibfib_step_int_range n_pre ) ” 
  &&  “ (i = (n_pre + 1 )) ” 
  &&  “ (a = (fibfib ((n_pre - 2 )))) ” 
  &&  “ (b = (fibfib ((n_pre - 1 )))) ” 
  &&  “ (c = (fibfib (n_pre))) ” 
  &&  “ (next = (fibfib (n_pre))) ”
  &&  emp
.

Definition p063_fibfib_return_wit_1 := 
forall (n_pre: Z) (i: Z) (a: Z) (b: Z) (c: Z) (next: Z) ,
  “ (3 <= n_pre) ” 
  &&  “ (n_pre < 100) ” 
  &&  “ (fibfib_step_int_range n_pre ) ” 
  &&  “ (i = (n_pre + 1 )) ” 
  &&  “ (a = (fibfib ((n_pre - 2 )))) ” 
  &&  “ (b = (fibfib ((n_pre - 1 )))) ” 
  &&  “ (c = (fibfib (n_pre))) ” 
  &&  “ (next = (fibfib (n_pre))) ”
  &&  emp
|--
  “ (problem_63_spec n_pre c ) ”
  &&  emp
.

Definition p063_fibfib_return_wit_2 := 
forall (n_pre: Z) ,
  “ (n_pre = 2) ” 
  &&  “ (n_pre <> 1) ” 
  &&  “ (n_pre <> 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < 100) ” 
  &&  “ (problem_63_pre n_pre ) ” 
  &&  “ (fibfib_step_int_range n_pre ) ”
  &&  emp
|--
  “ (problem_63_spec n_pre 1 ) ”
  &&  emp
.

Definition p063_fibfib_return_wit_3 := 
forall (n_pre: Z) ,
  “ (n_pre = 1) ” 
  &&  “ (n_pre <> 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < 100) ” 
  &&  “ (problem_63_pre n_pre ) ” 
  &&  “ (fibfib_step_int_range n_pre ) ”
  &&  emp
|--
  “ (problem_63_spec n_pre 0 ) ”
  &&  emp
.

Definition p063_fibfib_return_wit_4 := 
forall (n_pre: Z) ,
  “ (n_pre = 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < 100) ” 
  &&  “ (problem_63_pre n_pre ) ” 
  &&  “ (fibfib_step_int_range n_pre ) ”
  &&  emp
|--
  “ (problem_63_spec n_pre 0 ) ”
  &&  emp
.

Module Type VC_Correct.


Axiom proof_of_p063_fibfib_safety_wit_1 : p063_fibfib_safety_wit_1.
Axiom proof_of_p063_fibfib_safety_wit_2 : p063_fibfib_safety_wit_2.
Axiom proof_of_p063_fibfib_safety_wit_3 : p063_fibfib_safety_wit_3.
Axiom proof_of_p063_fibfib_safety_wit_4 : p063_fibfib_safety_wit_4.
Axiom proof_of_p063_fibfib_safety_wit_5 : p063_fibfib_safety_wit_5.
Axiom proof_of_p063_fibfib_safety_wit_6 : p063_fibfib_safety_wit_6.
Axiom proof_of_p063_fibfib_safety_wit_7 : p063_fibfib_safety_wit_7.
Axiom proof_of_p063_fibfib_safety_wit_8 : p063_fibfib_safety_wit_8.
Axiom proof_of_p063_fibfib_safety_wit_9 : p063_fibfib_safety_wit_9.
Axiom proof_of_p063_fibfib_safety_wit_10 : p063_fibfib_safety_wit_10.
Axiom proof_of_p063_fibfib_safety_wit_11 : p063_fibfib_safety_wit_11.
Axiom proof_of_p063_fibfib_safety_wit_12 : p063_fibfib_safety_wit_12.
Axiom proof_of_p063_fibfib_safety_wit_13 : p063_fibfib_safety_wit_13.
Axiom proof_of_p063_fibfib_safety_wit_14 : p063_fibfib_safety_wit_14.
Axiom proof_of_p063_fibfib_safety_wit_15 : p063_fibfib_safety_wit_15.
Axiom proof_of_p063_fibfib_safety_wit_16 : p063_fibfib_safety_wit_16.
Axiom proof_of_p063_fibfib_entail_wit_1 : p063_fibfib_entail_wit_1.
Axiom proof_of_p063_fibfib_entail_wit_2_1 : p063_fibfib_entail_wit_2_1.
Axiom proof_of_p063_fibfib_entail_wit_2_2 : p063_fibfib_entail_wit_2_2.
Axiom proof_of_p063_fibfib_entail_wit_3_1 : p063_fibfib_entail_wit_3_1.
Axiom proof_of_p063_fibfib_entail_wit_3_2 : p063_fibfib_entail_wit_3_2.
Axiom proof_of_p063_fibfib_entail_wit_4 : p063_fibfib_entail_wit_4.
Axiom proof_of_p063_fibfib_entail_wit_5 : p063_fibfib_entail_wit_5.
Axiom proof_of_p063_fibfib_return_wit_1 : p063_fibfib_return_wit_1.
Axiom proof_of_p063_fibfib_return_wit_2 : p063_fibfib_return_wit_2.
Axiom proof_of_p063_fibfib_return_wit_3 : p063_fibfib_return_wit_3.
Axiom proof_of_p063_fibfib_return_wit_4 : p063_fibfib_return_wit_4.

End VC_Correct.
