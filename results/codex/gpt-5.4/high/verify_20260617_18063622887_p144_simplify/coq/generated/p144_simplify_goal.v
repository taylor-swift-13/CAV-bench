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
Require Import SimpleC.EE.CAV.verify_20260617_18063622887_p144_simplify.p144_simplify_lib.
Require Import p144_simplify.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.

(*----- Function p144_simplify -----*)

Definition p144_simplify_safety_wit_1 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) ,
  “ (0 <= lenx) ” 
  &&  “ (lenx < INT_MAX) ” 
  &&  “ (0 <= lenn) ” 
  &&  “ (lenn < INT_MAX) ” 
  &&  “ (0 <= lenx) ” 
  &&  “ (lenx < INT_MAX) ” 
  &&  “ (0 <= lenn) ” 
  &&  “ (lenn < INT_MAX) ” 
  &&  “ ((Zlength (lx)) = lenx) ” 
  &&  “ ((Zlength (ln)) = lenn) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0)) ” 
  &&  “ (problem_144_pre lx ln ) ” 
  &&  “ (ascii_range lx ) ” 
  &&  “ (ascii_range ln ) ” 
  &&  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenx)) -> ((Znth (k_3) (lx) (0)) <> 0)) ” 
  &&  “ forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < lenn)) -> ((Znth (k_4) (ln) (0)) <> 0)) ”
  &&  ((( &( "a" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p144_simplify_safety_wit_2 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) ,
  “ (0 <= lenx) ” 
  &&  “ (lenx < INT_MAX) ” 
  &&  “ (0 <= lenn) ” 
  &&  “ (lenn < INT_MAX) ” 
  &&  “ (0 <= lenx) ” 
  &&  “ (lenx < INT_MAX) ” 
  &&  “ (0 <= lenn) ” 
  &&  “ (lenn < INT_MAX) ” 
  &&  “ ((Zlength (lx)) = lenx) ” 
  &&  “ ((Zlength (ln)) = lenn) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0)) ” 
  &&  “ (problem_144_pre lx ln ) ” 
  &&  “ (ascii_range lx ) ” 
  &&  “ (ascii_range ln ) ” 
  &&  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenx)) -> ((Znth (k_3) (lx) (0)) <> 0)) ” 
  &&  “ forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < lenn)) -> ((Znth (k_4) (ln) (0)) <> 0)) ”
  &&  ((( &( "b" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p144_simplify_safety_wit_3 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) ,
  “ (0 <= lenx) ” 
  &&  “ (lenx < INT_MAX) ” 
  &&  “ (0 <= lenn) ” 
  &&  “ (lenn < INT_MAX) ” 
  &&  “ (0 <= lenx) ” 
  &&  “ (lenx < INT_MAX) ” 
  &&  “ (0 <= lenn) ” 
  &&  “ (lenn < INT_MAX) ” 
  &&  “ ((Zlength (lx)) = lenx) ” 
  &&  “ ((Zlength (ln)) = lenn) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0)) ” 
  &&  “ (problem_144_pre lx ln ) ” 
  &&  “ (ascii_range lx ) ” 
  &&  “ (ascii_range ln ) ” 
  &&  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenx)) -> ((Znth (k_3) (lx) (0)) <> 0)) ” 
  &&  “ forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < lenn)) -> ((Znth (k_4) (ln) (0)) <> 0)) ”
  &&  ((( &( "c" ) )) # Int  |->_)
  **  ((( &( "b" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p144_simplify_safety_wit_4 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) ,
  “ (0 <= lenx) ” 
  &&  “ (lenx < INT_MAX) ” 
  &&  “ (0 <= lenn) ” 
  &&  “ (lenn < INT_MAX) ” 
  &&  “ (0 <= lenx) ” 
  &&  “ (lenx < INT_MAX) ” 
  &&  “ (0 <= lenn) ” 
  &&  “ (lenn < INT_MAX) ” 
  &&  “ ((Zlength (lx)) = lenx) ” 
  &&  “ ((Zlength (ln)) = lenn) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0)) ” 
  &&  “ (problem_144_pre lx ln ) ” 
  &&  “ (ascii_range lx ) ” 
  &&  “ (ascii_range ln ) ” 
  &&  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenx)) -> ((Znth (k_3) (lx) (0)) <> 0)) ” 
  &&  “ forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < lenn)) -> ((Znth (k_4) (ln) (0)) <> 0)) ”
  &&  ((( &( "d" ) )) # Int  |->_)
  **  ((( &( "c" ) )) # Int  |-> 0)
  **  ((( &( "b" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p144_simplify_safety_wit_5 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (retval: Z) ,
  “ (retval = lenx) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0)) ” 
  &&  “ (0 <= (lenn + 1 )) ” 
  &&  “ (0 <= lenx) ” 
  &&  “ (lenx < INT_MAX) ” 
  &&  “ (0 <= lenn) ” 
  &&  “ (lenn < INT_MAX) ” 
  &&  “ (0 <= lenx) ” 
  &&  “ (lenx < INT_MAX) ” 
  &&  “ (0 <= lenn) ” 
  &&  “ (lenn < INT_MAX) ” 
  &&  “ ((Zlength (lx)) = lenx) ” 
  &&  “ ((Zlength (ln)) = lenn) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenx)) -> ((Znth (k_2) (lx) (0)) <> 0)) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenn)) -> ((Znth (k_3) (ln) (0)) <> 0)) ” 
  &&  “ (problem_144_pre lx ln ) ” 
  &&  “ (ascii_range lx ) ” 
  &&  “ (ascii_range ln ) ” 
  &&  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < lenx)) -> ((Znth (k_4) (lx) (0)) <> 0)) ” 
  &&  “ forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < lenn)) -> ((Znth (k_5) (ln) (0)) <> 0)) ”
  &&  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
  **  ((( &( "x_len" ) )) # Int  |-> retval)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "d" ) )) # Int  |-> 0)
  **  ((( &( "c" ) )) # Int  |-> 0)
  **  ((( &( "b" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p144_simplify_safety_wit_6 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (b: Z) (a: Z) (i: Z) ,
  “ (0 <= (lenn + 1 )) ” 
  &&  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ (0 < sx) ” 
  &&  “ (sx < lenx) ” 
  &&  “ ((Znth (sx) (lx) (0)) = 47) ” 
  &&  “ (ax = (parse_digits ((sublist (0) (sx) (lx))))) ” 
  &&  “ (bx = (parse_digits ((sublist ((sx + 1 )) (lenx) (lx))))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < sx)) -> ((48 <= (Znth (k) (lx) (0))) /\ ((Znth (k) (lx) (0)) <= 57))) ” 
  &&  “ forall (k_2: Z) , (((sx < k_2) /\ (k_2 < lenx)) -> ((48 <= (Znth (k_2) (lx) (0))) /\ ((Znth (k_2) (lx) (0)) <= 57))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= sx) ” 
  &&  “ (a = (parse_digits ((sublist (0) (i) (lx))))) ” 
  &&  “ (0 <= a) ” 
  &&  “ (a <= ax) ” 
  &&  “ (b = 0) ” 
  &&  “ (c = 0) ” 
  &&  “ (d = 0) ” 
  &&  “ (1 <= ax) ” 
  &&  “ (ax <= 46340) ” 
  &&  “ (1 <= bx) ” 
  &&  “ (bx <= 46340) ” 
  &&  “ (1 <= cn) ” 
  &&  “ (cn <= 46340) ” 
  &&  “ (1 <= dn) ” 
  &&  “ (dn <= 46340) ”
  &&  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
|--
  “ (47 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 47) ”
.

Definition p144_simplify_safety_wit_7 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (b: Z) (a: Z) (i: Z) ,
  “ ((Znth i (app (lx) ((cons (0) (nil)))) 0) <> 47) ” 
  &&  “ (0 <= (lenn + 1 )) ” 
  &&  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ (0 < sx) ” 
  &&  “ (sx < lenx) ” 
  &&  “ ((Znth (sx) (lx) (0)) = 47) ” 
  &&  “ (ax = (parse_digits ((sublist (0) (sx) (lx))))) ” 
  &&  “ (bx = (parse_digits ((sublist ((sx + 1 )) (lenx) (lx))))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < sx)) -> ((48 <= (Znth (k) (lx) (0))) /\ ((Znth (k) (lx) (0)) <= 57))) ” 
  &&  “ forall (k_2: Z) , (((sx < k_2) /\ (k_2 < lenx)) -> ((48 <= (Znth (k_2) (lx) (0))) /\ ((Znth (k_2) (lx) (0)) <= 57))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= sx) ” 
  &&  “ (a = (parse_digits ((sublist (0) (i) (lx))))) ” 
  &&  “ (0 <= a) ” 
  &&  “ (a <= ax) ” 
  &&  “ (b = 0) ” 
  &&  “ (c = 0) ” 
  &&  “ (d = 0) ” 
  &&  “ (1 <= ax) ” 
  &&  “ (ax <= 46340) ” 
  &&  “ (1 <= bx) ” 
  &&  “ (bx <= 46340) ” 
  &&  “ (1 <= cn) ” 
  &&  “ (cn <= 46340) ” 
  &&  “ (1 <= dn) ” 
  &&  “ (dn <= 46340) ”
  &&  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
|--
  “ (((a * 10 ) + ((Znth i (app (lx) ((cons (0) (nil)))) 0) - 48 ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((a * 10 ) + ((Znth i (app (lx) ((cons (0) (nil)))) 0) - 48 ) )) ”
.

Definition p144_simplify_safety_wit_8 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (b: Z) (a: Z) (i: Z) ,
  “ ((Znth i (app (lx) ((cons (0) (nil)))) 0) <> 47) ” 
  &&  “ (0 <= (lenn + 1 )) ” 
  &&  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ (0 < sx) ” 
  &&  “ (sx < lenx) ” 
  &&  “ ((Znth (sx) (lx) (0)) = 47) ” 
  &&  “ (ax = (parse_digits ((sublist (0) (sx) (lx))))) ” 
  &&  “ (bx = (parse_digits ((sublist ((sx + 1 )) (lenx) (lx))))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < sx)) -> ((48 <= (Znth (k) (lx) (0))) /\ ((Znth (k) (lx) (0)) <= 57))) ” 
  &&  “ forall (k_2: Z) , (((sx < k_2) /\ (k_2 < lenx)) -> ((48 <= (Znth (k_2) (lx) (0))) /\ ((Znth (k_2) (lx) (0)) <= 57))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= sx) ” 
  &&  “ (a = (parse_digits ((sublist (0) (i) (lx))))) ” 
  &&  “ (0 <= a) ” 
  &&  “ (a <= ax) ” 
  &&  “ (b = 0) ” 
  &&  “ (c = 0) ” 
  &&  “ (d = 0) ” 
  &&  “ (1 <= ax) ” 
  &&  “ (ax <= 46340) ” 
  &&  “ (1 <= bx) ” 
  &&  “ (bx <= 46340) ” 
  &&  “ (1 <= cn) ” 
  &&  “ (cn <= 46340) ” 
  &&  “ (1 <= dn) ” 
  &&  “ (dn <= 46340) ”
  &&  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
|--
  “ (((Znth i (app (lx) ((cons (0) (nil)))) 0) - 48 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth i (app (lx) ((cons (0) (nil)))) 0) - 48 )) ”
.

Definition p144_simplify_safety_wit_9 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (b: Z) (a: Z) (i: Z) ,
  “ ((Znth i (app (lx) ((cons (0) (nil)))) 0) <> 47) ” 
  &&  “ (0 <= (lenn + 1 )) ” 
  &&  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ (0 < sx) ” 
  &&  “ (sx < lenx) ” 
  &&  “ ((Znth (sx) (lx) (0)) = 47) ” 
  &&  “ (ax = (parse_digits ((sublist (0) (sx) (lx))))) ” 
  &&  “ (bx = (parse_digits ((sublist ((sx + 1 )) (lenx) (lx))))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < sx)) -> ((48 <= (Znth (k) (lx) (0))) /\ ((Znth (k) (lx) (0)) <= 57))) ” 
  &&  “ forall (k_2: Z) , (((sx < k_2) /\ (k_2 < lenx)) -> ((48 <= (Znth (k_2) (lx) (0))) /\ ((Znth (k_2) (lx) (0)) <= 57))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= sx) ” 
  &&  “ (a = (parse_digits ((sublist (0) (i) (lx))))) ” 
  &&  “ (0 <= a) ” 
  &&  “ (a <= ax) ” 
  &&  “ (b = 0) ” 
  &&  “ (c = 0) ” 
  &&  “ (d = 0) ” 
  &&  “ (1 <= ax) ” 
  &&  “ (ax <= 46340) ” 
  &&  “ (1 <= bx) ” 
  &&  “ (bx <= 46340) ” 
  &&  “ (1 <= cn) ” 
  &&  “ (cn <= 46340) ” 
  &&  “ (1 <= dn) ” 
  &&  “ (dn <= 46340) ”
  &&  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
|--
  “ ((a * 10 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (a * 10 )) ”
.

Definition p144_simplify_safety_wit_10 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (b: Z) (a: Z) (i: Z) ,
  “ ((Znth i (app (lx) ((cons (0) (nil)))) 0) <> 47) ” 
  &&  “ (0 <= (lenn + 1 )) ” 
  &&  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ (0 < sx) ” 
  &&  “ (sx < lenx) ” 
  &&  “ ((Znth (sx) (lx) (0)) = 47) ” 
  &&  “ (ax = (parse_digits ((sublist (0) (sx) (lx))))) ” 
  &&  “ (bx = (parse_digits ((sublist ((sx + 1 )) (lenx) (lx))))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < sx)) -> ((48 <= (Znth (k) (lx) (0))) /\ ((Znth (k) (lx) (0)) <= 57))) ” 
  &&  “ forall (k_2: Z) , (((sx < k_2) /\ (k_2 < lenx)) -> ((48 <= (Znth (k_2) (lx) (0))) /\ ((Znth (k_2) (lx) (0)) <= 57))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= sx) ” 
  &&  “ (a = (parse_digits ((sublist (0) (i) (lx))))) ” 
  &&  “ (0 <= a) ” 
  &&  “ (a <= ax) ” 
  &&  “ (b = 0) ” 
  &&  “ (c = 0) ” 
  &&  “ (d = 0) ” 
  &&  “ (1 <= ax) ” 
  &&  “ (ax <= 46340) ” 
  &&  “ (1 <= bx) ” 
  &&  “ (bx <= 46340) ” 
  &&  “ (1 <= cn) ” 
  &&  “ (cn <= 46340) ” 
  &&  “ (1 <= dn) ” 
  &&  “ (dn <= 46340) ”
  &&  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p144_simplify_safety_wit_11 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (b: Z) (a: Z) (i: Z) ,
  “ ((Znth i (app (lx) ((cons (0) (nil)))) 0) <> 47) ” 
  &&  “ (0 <= (lenn + 1 )) ” 
  &&  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ (0 < sx) ” 
  &&  “ (sx < lenx) ” 
  &&  “ ((Znth (sx) (lx) (0)) = 47) ” 
  &&  “ (ax = (parse_digits ((sublist (0) (sx) (lx))))) ” 
  &&  “ (bx = (parse_digits ((sublist ((sx + 1 )) (lenx) (lx))))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < sx)) -> ((48 <= (Znth (k) (lx) (0))) /\ ((Znth (k) (lx) (0)) <= 57))) ” 
  &&  “ forall (k_2: Z) , (((sx < k_2) /\ (k_2 < lenx)) -> ((48 <= (Znth (k_2) (lx) (0))) /\ ((Znth (k_2) (lx) (0)) <= 57))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= sx) ” 
  &&  “ (a = (parse_digits ((sublist (0) (i) (lx))))) ” 
  &&  “ (0 <= a) ” 
  &&  “ (a <= ax) ” 
  &&  “ (b = 0) ” 
  &&  “ (c = 0) ” 
  &&  “ (d = 0) ” 
  &&  “ (1 <= ax) ” 
  &&  “ (ax <= 46340) ” 
  &&  “ (1 <= bx) ” 
  &&  “ (bx <= 46340) ” 
  &&  “ (1 <= cn) ” 
  &&  “ (cn <= 46340) ” 
  &&  “ (1 <= dn) ” 
  &&  “ (dn <= 46340) ”
  &&  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
|--
  “ (48 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 48) ”
.

Definition p144_simplify_safety_wit_12 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (b: Z) (a: Z) (i: Z) ,
  “ ((Znth i (app (lx) ((cons (0) (nil)))) 0) <> 47) ” 
  &&  “ (0 <= (lenn + 1 )) ” 
  &&  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ (0 < sx) ” 
  &&  “ (sx < lenx) ” 
  &&  “ ((Znth (sx) (lx) (0)) = 47) ” 
  &&  “ (ax = (parse_digits ((sublist (0) (sx) (lx))))) ” 
  &&  “ (bx = (parse_digits ((sublist ((sx + 1 )) (lenx) (lx))))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < sx)) -> ((48 <= (Znth (k) (lx) (0))) /\ ((Znth (k) (lx) (0)) <= 57))) ” 
  &&  “ forall (k_2: Z) , (((sx < k_2) /\ (k_2 < lenx)) -> ((48 <= (Znth (k_2) (lx) (0))) /\ ((Znth (k_2) (lx) (0)) <= 57))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= sx) ” 
  &&  “ (a = (parse_digits ((sublist (0) (i) (lx))))) ” 
  &&  “ (0 <= a) ” 
  &&  “ (a <= ax) ” 
  &&  “ (b = 0) ” 
  &&  “ (c = 0) ” 
  &&  “ (d = 0) ” 
  &&  “ (1 <= ax) ” 
  &&  “ (ax <= 46340) ” 
  &&  “ (1 <= bx) ” 
  &&  “ (bx <= 46340) ” 
  &&  “ (1 <= cn) ” 
  &&  “ (cn <= 46340) ” 
  &&  “ (1 <= dn) ” 
  &&  “ (dn <= 46340) ”
  &&  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> ((a * 10 ) + ((Znth i (app (lx) ((cons (0) (nil)))) 0) - 48 ) ))
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p144_simplify_safety_wit_13 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (b: Z) (c: Z) (d: Z) ,
  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ (bx = (parse_digits ((sublist ((sx + 1 )) (lenx) (lx))))) ” 
  &&  “ (1 <= ax) ” 
  &&  “ (ax <= 46340) ” 
  &&  “ (1 <= bx) ” 
  &&  “ (bx <= 46340) ” 
  &&  “ (1 <= cn) ” 
  &&  “ (cn <= 46340) ” 
  &&  “ (1 <= dn) ” 
  &&  “ (dn <= 46340) ” 
  &&  “ (b = 0) ” 
  &&  “ (c = 0) ” 
  &&  “ (d = 0) ”
  &&  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "i" ) )) # Int  |-> sx)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
|--
  “ ((sx + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (sx + 1 )) ”
.

Definition p144_simplify_safety_wit_14 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (b: Z) (c: Z) (d: Z) ,
  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ (bx = (parse_digits ((sublist ((sx + 1 )) (lenx) (lx))))) ” 
  &&  “ (1 <= ax) ” 
  &&  “ (ax <= 46340) ” 
  &&  “ (1 <= bx) ” 
  &&  “ (bx <= 46340) ” 
  &&  “ (1 <= cn) ” 
  &&  “ (cn <= 46340) ” 
  &&  “ (1 <= dn) ” 
  &&  “ (dn <= 46340) ” 
  &&  “ (b = 0) ” 
  &&  “ (c = 0) ” 
  &&  “ (d = 0) ”
  &&  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "i" ) )) # Int  |-> sx)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p144_simplify_safety_wit_15 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (b: Z) (i: Z) ,
  “ (0 <= (lenn + 1 )) ” 
  &&  “ (i < lenx) ” 
  &&  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ (0 < sx) ” 
  &&  “ (sx < lenx) ” 
  &&  “ (bx = (parse_digits ((sublist ((sx + 1 )) (lenx) (lx))))) ” 
  &&  “ forall (k: Z) , (((sx < k) /\ (k < lenx)) -> ((48 <= (Znth (k) (lx) (0))) /\ ((Znth (k) (lx) (0)) <= 57))) ” 
  &&  “ ((sx + 1 ) <= i) ” 
  &&  “ (i <= lenx) ” 
  &&  “ (b = (parse_digits ((sublist ((sx + 1 )) (i) (lx))))) ” 
  &&  “ (0 <= b) ” 
  &&  “ (b <= bx) ” 
  &&  “ (c = 0) ” 
  &&  “ (d = 0) ” 
  &&  “ (1 <= ax) ” 
  &&  “ (ax <= 46340) ” 
  &&  “ (1 <= bx) ” 
  &&  “ (bx <= 46340) ” 
  &&  “ (1 <= cn) ” 
  &&  “ (cn <= 46340) ” 
  &&  “ (1 <= dn) ” 
  &&  “ (dn <= 46340) ”
  &&  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
|--
  “ (((b * 10 ) + ((Znth i (app (lx) ((cons (0) (nil)))) 0) - 48 ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((b * 10 ) + ((Znth i (app (lx) ((cons (0) (nil)))) 0) - 48 ) )) ”
.

Definition p144_simplify_safety_wit_16 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (b: Z) (i: Z) ,
  “ (0 <= (lenn + 1 )) ” 
  &&  “ (i < lenx) ” 
  &&  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ (0 < sx) ” 
  &&  “ (sx < lenx) ” 
  &&  “ (bx = (parse_digits ((sublist ((sx + 1 )) (lenx) (lx))))) ” 
  &&  “ forall (k: Z) , (((sx < k) /\ (k < lenx)) -> ((48 <= (Znth (k) (lx) (0))) /\ ((Znth (k) (lx) (0)) <= 57))) ” 
  &&  “ ((sx + 1 ) <= i) ” 
  &&  “ (i <= lenx) ” 
  &&  “ (b = (parse_digits ((sublist ((sx + 1 )) (i) (lx))))) ” 
  &&  “ (0 <= b) ” 
  &&  “ (b <= bx) ” 
  &&  “ (c = 0) ” 
  &&  “ (d = 0) ” 
  &&  “ (1 <= ax) ” 
  &&  “ (ax <= 46340) ” 
  &&  “ (1 <= bx) ” 
  &&  “ (bx <= 46340) ” 
  &&  “ (1 <= cn) ” 
  &&  “ (cn <= 46340) ” 
  &&  “ (1 <= dn) ” 
  &&  “ (dn <= 46340) ”
  &&  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
|--
  “ (((Znth i (app (lx) ((cons (0) (nil)))) 0) - 48 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth i (app (lx) ((cons (0) (nil)))) 0) - 48 )) ”
.

Definition p144_simplify_safety_wit_17 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (b: Z) (i: Z) ,
  “ (i < lenx) ” 
  &&  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ (0 < sx) ” 
  &&  “ (sx < lenx) ” 
  &&  “ (bx = (parse_digits ((sublist ((sx + 1 )) (lenx) (lx))))) ” 
  &&  “ forall (k: Z) , (((sx < k) /\ (k < lenx)) -> ((48 <= (Znth (k) (lx) (0))) /\ ((Znth (k) (lx) (0)) <= 57))) ” 
  &&  “ ((sx + 1 ) <= i) ” 
  &&  “ (i <= lenx) ” 
  &&  “ (b = (parse_digits ((sublist ((sx + 1 )) (i) (lx))))) ” 
  &&  “ (0 <= b) ” 
  &&  “ (b <= bx) ” 
  &&  “ (c = 0) ” 
  &&  “ (d = 0) ” 
  &&  “ (1 <= ax) ” 
  &&  “ (ax <= 46340) ” 
  &&  “ (1 <= bx) ” 
  &&  “ (bx <= 46340) ” 
  &&  “ (1 <= cn) ” 
  &&  “ (cn <= 46340) ” 
  &&  “ (1 <= dn) ” 
  &&  “ (dn <= 46340) ”
  &&  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
|--
  “ ((b * 10 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (b * 10 )) ”
.

Definition p144_simplify_safety_wit_18 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (b: Z) (i: Z) ,
  “ (i < lenx) ” 
  &&  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ (0 < sx) ” 
  &&  “ (sx < lenx) ” 
  &&  “ (bx = (parse_digits ((sublist ((sx + 1 )) (lenx) (lx))))) ” 
  &&  “ forall (k: Z) , (((sx < k) /\ (k < lenx)) -> ((48 <= (Znth (k) (lx) (0))) /\ ((Znth (k) (lx) (0)) <= 57))) ” 
  &&  “ ((sx + 1 ) <= i) ” 
  &&  “ (i <= lenx) ” 
  &&  “ (b = (parse_digits ((sublist ((sx + 1 )) (i) (lx))))) ” 
  &&  “ (0 <= b) ” 
  &&  “ (b <= bx) ” 
  &&  “ (c = 0) ” 
  &&  “ (d = 0) ” 
  &&  “ (1 <= ax) ” 
  &&  “ (ax <= 46340) ” 
  &&  “ (1 <= bx) ” 
  &&  “ (bx <= 46340) ” 
  &&  “ (1 <= cn) ” 
  &&  “ (cn <= 46340) ” 
  &&  “ (1 <= dn) ” 
  &&  “ (dn <= 46340) ”
  &&  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p144_simplify_safety_wit_19 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (b: Z) (i: Z) ,
  “ (0 <= (lenn + 1 )) ” 
  &&  “ (i < lenx) ” 
  &&  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ (0 < sx) ” 
  &&  “ (sx < lenx) ” 
  &&  “ (bx = (parse_digits ((sublist ((sx + 1 )) (lenx) (lx))))) ” 
  &&  “ forall (k: Z) , (((sx < k) /\ (k < lenx)) -> ((48 <= (Znth (k) (lx) (0))) /\ ((Znth (k) (lx) (0)) <= 57))) ” 
  &&  “ ((sx + 1 ) <= i) ” 
  &&  “ (i <= lenx) ” 
  &&  “ (b = (parse_digits ((sublist ((sx + 1 )) (i) (lx))))) ” 
  &&  “ (0 <= b) ” 
  &&  “ (b <= bx) ” 
  &&  “ (c = 0) ” 
  &&  “ (d = 0) ” 
  &&  “ (1 <= ax) ” 
  &&  “ (ax <= 46340) ” 
  &&  “ (1 <= bx) ” 
  &&  “ (bx <= 46340) ” 
  &&  “ (1 <= cn) ” 
  &&  “ (cn <= 46340) ” 
  &&  “ (1 <= dn) ” 
  &&  “ (dn <= 46340) ”
  &&  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
|--
  “ (48 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 48) ”
.

Definition p144_simplify_safety_wit_20 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (b: Z) (i: Z) ,
  “ (0 <= (lenn + 1 )) ” 
  &&  “ (i < lenx) ” 
  &&  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ (0 < sx) ” 
  &&  “ (sx < lenx) ” 
  &&  “ (bx = (parse_digits ((sublist ((sx + 1 )) (lenx) (lx))))) ” 
  &&  “ forall (k: Z) , (((sx < k) /\ (k < lenx)) -> ((48 <= (Znth (k) (lx) (0))) /\ ((Znth (k) (lx) (0)) <= 57))) ” 
  &&  “ ((sx + 1 ) <= i) ” 
  &&  “ (i <= lenx) ” 
  &&  “ (b = (parse_digits ((sublist ((sx + 1 )) (i) (lx))))) ” 
  &&  “ (0 <= b) ” 
  &&  “ (b <= bx) ” 
  &&  “ (c = 0) ” 
  &&  “ (d = 0) ” 
  &&  “ (1 <= ax) ” 
  &&  “ (ax <= 46340) ” 
  &&  “ (1 <= bx) ” 
  &&  “ (bx <= 46340) ” 
  &&  “ (1 <= cn) ” 
  &&  “ (cn <= 46340) ” 
  &&  “ (1 <= dn) ” 
  &&  “ (dn <= 46340) ”
  &&  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> ((b * 10 ) + ((Znth i (app (lx) ((cons (0) (nil)))) 0) - 48 ) ))
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p144_simplify_safety_wit_21 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (i: Z) (c: Z) (d: Z) (retval: Z) ,
  “ (retval = lenn) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < lenn)) -> ((Znth (k) (ln) (0)) <> 0)) ” 
  &&  “ (0 <= (lenx + 1 )) ” 
  &&  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ (i = lenx) ” 
  &&  “ (c = 0) ” 
  &&  “ (d = 0) ” 
  &&  “ (1 <= ax) ” 
  &&  “ (ax <= 46340) ” 
  &&  “ (1 <= bx) ” 
  &&  “ (bx <= 46340) ” 
  &&  “ (1 <= cn) ” 
  &&  “ (cn <= 46340) ” 
  &&  “ (1 <= dn) ” 
  &&  “ (dn <= 46340) ”
  &&  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
  **  ((( &( "n_len" ) )) # Int  |-> retval)
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> bx)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p144_simplify_safety_wit_22 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (i: Z) ,
  “ (0 <= (lenx + 1 )) ” 
  &&  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ (0 < sn) ” 
  &&  “ (sn < lenn) ” 
  &&  “ ((Znth (sn) (ln) (0)) = 47) ” 
  &&  “ (cn = (parse_digits ((sublist (0) (sn) (ln))))) ” 
  &&  “ (dn = (parse_digits ((sublist ((sn + 1 )) (lenn) (ln))))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < sn)) -> ((48 <= (Znth (k) (ln) (0))) /\ ((Znth (k) (ln) (0)) <= 57))) ” 
  &&  “ forall (k_2: Z) , (((sn < k_2) /\ (k_2 < lenn)) -> ((48 <= (Znth (k_2) (ln) (0))) /\ ((Znth (k_2) (ln) (0)) <= 57))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= sn) ” 
  &&  “ (c = (parse_digits ((sublist (0) (i) (ln))))) ” 
  &&  “ (0 <= c) ” 
  &&  “ (c <= cn) ” 
  &&  “ (d = 0) ” 
  &&  “ (1 <= ax) ” 
  &&  “ (ax <= 46340) ” 
  &&  “ (1 <= bx) ” 
  &&  “ (bx <= 46340) ” 
  &&  “ (1 <= cn) ” 
  &&  “ (cn <= 46340) ” 
  &&  “ (1 <= dn) ” 
  &&  “ (dn <= 46340) ”
  &&  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "n_len" ) )) # Int  |-> lenn)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> bx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
|--
  “ (47 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 47) ”
.

Definition p144_simplify_safety_wit_23 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (i: Z) ,
  “ ((Znth i (app (ln) ((cons (0) (nil)))) 0) <> 47) ” 
  &&  “ (0 <= (lenx + 1 )) ” 
  &&  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ (0 < sn) ” 
  &&  “ (sn < lenn) ” 
  &&  “ ((Znth (sn) (ln) (0)) = 47) ” 
  &&  “ (cn = (parse_digits ((sublist (0) (sn) (ln))))) ” 
  &&  “ (dn = (parse_digits ((sublist ((sn + 1 )) (lenn) (ln))))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < sn)) -> ((48 <= (Znth (k) (ln) (0))) /\ ((Znth (k) (ln) (0)) <= 57))) ” 
  &&  “ forall (k_2: Z) , (((sn < k_2) /\ (k_2 < lenn)) -> ((48 <= (Znth (k_2) (ln) (0))) /\ ((Znth (k_2) (ln) (0)) <= 57))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= sn) ” 
  &&  “ (c = (parse_digits ((sublist (0) (i) (ln))))) ” 
  &&  “ (0 <= c) ” 
  &&  “ (c <= cn) ” 
  &&  “ (d = 0) ” 
  &&  “ (1 <= ax) ” 
  &&  “ (ax <= 46340) ” 
  &&  “ (1 <= bx) ” 
  &&  “ (bx <= 46340) ” 
  &&  “ (1 <= cn) ” 
  &&  “ (cn <= 46340) ” 
  &&  “ (1 <= dn) ” 
  &&  “ (dn <= 46340) ”
  &&  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "n_len" ) )) # Int  |-> lenn)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> bx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
|--
  “ (((c * 10 ) + ((Znth i (app (ln) ((cons (0) (nil)))) 0) - 48 ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((c * 10 ) + ((Znth i (app (ln) ((cons (0) (nil)))) 0) - 48 ) )) ”
.

Definition p144_simplify_safety_wit_24 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (i: Z) ,
  “ ((Znth i (app (ln) ((cons (0) (nil)))) 0) <> 47) ” 
  &&  “ (0 <= (lenx + 1 )) ” 
  &&  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ (0 < sn) ” 
  &&  “ (sn < lenn) ” 
  &&  “ ((Znth (sn) (ln) (0)) = 47) ” 
  &&  “ (cn = (parse_digits ((sublist (0) (sn) (ln))))) ” 
  &&  “ (dn = (parse_digits ((sublist ((sn + 1 )) (lenn) (ln))))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < sn)) -> ((48 <= (Znth (k) (ln) (0))) /\ ((Znth (k) (ln) (0)) <= 57))) ” 
  &&  “ forall (k_2: Z) , (((sn < k_2) /\ (k_2 < lenn)) -> ((48 <= (Znth (k_2) (ln) (0))) /\ ((Znth (k_2) (ln) (0)) <= 57))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= sn) ” 
  &&  “ (c = (parse_digits ((sublist (0) (i) (ln))))) ” 
  &&  “ (0 <= c) ” 
  &&  “ (c <= cn) ” 
  &&  “ (d = 0) ” 
  &&  “ (1 <= ax) ” 
  &&  “ (ax <= 46340) ” 
  &&  “ (1 <= bx) ” 
  &&  “ (bx <= 46340) ” 
  &&  “ (1 <= cn) ” 
  &&  “ (cn <= 46340) ” 
  &&  “ (1 <= dn) ” 
  &&  “ (dn <= 46340) ”
  &&  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "n_len" ) )) # Int  |-> lenn)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> bx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
|--
  “ (((Znth i (app (ln) ((cons (0) (nil)))) 0) - 48 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth i (app (ln) ((cons (0) (nil)))) 0) - 48 )) ”
.

Definition p144_simplify_safety_wit_25 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (i: Z) ,
  “ ((Znth i (app (ln) ((cons (0) (nil)))) 0) <> 47) ” 
  &&  “ (0 <= (lenx + 1 )) ” 
  &&  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ (0 < sn) ” 
  &&  “ (sn < lenn) ” 
  &&  “ ((Znth (sn) (ln) (0)) = 47) ” 
  &&  “ (cn = (parse_digits ((sublist (0) (sn) (ln))))) ” 
  &&  “ (dn = (parse_digits ((sublist ((sn + 1 )) (lenn) (ln))))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < sn)) -> ((48 <= (Znth (k) (ln) (0))) /\ ((Znth (k) (ln) (0)) <= 57))) ” 
  &&  “ forall (k_2: Z) , (((sn < k_2) /\ (k_2 < lenn)) -> ((48 <= (Znth (k_2) (ln) (0))) /\ ((Znth (k_2) (ln) (0)) <= 57))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= sn) ” 
  &&  “ (c = (parse_digits ((sublist (0) (i) (ln))))) ” 
  &&  “ (0 <= c) ” 
  &&  “ (c <= cn) ” 
  &&  “ (d = 0) ” 
  &&  “ (1 <= ax) ” 
  &&  “ (ax <= 46340) ” 
  &&  “ (1 <= bx) ” 
  &&  “ (bx <= 46340) ” 
  &&  “ (1 <= cn) ” 
  &&  “ (cn <= 46340) ” 
  &&  “ (1 <= dn) ” 
  &&  “ (dn <= 46340) ”
  &&  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "n_len" ) )) # Int  |-> lenn)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> bx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
|--
  “ ((c * 10 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (c * 10 )) ”
.

Definition p144_simplify_safety_wit_26 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (i: Z) ,
  “ ((Znth i (app (ln) ((cons (0) (nil)))) 0) <> 47) ” 
  &&  “ (0 <= (lenx + 1 )) ” 
  &&  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ (0 < sn) ” 
  &&  “ (sn < lenn) ” 
  &&  “ ((Znth (sn) (ln) (0)) = 47) ” 
  &&  “ (cn = (parse_digits ((sublist (0) (sn) (ln))))) ” 
  &&  “ (dn = (parse_digits ((sublist ((sn + 1 )) (lenn) (ln))))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < sn)) -> ((48 <= (Znth (k) (ln) (0))) /\ ((Znth (k) (ln) (0)) <= 57))) ” 
  &&  “ forall (k_2: Z) , (((sn < k_2) /\ (k_2 < lenn)) -> ((48 <= (Znth (k_2) (ln) (0))) /\ ((Znth (k_2) (ln) (0)) <= 57))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= sn) ” 
  &&  “ (c = (parse_digits ((sublist (0) (i) (ln))))) ” 
  &&  “ (0 <= c) ” 
  &&  “ (c <= cn) ” 
  &&  “ (d = 0) ” 
  &&  “ (1 <= ax) ” 
  &&  “ (ax <= 46340) ” 
  &&  “ (1 <= bx) ” 
  &&  “ (bx <= 46340) ” 
  &&  “ (1 <= cn) ” 
  &&  “ (cn <= 46340) ” 
  &&  “ (1 <= dn) ” 
  &&  “ (dn <= 46340) ”
  &&  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "n_len" ) )) # Int  |-> lenn)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> bx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p144_simplify_safety_wit_27 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (i: Z) ,
  “ ((Znth i (app (ln) ((cons (0) (nil)))) 0) <> 47) ” 
  &&  “ (0 <= (lenx + 1 )) ” 
  &&  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ (0 < sn) ” 
  &&  “ (sn < lenn) ” 
  &&  “ ((Znth (sn) (ln) (0)) = 47) ” 
  &&  “ (cn = (parse_digits ((sublist (0) (sn) (ln))))) ” 
  &&  “ (dn = (parse_digits ((sublist ((sn + 1 )) (lenn) (ln))))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < sn)) -> ((48 <= (Znth (k) (ln) (0))) /\ ((Znth (k) (ln) (0)) <= 57))) ” 
  &&  “ forall (k_2: Z) , (((sn < k_2) /\ (k_2 < lenn)) -> ((48 <= (Znth (k_2) (ln) (0))) /\ ((Znth (k_2) (ln) (0)) <= 57))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= sn) ” 
  &&  “ (c = (parse_digits ((sublist (0) (i) (ln))))) ” 
  &&  “ (0 <= c) ” 
  &&  “ (c <= cn) ” 
  &&  “ (d = 0) ” 
  &&  “ (1 <= ax) ” 
  &&  “ (ax <= 46340) ” 
  &&  “ (1 <= bx) ” 
  &&  “ (bx <= 46340) ” 
  &&  “ (1 <= cn) ” 
  &&  “ (cn <= 46340) ” 
  &&  “ (1 <= dn) ” 
  &&  “ (dn <= 46340) ”
  &&  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "n_len" ) )) # Int  |-> lenn)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> bx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
|--
  “ (48 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 48) ”
.

Definition p144_simplify_safety_wit_28 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (i: Z) ,
  “ ((Znth i (app (ln) ((cons (0) (nil)))) 0) <> 47) ” 
  &&  “ (0 <= (lenx + 1 )) ” 
  &&  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ (0 < sn) ” 
  &&  “ (sn < lenn) ” 
  &&  “ ((Znth (sn) (ln) (0)) = 47) ” 
  &&  “ (cn = (parse_digits ((sublist (0) (sn) (ln))))) ” 
  &&  “ (dn = (parse_digits ((sublist ((sn + 1 )) (lenn) (ln))))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < sn)) -> ((48 <= (Znth (k) (ln) (0))) /\ ((Znth (k) (ln) (0)) <= 57))) ” 
  &&  “ forall (k_2: Z) , (((sn < k_2) /\ (k_2 < lenn)) -> ((48 <= (Znth (k_2) (ln) (0))) /\ ((Znth (k_2) (ln) (0)) <= 57))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= sn) ” 
  &&  “ (c = (parse_digits ((sublist (0) (i) (ln))))) ” 
  &&  “ (0 <= c) ” 
  &&  “ (c <= cn) ” 
  &&  “ (d = 0) ” 
  &&  “ (1 <= ax) ” 
  &&  “ (ax <= 46340) ” 
  &&  “ (1 <= bx) ” 
  &&  “ (bx <= 46340) ” 
  &&  “ (1 <= cn) ” 
  &&  “ (cn <= 46340) ” 
  &&  “ (1 <= dn) ” 
  &&  “ (dn <= 46340) ”
  &&  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "n_len" ) )) # Int  |-> lenn)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> bx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> ((c * 10 ) + ((Znth i (app (ln) ((cons (0) (nil)))) 0) - 48 ) ))
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p144_simplify_safety_wit_29 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) ,
  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ (d = 0) ” 
  &&  “ (dn = (parse_digits ((sublist ((sn + 1 )) (lenn) (ln))))) ” 
  &&  “ (1 <= ax) ” 
  &&  “ (ax <= 46340) ” 
  &&  “ (1 <= bx) ” 
  &&  “ (bx <= 46340) ” 
  &&  “ (1 <= cn) ” 
  &&  “ (cn <= 46340) ” 
  &&  “ (1 <= dn) ” 
  &&  “ (dn <= 46340) ”
  &&  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "n_len" ) )) # Int  |-> lenn)
  **  ((( &( "i" ) )) # Int  |-> sn)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> bx)
  **  ((( &( "c" ) )) # Int  |-> cn)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
|--
  “ ((sn + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (sn + 1 )) ”
.

Definition p144_simplify_safety_wit_30 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) ,
  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ (d = 0) ” 
  &&  “ (dn = (parse_digits ((sublist ((sn + 1 )) (lenn) (ln))))) ” 
  &&  “ (1 <= ax) ” 
  &&  “ (ax <= 46340) ” 
  &&  “ (1 <= bx) ” 
  &&  “ (bx <= 46340) ” 
  &&  “ (1 <= cn) ” 
  &&  “ (cn <= 46340) ” 
  &&  “ (1 <= dn) ” 
  &&  “ (dn <= 46340) ”
  &&  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "n_len" ) )) # Int  |-> lenn)
  **  ((( &( "i" ) )) # Int  |-> sn)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> bx)
  **  ((( &( "c" ) )) # Int  |-> cn)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p144_simplify_safety_wit_31 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (i: Z) ,
  “ (0 <= (lenx + 1 )) ” 
  &&  “ (i < lenn) ” 
  &&  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ (0 < sn) ” 
  &&  “ (sn < lenn) ” 
  &&  “ (dn = (parse_digits ((sublist ((sn + 1 )) (lenn) (ln))))) ” 
  &&  “ forall (k: Z) , (((sn < k) /\ (k < lenn)) -> ((48 <= (Znth (k) (ln) (0))) /\ ((Znth (k) (ln) (0)) <= 57))) ” 
  &&  “ ((sn + 1 ) <= i) ” 
  &&  “ (i <= lenn) ” 
  &&  “ (d = (parse_digits ((sublist ((sn + 1 )) (i) (ln))))) ” 
  &&  “ (0 <= d) ” 
  &&  “ (d <= dn) ” 
  &&  “ (1 <= ax) ” 
  &&  “ (ax <= 46340) ” 
  &&  “ (1 <= bx) ” 
  &&  “ (bx <= 46340) ” 
  &&  “ (1 <= cn) ” 
  &&  “ (cn <= 46340) ” 
  &&  “ (1 <= dn) ” 
  &&  “ (dn <= 46340) ”
  &&  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "n_len" ) )) # Int  |-> lenn)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> bx)
  **  ((( &( "c" ) )) # Int  |-> cn)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
|--
  “ (((d * 10 ) + ((Znth i (app (ln) ((cons (0) (nil)))) 0) - 48 ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((d * 10 ) + ((Znth i (app (ln) ((cons (0) (nil)))) 0) - 48 ) )) ”
.

Definition p144_simplify_safety_wit_32 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (i: Z) ,
  “ (0 <= (lenx + 1 )) ” 
  &&  “ (i < lenn) ” 
  &&  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ (0 < sn) ” 
  &&  “ (sn < lenn) ” 
  &&  “ (dn = (parse_digits ((sublist ((sn + 1 )) (lenn) (ln))))) ” 
  &&  “ forall (k: Z) , (((sn < k) /\ (k < lenn)) -> ((48 <= (Znth (k) (ln) (0))) /\ ((Znth (k) (ln) (0)) <= 57))) ” 
  &&  “ ((sn + 1 ) <= i) ” 
  &&  “ (i <= lenn) ” 
  &&  “ (d = (parse_digits ((sublist ((sn + 1 )) (i) (ln))))) ” 
  &&  “ (0 <= d) ” 
  &&  “ (d <= dn) ” 
  &&  “ (1 <= ax) ” 
  &&  “ (ax <= 46340) ” 
  &&  “ (1 <= bx) ” 
  &&  “ (bx <= 46340) ” 
  &&  “ (1 <= cn) ” 
  &&  “ (cn <= 46340) ” 
  &&  “ (1 <= dn) ” 
  &&  “ (dn <= 46340) ”
  &&  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "n_len" ) )) # Int  |-> lenn)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> bx)
  **  ((( &( "c" ) )) # Int  |-> cn)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
|--
  “ (((Znth i (app (ln) ((cons (0) (nil)))) 0) - 48 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth i (app (ln) ((cons (0) (nil)))) 0) - 48 )) ”
.

Definition p144_simplify_safety_wit_33 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (i: Z) ,
  “ (i < lenn) ” 
  &&  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ (0 < sn) ” 
  &&  “ (sn < lenn) ” 
  &&  “ (dn = (parse_digits ((sublist ((sn + 1 )) (lenn) (ln))))) ” 
  &&  “ forall (k: Z) , (((sn < k) /\ (k < lenn)) -> ((48 <= (Znth (k) (ln) (0))) /\ ((Znth (k) (ln) (0)) <= 57))) ” 
  &&  “ ((sn + 1 ) <= i) ” 
  &&  “ (i <= lenn) ” 
  &&  “ (d = (parse_digits ((sublist ((sn + 1 )) (i) (ln))))) ” 
  &&  “ (0 <= d) ” 
  &&  “ (d <= dn) ” 
  &&  “ (1 <= ax) ” 
  &&  “ (ax <= 46340) ” 
  &&  “ (1 <= bx) ” 
  &&  “ (bx <= 46340) ” 
  &&  “ (1 <= cn) ” 
  &&  “ (cn <= 46340) ” 
  &&  “ (1 <= dn) ” 
  &&  “ (dn <= 46340) ”
  &&  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "n_len" ) )) # Int  |-> lenn)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> bx)
  **  ((( &( "c" ) )) # Int  |-> cn)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
|--
  “ ((d * 10 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (d * 10 )) ”
.

Definition p144_simplify_safety_wit_34 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (i: Z) ,
  “ (i < lenn) ” 
  &&  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ (0 < sn) ” 
  &&  “ (sn < lenn) ” 
  &&  “ (dn = (parse_digits ((sublist ((sn + 1 )) (lenn) (ln))))) ” 
  &&  “ forall (k: Z) , (((sn < k) /\ (k < lenn)) -> ((48 <= (Znth (k) (ln) (0))) /\ ((Znth (k) (ln) (0)) <= 57))) ” 
  &&  “ ((sn + 1 ) <= i) ” 
  &&  “ (i <= lenn) ” 
  &&  “ (d = (parse_digits ((sublist ((sn + 1 )) (i) (ln))))) ” 
  &&  “ (0 <= d) ” 
  &&  “ (d <= dn) ” 
  &&  “ (1 <= ax) ” 
  &&  “ (ax <= 46340) ” 
  &&  “ (1 <= bx) ” 
  &&  “ (bx <= 46340) ” 
  &&  “ (1 <= cn) ” 
  &&  “ (cn <= 46340) ” 
  &&  “ (1 <= dn) ” 
  &&  “ (dn <= 46340) ”
  &&  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "n_len" ) )) # Int  |-> lenn)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> bx)
  **  ((( &( "c" ) )) # Int  |-> cn)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p144_simplify_safety_wit_35 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (i: Z) ,
  “ (0 <= (lenx + 1 )) ” 
  &&  “ (i < lenn) ” 
  &&  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ (0 < sn) ” 
  &&  “ (sn < lenn) ” 
  &&  “ (dn = (parse_digits ((sublist ((sn + 1 )) (lenn) (ln))))) ” 
  &&  “ forall (k: Z) , (((sn < k) /\ (k < lenn)) -> ((48 <= (Znth (k) (ln) (0))) /\ ((Znth (k) (ln) (0)) <= 57))) ” 
  &&  “ ((sn + 1 ) <= i) ” 
  &&  “ (i <= lenn) ” 
  &&  “ (d = (parse_digits ((sublist ((sn + 1 )) (i) (ln))))) ” 
  &&  “ (0 <= d) ” 
  &&  “ (d <= dn) ” 
  &&  “ (1 <= ax) ” 
  &&  “ (ax <= 46340) ” 
  &&  “ (1 <= bx) ” 
  &&  “ (bx <= 46340) ” 
  &&  “ (1 <= cn) ” 
  &&  “ (cn <= 46340) ” 
  &&  “ (1 <= dn) ” 
  &&  “ (dn <= 46340) ”
  &&  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "n_len" ) )) # Int  |-> lenn)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> bx)
  **  ((( &( "c" ) )) # Int  |-> cn)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
|--
  “ (48 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 48) ”
.

Definition p144_simplify_safety_wit_36 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (i: Z) ,
  “ (0 <= (lenx + 1 )) ” 
  &&  “ (i < lenn) ” 
  &&  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ (0 < sn) ” 
  &&  “ (sn < lenn) ” 
  &&  “ (dn = (parse_digits ((sublist ((sn + 1 )) (lenn) (ln))))) ” 
  &&  “ forall (k: Z) , (((sn < k) /\ (k < lenn)) -> ((48 <= (Znth (k) (ln) (0))) /\ ((Znth (k) (ln) (0)) <= 57))) ” 
  &&  “ ((sn + 1 ) <= i) ” 
  &&  “ (i <= lenn) ” 
  &&  “ (d = (parse_digits ((sublist ((sn + 1 )) (i) (ln))))) ” 
  &&  “ (0 <= d) ” 
  &&  “ (d <= dn) ” 
  &&  “ (1 <= ax) ” 
  &&  “ (ax <= 46340) ” 
  &&  “ (1 <= bx) ” 
  &&  “ (bx <= 46340) ” 
  &&  “ (1 <= cn) ” 
  &&  “ (cn <= 46340) ” 
  &&  “ (1 <= dn) ” 
  &&  “ (dn <= 46340) ”
  &&  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "n_len" ) )) # Int  |-> lenn)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> bx)
  **  ((( &( "c" ) )) # Int  |-> cn)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "d" ) )) # Int  |-> ((d * 10 ) + ((Znth i (app (ln) ((cons (0) (nil)))) 0) - 48 ) ))
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p144_simplify_safety_wit_37 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (i: Z) ,
  “ (i = lenn) ” 
  &&  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ (1 <= ax) ” 
  &&  “ (ax <= 46340) ” 
  &&  “ (1 <= bx) ” 
  &&  “ (bx <= 46340) ” 
  &&  “ (1 <= cn) ” 
  &&  “ (cn <= 46340) ” 
  &&  “ (1 <= dn) ” 
  &&  “ (dn <= 46340) ”
  &&  ((( &( "product_num" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "n_len" ) )) # Int  |-> lenn)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> bx)
  **  ((( &( "c" ) )) # Int  |-> cn)
  **  ((( &( "d" ) )) # Int  |-> dn)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
|--
  “ ((ax * cn ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (ax * cn )) ”
.

Definition p144_simplify_safety_wit_38 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (i: Z) ,
  “ (i = lenn) ” 
  &&  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ (1 <= ax) ” 
  &&  “ (ax <= 46340) ” 
  &&  “ (1 <= bx) ” 
  &&  “ (bx <= 46340) ” 
  &&  “ (1 <= cn) ” 
  &&  “ (cn <= 46340) ” 
  &&  “ (1 <= dn) ” 
  &&  “ (dn <= 46340) ”
  &&  ((( &( "product_den" ) )) # Int  |->_)
  **  ((( &( "product_num" ) )) # Int  |-> (ax * cn ))
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "n_len" ) )) # Int  |-> lenn)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> bx)
  **  ((( &( "c" ) )) # Int  |-> cn)
  **  ((( &( "d" ) )) # Int  |-> dn)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
|--
  “ ((bx * dn ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (bx * dn )) ”
.

Definition p144_simplify_safety_wit_39 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (i: Z) (product_num: Z) (product_den: Z) ,
  “ (i = lenn) ” 
  &&  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ (product_num = (ax * cn )) ” 
  &&  “ (product_den = (bx * dn )) ” 
  &&  “ (0 < product_den) ”
  &&  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "n_len" ) )) # Int  |-> lenn)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> bx)
  **  ((( &( "c" ) )) # Int  |-> cn)
  **  ((( &( "d" ) )) # Int  |-> dn)
  **  ((( &( "product_num" ) )) # Int  |-> product_num)
  **  ((( &( "product_den" ) )) # Int  |-> product_den)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
|--
  “ ((product_num <> (INT_MIN)) \/ (product_den <> (-1))) ” 
  &&  “ (product_den <> 0) ”
.

Definition p144_simplify_safety_wit_40 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (i: Z) (product_num: Z) (product_den: Z) ,
  “ (i = lenn) ” 
  &&  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ (product_num = (ax * cn )) ” 
  &&  “ (product_den = (bx * dn )) ” 
  &&  “ (0 < product_den) ”
  &&  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "n_len" ) )) # Int  |-> lenn)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> bx)
  **  ((( &( "c" ) )) # Int  |-> cn)
  **  ((( &( "d" ) )) # Int  |-> dn)
  **  ((( &( "product_num" ) )) # Int  |-> product_num)
  **  ((( &( "product_den" ) )) # Int  |-> product_den)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p144_simplify_safety_wit_41 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (i: Z) (product_num: Z) (product_den: Z) ,
  “ ((product_num % ( product_den ) ) = 0) ” 
  &&  “ (i = lenn) ” 
  &&  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ (product_num = (ax * cn )) ” 
  &&  “ (product_den = (bx * dn )) ” 
  &&  “ (0 < product_den) ”
  &&  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "n_len" ) )) # Int  |-> lenn)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> bx)
  **  ((( &( "c" ) )) # Int  |-> cn)
  **  ((( &( "d" ) )) # Int  |-> dn)
  **  ((( &( "product_num" ) )) # Int  |-> product_num)
  **  ((( &( "product_den" ) )) # Int  |-> product_den)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p144_simplify_safety_wit_42 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (i: Z) (product_num: Z) (product_den: Z) ,
  “ ((product_num % ( product_den ) ) <> 0) ” 
  &&  “ (i = lenn) ” 
  &&  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ (product_num = (ax * cn )) ” 
  &&  “ (product_den = (bx * dn )) ” 
  &&  “ (0 < product_den) ”
  &&  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "n_len" ) )) # Int  |-> lenn)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> bx)
  **  ((( &( "c" ) )) # Int  |-> cn)
  **  ((( &( "d" ) )) # Int  |-> dn)
  **  ((( &( "product_num" ) )) # Int  |-> product_num)
  **  ((( &( "product_den" ) )) # Int  |-> product_den)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p144_simplify_entail_wit_1 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (retval: Z) ,
  “ (retval = lenx) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenx)) -> ((Znth (k_3) (lx) (0)) <> 0)) ” 
  &&  “ (0 <= (lenn + 1 )) ” 
  &&  “ (0 <= lenx) ” 
  &&  “ (lenx < INT_MAX) ” 
  &&  “ (0 <= lenn) ” 
  &&  “ (lenn < INT_MAX) ” 
  &&  “ (0 <= lenx) ” 
  &&  “ (lenx < INT_MAX) ” 
  &&  “ (0 <= lenn) ” 
  &&  “ (lenn < INT_MAX) ” 
  &&  “ ((Zlength (lx)) = lenx) ” 
  &&  “ ((Zlength (ln)) = lenn) ” 
  &&  “ forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < lenx)) -> ((Znth (k_4) (lx) (0)) <> 0)) ” 
  &&  “ forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < lenn)) -> ((Znth (k_5) (ln) (0)) <> 0)) ” 
  &&  “ (problem_144_pre lx ln ) ” 
  &&  “ (ascii_range lx ) ” 
  &&  “ (ascii_range ln ) ” 
  &&  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ forall (k_6: Z) , (((0 <= k_6) /\ (k_6 < lenx)) -> ((Znth (k_6) (lx) (0)) <> 0)) ” 
  &&  “ forall (k_7: Z) , (((0 <= k_7) /\ (k_7 < lenn)) -> ((Znth (k_7) (ln) (0)) <> 0)) ”
  &&  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
  **  ((( &( "x_len" ) )) # Int  |-> retval)
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
|--
  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ (0 < sx) ” 
  &&  “ (sx < lenx) ” 
  &&  “ ((Znth (sx) (lx) (0)) = 47) ” 
  &&  “ (ax = (parse_digits ((sublist (0) (sx) (lx))))) ” 
  &&  “ (bx = (parse_digits ((sublist ((sx + 1 )) (lenx) (lx))))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < sx)) -> ((48 <= (Znth (k) (lx) (0))) /\ ((Znth (k) (lx) (0)) <= 57))) ” 
  &&  “ forall (k_2: Z) , (((sx < k_2) /\ (k_2 < lenx)) -> ((48 <= (Znth (k_2) (lx) (0))) /\ ((Znth (k_2) (lx) (0)) <= 57))) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= sx) ” 
  &&  “ (0 = (parse_digits ((sublist (0) (0) (lx))))) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= ax) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (1 <= ax) ” 
  &&  “ (ax <= 46340) ” 
  &&  “ (1 <= bx) ” 
  &&  “ (bx <= 46340) ” 
  &&  “ (1 <= cn) ” 
  &&  “ (cn <= 46340) ” 
  &&  “ (1 <= dn) ” 
  &&  “ (dn <= 46340) ”
  &&  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
.

Definition p144_simplify_entail_wit_2 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (b: Z) (a: Z) (i: Z) ,
  “ ((Znth i (app (lx) ((cons (0) (nil)))) 0) <> 47) ” 
  &&  “ (0 <= (lenn + 1 )) ” 
  &&  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ (0 < sx) ” 
  &&  “ (sx < lenx) ” 
  &&  “ ((Znth (sx) (lx) (0)) = 47) ” 
  &&  “ (ax = (parse_digits ((sublist (0) (sx) (lx))))) ” 
  &&  “ (bx = (parse_digits ((sublist ((sx + 1 )) (lenx) (lx))))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < sx)) -> ((48 <= (Znth (k) (lx) (0))) /\ ((Znth (k) (lx) (0)) <= 57))) ” 
  &&  “ forall (k_2: Z) , (((sx < k_2) /\ (k_2 < lenx)) -> ((48 <= (Znth (k_2) (lx) (0))) /\ ((Znth (k_2) (lx) (0)) <= 57))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= sx) ” 
  &&  “ (a = (parse_digits ((sublist (0) (i) (lx))))) ” 
  &&  “ (0 <= a) ” 
  &&  “ (a <= ax) ” 
  &&  “ (b = 0) ” 
  &&  “ (c = 0) ” 
  &&  “ (d = 0) ” 
  &&  “ (1 <= ax) ” 
  &&  “ (ax <= 46340) ” 
  &&  “ (1 <= bx) ” 
  &&  “ (bx <= 46340) ” 
  &&  “ (1 <= cn) ” 
  &&  “ (cn <= 46340) ” 
  &&  “ (1 <= dn) ” 
  &&  “ (dn <= 46340) ”
  &&  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
|--
  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ (0 < sx) ” 
  &&  “ (sx < lenx) ” 
  &&  “ ((Znth (sx) (lx) (0)) = 47) ” 
  &&  “ (ax = (parse_digits ((sublist (0) (sx) (lx))))) ” 
  &&  “ (bx = (parse_digits ((sublist ((sx + 1 )) (lenx) (lx))))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < sx)) -> ((48 <= (Znth (k) (lx) (0))) /\ ((Znth (k) (lx) (0)) <= 57))) ” 
  &&  “ forall (k_2: Z) , (((sx < k_2) /\ (k_2 < lenx)) -> ((48 <= (Znth (k_2) (lx) (0))) /\ ((Znth (k_2) (lx) (0)) <= 57))) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= sx) ” 
  &&  “ (((a * 10 ) + ((Znth i (app (lx) ((cons (0) (nil)))) 0) - 48 ) ) = (parse_digits ((sublist (0) ((i + 1 )) (lx))))) ” 
  &&  “ (0 <= ((a * 10 ) + ((Znth i (app (lx) ((cons (0) (nil)))) 0) - 48 ) )) ” 
  &&  “ (((a * 10 ) + ((Znth i (app (lx) ((cons (0) (nil)))) 0) - 48 ) ) <= ax) ” 
  &&  “ (b = 0) ” 
  &&  “ (c = 0) ” 
  &&  “ (d = 0) ” 
  &&  “ (1 <= ax) ” 
  &&  “ (ax <= 46340) ” 
  &&  “ (1 <= bx) ” 
  &&  “ (bx <= 46340) ” 
  &&  “ (1 <= cn) ” 
  &&  “ (cn <= 46340) ” 
  &&  “ (1 <= dn) ” 
  &&  “ (dn <= 46340) ”
  &&  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
.

Definition p144_simplify_entail_wit_3 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (b: Z) (a: Z) (i: Z) ,
  “ ((Znth i (app (lx) ((cons (0) (nil)))) 0) = 47) ” 
  &&  “ (0 <= (lenn + 1 )) ” 
  &&  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ (0 < sx) ” 
  &&  “ (sx < lenx) ” 
  &&  “ ((Znth (sx) (lx) (0)) = 47) ” 
  &&  “ (ax = (parse_digits ((sublist (0) (sx) (lx))))) ” 
  &&  “ (bx = (parse_digits ((sublist ((sx + 1 )) (lenx) (lx))))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < sx)) -> ((48 <= (Znth (k) (lx) (0))) /\ ((Znth (k) (lx) (0)) <= 57))) ” 
  &&  “ forall (k_2: Z) , (((sx < k_2) /\ (k_2 < lenx)) -> ((48 <= (Znth (k_2) (lx) (0))) /\ ((Znth (k_2) (lx) (0)) <= 57))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= sx) ” 
  &&  “ (a = (parse_digits ((sublist (0) (i) (lx))))) ” 
  &&  “ (0 <= a) ” 
  &&  “ (a <= ax) ” 
  &&  “ (b = 0) ” 
  &&  “ (c = 0) ” 
  &&  “ (d = 0) ” 
  &&  “ (1 <= ax) ” 
  &&  “ (ax <= 46340) ” 
  &&  “ (1 <= bx) ” 
  &&  “ (bx <= 46340) ” 
  &&  “ (1 <= cn) ” 
  &&  “ (cn <= 46340) ” 
  &&  “ (1 <= dn) ” 
  &&  “ (dn <= 46340) ”
  &&  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
|--
  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ (bx = (parse_digits ((sublist ((sx + 1 )) (lenx) (lx))))) ” 
  &&  “ (1 <= ax) ” 
  &&  “ (ax <= 46340) ” 
  &&  “ (1 <= bx) ” 
  &&  “ (bx <= 46340) ” 
  &&  “ (1 <= cn) ” 
  &&  “ (cn <= 46340) ” 
  &&  “ (1 <= dn) ” 
  &&  “ (dn <= 46340) ” 
  &&  “ (b = 0) ” 
  &&  “ (c = 0) ” 
  &&  “ (d = 0) ”
  &&  ((( &( "i" ) )) # Int  |-> sx)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
.

Definition p144_simplify_entail_wit_4 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (b: Z) (c: Z) (d: Z) ,
  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ (bx = (parse_digits ((sublist ((sx + 1 )) (lenx) (lx))))) ” 
  &&  “ (1 <= ax) ” 
  &&  “ (ax <= 46340) ” 
  &&  “ (1 <= bx) ” 
  &&  “ (bx <= 46340) ” 
  &&  “ (1 <= cn) ” 
  &&  “ (cn <= 46340) ” 
  &&  “ (1 <= dn) ” 
  &&  “ (dn <= 46340) ” 
  &&  “ (b = 0) ” 
  &&  “ (c = 0) ” 
  &&  “ (d = 0) ”
  &&  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
|--
  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ ((sx + 1 ) = (sx + 1 )) ” 
  &&  “ (bx = (parse_digits ((sublist ((sx + 1 )) (lenx) (lx))))) ” 
  &&  “ (0 < sx) ” 
  &&  “ (sx < lenx) ” 
  &&  “ forall (k: Z) , (((sx < k) /\ (k < lenx)) -> ((48 <= (Znth (k) (lx) (0))) /\ ((Znth (k) (lx) (0)) <= 57))) ” 
  &&  “ (b = 0) ” 
  &&  “ (c = 0) ” 
  &&  “ (d = 0) ” 
  &&  “ (1 <= ax) ” 
  &&  “ (ax <= 46340) ” 
  &&  “ (1 <= bx) ” 
  &&  “ (bx <= 46340) ” 
  &&  “ (1 <= cn) ” 
  &&  “ (cn <= 46340) ” 
  &&  “ (1 <= dn) ” 
  &&  “ (dn <= 46340) ”
  &&  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
.

Definition p144_simplify_entail_wit_5 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (i: Z) (b: Z) (c: Z) (d: Z) ,
  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ ((sx + 1 ) = i) ” 
  &&  “ (bx = (parse_digits ((sublist ((sx + 1 )) (lenx) (lx))))) ” 
  &&  “ (0 < sx) ” 
  &&  “ (sx < lenx) ” 
  &&  “ forall (k_2: Z) , (((sx < k_2) /\ (k_2 < lenx)) -> ((48 <= (Znth (k_2) (lx) (0))) /\ ((Znth (k_2) (lx) (0)) <= 57))) ” 
  &&  “ (b = 0) ” 
  &&  “ (c = 0) ” 
  &&  “ (d = 0) ” 
  &&  “ (1 <= ax) ” 
  &&  “ (ax <= 46340) ” 
  &&  “ (1 <= bx) ” 
  &&  “ (bx <= 46340) ” 
  &&  “ (1 <= cn) ” 
  &&  “ (cn <= 46340) ” 
  &&  “ (1 <= dn) ” 
  &&  “ (dn <= 46340) ”
  &&  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
|--
  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ (0 < sx) ” 
  &&  “ (sx < lenx) ” 
  &&  “ (bx = (parse_digits ((sublist ((sx + 1 )) (lenx) (lx))))) ” 
  &&  “ forall (k: Z) , (((sx < k) /\ (k < lenx)) -> ((48 <= (Znth (k) (lx) (0))) /\ ((Znth (k) (lx) (0)) <= 57))) ” 
  &&  “ ((sx + 1 ) <= i) ” 
  &&  “ (i <= lenx) ” 
  &&  “ (b = (parse_digits ((sublist ((sx + 1 )) (i) (lx))))) ” 
  &&  “ (0 <= b) ” 
  &&  “ (b <= bx) ” 
  &&  “ (c = 0) ” 
  &&  “ (d = 0) ” 
  &&  “ (1 <= ax) ” 
  &&  “ (ax <= 46340) ” 
  &&  “ (1 <= bx) ” 
  &&  “ (bx <= 46340) ” 
  &&  “ (1 <= cn) ” 
  &&  “ (cn <= 46340) ” 
  &&  “ (1 <= dn) ” 
  &&  “ (dn <= 46340) ”
  &&  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
.

Definition p144_simplify_entail_wit_6 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (b: Z) (i: Z) ,
  “ (0 <= (lenn + 1 )) ” 
  &&  “ (i < lenx) ” 
  &&  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ (0 < sx) ” 
  &&  “ (sx < lenx) ” 
  &&  “ (bx = (parse_digits ((sublist ((sx + 1 )) (lenx) (lx))))) ” 
  &&  “ forall (k: Z) , (((sx < k) /\ (k < lenx)) -> ((48 <= (Znth (k) (lx) (0))) /\ ((Znth (k) (lx) (0)) <= 57))) ” 
  &&  “ ((sx + 1 ) <= i) ” 
  &&  “ (i <= lenx) ” 
  &&  “ (b = (parse_digits ((sublist ((sx + 1 )) (i) (lx))))) ” 
  &&  “ (0 <= b) ” 
  &&  “ (b <= bx) ” 
  &&  “ (c = 0) ” 
  &&  “ (d = 0) ” 
  &&  “ (1 <= ax) ” 
  &&  “ (ax <= 46340) ” 
  &&  “ (1 <= bx) ” 
  &&  “ (bx <= 46340) ” 
  &&  “ (1 <= cn) ” 
  &&  “ (cn <= 46340) ” 
  &&  “ (1 <= dn) ” 
  &&  “ (dn <= 46340) ”
  &&  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
|--
  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ (0 < sx) ” 
  &&  “ (sx < lenx) ” 
  &&  “ (bx = (parse_digits ((sublist ((sx + 1 )) (lenx) (lx))))) ” 
  &&  “ forall (k: Z) , (((sx < k) /\ (k < lenx)) -> ((48 <= (Znth (k) (lx) (0))) /\ ((Znth (k) (lx) (0)) <= 57))) ” 
  &&  “ ((sx + 1 ) <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= lenx) ” 
  &&  “ (((b * 10 ) + ((Znth i (app (lx) ((cons (0) (nil)))) 0) - 48 ) ) = (parse_digits ((sublist ((sx + 1 )) ((i + 1 )) (lx))))) ” 
  &&  “ (0 <= ((b * 10 ) + ((Znth i (app (lx) ((cons (0) (nil)))) 0) - 48 ) )) ” 
  &&  “ (((b * 10 ) + ((Znth i (app (lx) ((cons (0) (nil)))) 0) - 48 ) ) <= bx) ” 
  &&  “ (c = 0) ” 
  &&  “ (d = 0) ” 
  &&  “ (1 <= ax) ” 
  &&  “ (ax <= 46340) ” 
  &&  “ (1 <= bx) ” 
  &&  “ (bx <= 46340) ” 
  &&  “ (1 <= cn) ” 
  &&  “ (cn <= 46340) ” 
  &&  “ (1 <= dn) ” 
  &&  “ (dn <= 46340) ”
  &&  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
.

Definition p144_simplify_entail_wit_7 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (b: Z) (i: Z) ,
  “ (i >= lenx) ” 
  &&  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ (0 < sx) ” 
  &&  “ (sx < lenx) ” 
  &&  “ (bx = (parse_digits ((sublist ((sx + 1 )) (lenx) (lx))))) ” 
  &&  “ forall (k: Z) , (((sx < k) /\ (k < lenx)) -> ((48 <= (Znth (k) (lx) (0))) /\ ((Znth (k) (lx) (0)) <= 57))) ” 
  &&  “ ((sx + 1 ) <= i) ” 
  &&  “ (i <= lenx) ” 
  &&  “ (b = (parse_digits ((sublist ((sx + 1 )) (i) (lx))))) ” 
  &&  “ (0 <= b) ” 
  &&  “ (b <= bx) ” 
  &&  “ (c = 0) ” 
  &&  “ (d = 0) ” 
  &&  “ (1 <= ax) ” 
  &&  “ (ax <= 46340) ” 
  &&  “ (1 <= bx) ” 
  &&  “ (bx <= 46340) ” 
  &&  “ (1 <= cn) ” 
  &&  “ (cn <= 46340) ” 
  &&  “ (1 <= dn) ” 
  &&  “ (dn <= 46340) ”
  &&  ((( &( "b" ) )) # Int  |-> b)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
|--
  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ (i = lenx) ” 
  &&  “ (c = 0) ” 
  &&  “ (d = 0) ” 
  &&  “ (1 <= ax) ” 
  &&  “ (ax <= 46340) ” 
  &&  “ (1 <= bx) ” 
  &&  “ (bx <= 46340) ” 
  &&  “ (1 <= cn) ” 
  &&  “ (cn <= 46340) ” 
  &&  “ (1 <= dn) ” 
  &&  “ (dn <= 46340) ”
  &&  ((( &( "b" ) )) # Int  |-> bx)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
.

Definition p144_simplify_entail_wit_8 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (i: Z) (c: Z) (d: Z) (retval: Z) ,
  “ (retval = lenn) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenn)) -> ((Znth (k_3) (ln) (0)) <> 0)) ” 
  &&  “ (0 <= (lenx + 1 )) ” 
  &&  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ (i = lenx) ” 
  &&  “ (c = 0) ” 
  &&  “ (d = 0) ” 
  &&  “ (1 <= ax) ” 
  &&  “ (ax <= 46340) ” 
  &&  “ (1 <= bx) ” 
  &&  “ (bx <= 46340) ” 
  &&  “ (1 <= cn) ” 
  &&  “ (cn <= 46340) ” 
  &&  “ (1 <= dn) ” 
  &&  “ (dn <= 46340) ”
  &&  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
  **  ((( &( "n_len" ) )) # Int  |-> retval)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
|--
  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ (0 < sn) ” 
  &&  “ (sn < lenn) ” 
  &&  “ ((Znth (sn) (ln) (0)) = 47) ” 
  &&  “ (cn = (parse_digits ((sublist (0) (sn) (ln))))) ” 
  &&  “ (dn = (parse_digits ((sublist ((sn + 1 )) (lenn) (ln))))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < sn)) -> ((48 <= (Znth (k) (ln) (0))) /\ ((Znth (k) (ln) (0)) <= 57))) ” 
  &&  “ forall (k_2: Z) , (((sn < k_2) /\ (k_2 < lenn)) -> ((48 <= (Znth (k_2) (ln) (0))) /\ ((Znth (k_2) (ln) (0)) <= 57))) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= sn) ” 
  &&  “ (c = (parse_digits ((sublist (0) (0) (ln))))) ” 
  &&  “ (0 <= c) ” 
  &&  “ (c <= cn) ” 
  &&  “ (d = 0) ” 
  &&  “ (1 <= ax) ” 
  &&  “ (ax <= 46340) ” 
  &&  “ (1 <= bx) ” 
  &&  “ (bx <= 46340) ” 
  &&  “ (1 <= cn) ” 
  &&  “ (cn <= 46340) ” 
  &&  “ (1 <= dn) ” 
  &&  “ (dn <= 46340) ”
  &&  ((( &( "n_len" ) )) # Int  |-> lenn)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
.

Definition p144_simplify_entail_wit_9 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (i: Z) ,
  “ ((Znth i (app (ln) ((cons (0) (nil)))) 0) <> 47) ” 
  &&  “ (0 <= (lenx + 1 )) ” 
  &&  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ (0 < sn) ” 
  &&  “ (sn < lenn) ” 
  &&  “ ((Znth (sn) (ln) (0)) = 47) ” 
  &&  “ (cn = (parse_digits ((sublist (0) (sn) (ln))))) ” 
  &&  “ (dn = (parse_digits ((sublist ((sn + 1 )) (lenn) (ln))))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < sn)) -> ((48 <= (Znth (k) (ln) (0))) /\ ((Znth (k) (ln) (0)) <= 57))) ” 
  &&  “ forall (k_2: Z) , (((sn < k_2) /\ (k_2 < lenn)) -> ((48 <= (Znth (k_2) (ln) (0))) /\ ((Znth (k_2) (ln) (0)) <= 57))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= sn) ” 
  &&  “ (c = (parse_digits ((sublist (0) (i) (ln))))) ” 
  &&  “ (0 <= c) ” 
  &&  “ (c <= cn) ” 
  &&  “ (d = 0) ” 
  &&  “ (1 <= ax) ” 
  &&  “ (ax <= 46340) ” 
  &&  “ (1 <= bx) ” 
  &&  “ (bx <= 46340) ” 
  &&  “ (1 <= cn) ” 
  &&  “ (cn <= 46340) ” 
  &&  “ (1 <= dn) ” 
  &&  “ (dn <= 46340) ”
  &&  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
|--
  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ (0 < sn) ” 
  &&  “ (sn < lenn) ” 
  &&  “ ((Znth (sn) (ln) (0)) = 47) ” 
  &&  “ (cn = (parse_digits ((sublist (0) (sn) (ln))))) ” 
  &&  “ (dn = (parse_digits ((sublist ((sn + 1 )) (lenn) (ln))))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < sn)) -> ((48 <= (Znth (k) (ln) (0))) /\ ((Znth (k) (ln) (0)) <= 57))) ” 
  &&  “ forall (k_2: Z) , (((sn < k_2) /\ (k_2 < lenn)) -> ((48 <= (Znth (k_2) (ln) (0))) /\ ((Znth (k_2) (ln) (0)) <= 57))) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= sn) ” 
  &&  “ (((c * 10 ) + ((Znth i (app (ln) ((cons (0) (nil)))) 0) - 48 ) ) = (parse_digits ((sublist (0) ((i + 1 )) (ln))))) ” 
  &&  “ (0 <= ((c * 10 ) + ((Znth i (app (ln) ((cons (0) (nil)))) 0) - 48 ) )) ” 
  &&  “ (((c * 10 ) + ((Znth i (app (ln) ((cons (0) (nil)))) 0) - 48 ) ) <= cn) ” 
  &&  “ (d = 0) ” 
  &&  “ (1 <= ax) ” 
  &&  “ (ax <= 46340) ” 
  &&  “ (1 <= bx) ” 
  &&  “ (bx <= 46340) ” 
  &&  “ (1 <= cn) ” 
  &&  “ (cn <= 46340) ” 
  &&  “ (1 <= dn) ” 
  &&  “ (dn <= 46340) ”
  &&  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
.

Definition p144_simplify_entail_wit_10 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (i: Z) ,
  “ ((Znth i (app (ln) ((cons (0) (nil)))) 0) = 47) ” 
  &&  “ (0 <= (lenx + 1 )) ” 
  &&  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ (0 < sn) ” 
  &&  “ (sn < lenn) ” 
  &&  “ ((Znth (sn) (ln) (0)) = 47) ” 
  &&  “ (cn = (parse_digits ((sublist (0) (sn) (ln))))) ” 
  &&  “ (dn = (parse_digits ((sublist ((sn + 1 )) (lenn) (ln))))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < sn)) -> ((48 <= (Znth (k) (ln) (0))) /\ ((Znth (k) (ln) (0)) <= 57))) ” 
  &&  “ forall (k_2: Z) , (((sn < k_2) /\ (k_2 < lenn)) -> ((48 <= (Znth (k_2) (ln) (0))) /\ ((Znth (k_2) (ln) (0)) <= 57))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= sn) ” 
  &&  “ (c = (parse_digits ((sublist (0) (i) (ln))))) ” 
  &&  “ (0 <= c) ” 
  &&  “ (c <= cn) ” 
  &&  “ (d = 0) ” 
  &&  “ (1 <= ax) ” 
  &&  “ (ax <= 46340) ” 
  &&  “ (1 <= bx) ” 
  &&  “ (bx <= 46340) ” 
  &&  “ (1 <= cn) ” 
  &&  “ (cn <= 46340) ” 
  &&  “ (1 <= dn) ” 
  &&  “ (dn <= 46340) ”
  &&  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
|--
  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ (d = 0) ” 
  &&  “ (dn = (parse_digits ((sublist ((sn + 1 )) (lenn) (ln))))) ” 
  &&  “ (1 <= ax) ” 
  &&  “ (ax <= 46340) ” 
  &&  “ (1 <= bx) ” 
  &&  “ (bx <= 46340) ” 
  &&  “ (1 <= cn) ” 
  &&  “ (cn <= 46340) ” 
  &&  “ (1 <= dn) ” 
  &&  “ (dn <= 46340) ”
  &&  ((( &( "i" ) )) # Int  |-> sn)
  **  ((( &( "c" ) )) # Int  |-> cn)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
.

Definition p144_simplify_entail_wit_11 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) ,
  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ (d = 0) ” 
  &&  “ (dn = (parse_digits ((sublist ((sn + 1 )) (lenn) (ln))))) ” 
  &&  “ (1 <= ax) ” 
  &&  “ (ax <= 46340) ” 
  &&  “ (1 <= bx) ” 
  &&  “ (bx <= 46340) ” 
  &&  “ (1 <= cn) ” 
  &&  “ (cn <= 46340) ” 
  &&  “ (1 <= dn) ” 
  &&  “ (dn <= 46340) ”
  &&  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
|--
  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ ((sn + 1 ) = (sn + 1 )) ” 
  &&  “ (dn = (parse_digits ((sublist ((sn + 1 )) (lenn) (ln))))) ” 
  &&  “ (0 < sn) ” 
  &&  “ (sn < lenn) ” 
  &&  “ forall (k: Z) , (((sn < k) /\ (k < lenn)) -> ((48 <= (Znth (k) (ln) (0))) /\ ((Znth (k) (ln) (0)) <= 57))) ” 
  &&  “ (d = 0) ” 
  &&  “ (1 <= ax) ” 
  &&  “ (ax <= 46340) ” 
  &&  “ (1 <= bx) ” 
  &&  “ (bx <= 46340) ” 
  &&  “ (1 <= cn) ” 
  &&  “ (cn <= 46340) ” 
  &&  “ (1 <= dn) ” 
  &&  “ (dn <= 46340) ”
  &&  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
.

Definition p144_simplify_entail_wit_12 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (i: Z) (d: Z) ,
  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ ((sn + 1 ) = i) ” 
  &&  “ (dn = (parse_digits ((sublist ((sn + 1 )) (lenn) (ln))))) ” 
  &&  “ (0 < sn) ” 
  &&  “ (sn < lenn) ” 
  &&  “ forall (k_2: Z) , (((sn < k_2) /\ (k_2 < lenn)) -> ((48 <= (Znth (k_2) (ln) (0))) /\ ((Znth (k_2) (ln) (0)) <= 57))) ” 
  &&  “ (d = 0) ” 
  &&  “ (1 <= ax) ” 
  &&  “ (ax <= 46340) ” 
  &&  “ (1 <= bx) ” 
  &&  “ (bx <= 46340) ” 
  &&  “ (1 <= cn) ” 
  &&  “ (cn <= 46340) ” 
  &&  “ (1 <= dn) ” 
  &&  “ (dn <= 46340) ”
  &&  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
|--
  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ (0 < sn) ” 
  &&  “ (sn < lenn) ” 
  &&  “ (dn = (parse_digits ((sublist ((sn + 1 )) (lenn) (ln))))) ” 
  &&  “ forall (k: Z) , (((sn < k) /\ (k < lenn)) -> ((48 <= (Znth (k) (ln) (0))) /\ ((Znth (k) (ln) (0)) <= 57))) ” 
  &&  “ ((sn + 1 ) <= i) ” 
  &&  “ (i <= lenn) ” 
  &&  “ (d = (parse_digits ((sublist ((sn + 1 )) (i) (ln))))) ” 
  &&  “ (0 <= d) ” 
  &&  “ (d <= dn) ” 
  &&  “ (1 <= ax) ” 
  &&  “ (ax <= 46340) ” 
  &&  “ (1 <= bx) ” 
  &&  “ (bx <= 46340) ” 
  &&  “ (1 <= cn) ” 
  &&  “ (cn <= 46340) ” 
  &&  “ (1 <= dn) ” 
  &&  “ (dn <= 46340) ”
  &&  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
.

Definition p144_simplify_entail_wit_13 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (i: Z) ,
  “ (0 <= (lenx + 1 )) ” 
  &&  “ (i < lenn) ” 
  &&  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ (0 < sn) ” 
  &&  “ (sn < lenn) ” 
  &&  “ (dn = (parse_digits ((sublist ((sn + 1 )) (lenn) (ln))))) ” 
  &&  “ forall (k: Z) , (((sn < k) /\ (k < lenn)) -> ((48 <= (Znth (k) (ln) (0))) /\ ((Znth (k) (ln) (0)) <= 57))) ” 
  &&  “ ((sn + 1 ) <= i) ” 
  &&  “ (i <= lenn) ” 
  &&  “ (d = (parse_digits ((sublist ((sn + 1 )) (i) (ln))))) ” 
  &&  “ (0 <= d) ” 
  &&  “ (d <= dn) ” 
  &&  “ (1 <= ax) ” 
  &&  “ (ax <= 46340) ” 
  &&  “ (1 <= bx) ” 
  &&  “ (bx <= 46340) ” 
  &&  “ (1 <= cn) ” 
  &&  “ (cn <= 46340) ” 
  &&  “ (1 <= dn) ” 
  &&  “ (dn <= 46340) ”
  &&  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
|--
  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ (0 < sn) ” 
  &&  “ (sn < lenn) ” 
  &&  “ (dn = (parse_digits ((sublist ((sn + 1 )) (lenn) (ln))))) ” 
  &&  “ forall (k: Z) , (((sn < k) /\ (k < lenn)) -> ((48 <= (Znth (k) (ln) (0))) /\ ((Znth (k) (ln) (0)) <= 57))) ” 
  &&  “ ((sn + 1 ) <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= lenn) ” 
  &&  “ (((d * 10 ) + ((Znth i (app (ln) ((cons (0) (nil)))) 0) - 48 ) ) = (parse_digits ((sublist ((sn + 1 )) ((i + 1 )) (ln))))) ” 
  &&  “ (0 <= ((d * 10 ) + ((Znth i (app (ln) ((cons (0) (nil)))) 0) - 48 ) )) ” 
  &&  “ (((d * 10 ) + ((Znth i (app (ln) ((cons (0) (nil)))) 0) - 48 ) ) <= dn) ” 
  &&  “ (1 <= ax) ” 
  &&  “ (ax <= 46340) ” 
  &&  “ (1 <= bx) ” 
  &&  “ (bx <= 46340) ” 
  &&  “ (1 <= cn) ” 
  &&  “ (cn <= 46340) ” 
  &&  “ (1 <= dn) ” 
  &&  “ (dn <= 46340) ”
  &&  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
.

Definition p144_simplify_entail_wit_14 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (i: Z) ,
  “ (i >= lenn) ” 
  &&  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ (0 < sn) ” 
  &&  “ (sn < lenn) ” 
  &&  “ (dn = (parse_digits ((sublist ((sn + 1 )) (lenn) (ln))))) ” 
  &&  “ forall (k: Z) , (((sn < k) /\ (k < lenn)) -> ((48 <= (Znth (k) (ln) (0))) /\ ((Znth (k) (ln) (0)) <= 57))) ” 
  &&  “ ((sn + 1 ) <= i) ” 
  &&  “ (i <= lenn) ” 
  &&  “ (d = (parse_digits ((sublist ((sn + 1 )) (i) (ln))))) ” 
  &&  “ (0 <= d) ” 
  &&  “ (d <= dn) ” 
  &&  “ (1 <= ax) ” 
  &&  “ (ax <= 46340) ” 
  &&  “ (1 <= bx) ” 
  &&  “ (bx <= 46340) ” 
  &&  “ (1 <= cn) ” 
  &&  “ (cn <= 46340) ” 
  &&  “ (1 <= dn) ” 
  &&  “ (dn <= 46340) ”
  &&  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
|--
  “ (i = lenn) ” 
  &&  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ (1 <= ax) ” 
  &&  “ (ax <= 46340) ” 
  &&  “ (1 <= bx) ” 
  &&  “ (bx <= 46340) ” 
  &&  “ (1 <= cn) ” 
  &&  “ (cn <= 46340) ” 
  &&  “ (1 <= dn) ” 
  &&  “ (dn <= 46340) ”
  &&  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "d" ) )) # Int  |-> dn)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
.

Definition p144_simplify_entail_wit_15 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (i: Z) ,
  “ (i = lenn) ” 
  &&  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ (1 <= ax) ” 
  &&  “ (ax <= 46340) ” 
  &&  “ (1 <= bx) ” 
  &&  “ (bx <= 46340) ” 
  &&  “ (1 <= cn) ” 
  &&  “ (cn <= 46340) ” 
  &&  “ (1 <= dn) ” 
  &&  “ (dn <= 46340) ”
  &&  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
|--
  “ (i = lenn) ” 
  &&  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ ((ax * cn ) = (ax * cn )) ” 
  &&  “ ((bx * dn ) = (bx * dn )) ” 
  &&  “ (0 < (bx * dn )) ”
  &&  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
.

Definition p144_simplify_return_wit_1 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (i: Z) (product_num: Z) (product_den: Z) ,
  “ ((product_num % ( product_den ) ) <> 0) ” 
  &&  “ (i = lenn) ” 
  &&  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ (product_num = (ax * cn )) ” 
  &&  “ (product_den = (bx * dn )) ” 
  &&  “ (0 < product_den) ”
  &&  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0)) ” 
  &&  “ (problem_144_spec lx ln 0 ) ”
  &&  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
.

Definition p144_simplify_return_wit_2 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (i: Z) (product_num: Z) (product_den: Z) ,
  “ ((product_num % ( product_den ) ) = 0) ” 
  &&  “ (i = lenn) ” 
  &&  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ (product_num = (ax * cn )) ” 
  &&  “ (product_den = (bx * dn )) ” 
  &&  “ (0 < product_den) ”
  &&  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0)) ” 
  &&  “ (problem_144_spec lx ln 1 ) ”
  &&  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
.

Definition p144_simplify_partial_solve_wit_1_pure := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) ,
  “ (0 <= lenx) ” 
  &&  “ (lenx < INT_MAX) ” 
  &&  “ (0 <= lenn) ” 
  &&  “ (lenn < INT_MAX) ” 
  &&  “ (0 <= lenx) ” 
  &&  “ (lenx < INT_MAX) ” 
  &&  “ (0 <= lenn) ” 
  &&  “ (lenn < INT_MAX) ” 
  &&  “ ((Zlength (lx)) = lenx) ” 
  &&  “ ((Zlength (ln)) = lenn) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenx)) -> ((Znth (k_2) (lx) (0)) <> 0)) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenn)) -> ((Znth (k_3) (ln) (0)) <> 0)) ” 
  &&  “ (problem_144_pre lx ln ) ” 
  &&  “ (ascii_range lx ) ” 
  &&  “ (ascii_range ln ) ” 
  &&  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < lenx)) -> ((Znth (k_4) (lx) (0)) <> 0)) ” 
  &&  “ forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < lenn)) -> ((Znth (k_5) (ln) (0)) <> 0)) ”
  &&  ((( &( "x_len" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "d" ) )) # Int  |-> 0)
  **  ((( &( "c" ) )) # Int  |-> 0)
  **  ((( &( "b" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
|--
  “ (0 <= lenx) ” 
  &&  “ (lenx < INT_MAX) ” 
  &&  “ ((Zlength (lx)) = lenx) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0)) ”
.

Definition p144_simplify_partial_solve_wit_1_aux := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) ,
  “ (0 <= lenx) ” 
  &&  “ (lenx < INT_MAX) ” 
  &&  “ (0 <= lenn) ” 
  &&  “ (lenn < INT_MAX) ” 
  &&  “ (0 <= lenx) ” 
  &&  “ (lenx < INT_MAX) ” 
  &&  “ (0 <= lenn) ” 
  &&  “ (lenn < INT_MAX) ” 
  &&  “ ((Zlength (lx)) = lenx) ” 
  &&  “ ((Zlength (ln)) = lenn) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenx)) -> ((Znth (k_2) (lx) (0)) <> 0)) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenn)) -> ((Znth (k_3) (ln) (0)) <> 0)) ” 
  &&  “ (problem_144_pre lx ln ) ” 
  &&  “ (ascii_range lx ) ” 
  &&  “ (ascii_range ln ) ” 
  &&  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < lenx)) -> ((Znth (k_4) (lx) (0)) <> 0)) ” 
  &&  “ forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < lenn)) -> ((Znth (k_5) (ln) (0)) <> 0)) ”
  &&  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
|--
  “ (0 <= lenx) ” 
  &&  “ (lenx < INT_MAX) ” 
  &&  “ ((Zlength (lx)) = lenx) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0)) ” 
  &&  “ (0 <= (lenn + 1 )) ” 
  &&  “ (0 <= lenx) ” 
  &&  “ (lenx < INT_MAX) ” 
  &&  “ (0 <= lenn) ” 
  &&  “ (lenn < INT_MAX) ” 
  &&  “ (0 <= lenx) ” 
  &&  “ (lenx < INT_MAX) ” 
  &&  “ (0 <= lenn) ” 
  &&  “ (lenn < INT_MAX) ” 
  &&  “ ((Zlength (lx)) = lenx) ” 
  &&  “ ((Zlength (ln)) = lenn) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenx)) -> ((Znth (k_2) (lx) (0)) <> 0)) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenn)) -> ((Znth (k_3) (ln) (0)) <> 0)) ” 
  &&  “ (problem_144_pre lx ln ) ” 
  &&  “ (ascii_range lx ) ” 
  &&  “ (ascii_range ln ) ” 
  &&  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < lenx)) -> ((Znth (k_4) (lx) (0)) <> 0)) ” 
  &&  “ forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < lenn)) -> ((Znth (k_5) (ln) (0)) <> 0)) ”
  &&  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
.

Definition p144_simplify_partial_solve_wit_1 := p144_simplify_partial_solve_wit_1_pure -> p144_simplify_partial_solve_wit_1_aux.

Definition p144_simplify_partial_solve_wit_2 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (b: Z) (a: Z) (i: Z) ,
  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ (0 < sx) ” 
  &&  “ (sx < lenx) ” 
  &&  “ ((Znth (sx) (lx) (0)) = 47) ” 
  &&  “ (ax = (parse_digits ((sublist (0) (sx) (lx))))) ” 
  &&  “ (bx = (parse_digits ((sublist ((sx + 1 )) (lenx) (lx))))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < sx)) -> ((48 <= (Znth (k) (lx) (0))) /\ ((Znth (k) (lx) (0)) <= 57))) ” 
  &&  “ forall (k_2: Z) , (((sx < k_2) /\ (k_2 < lenx)) -> ((48 <= (Znth (k_2) (lx) (0))) /\ ((Znth (k_2) (lx) (0)) <= 57))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= sx) ” 
  &&  “ (a = (parse_digits ((sublist (0) (i) (lx))))) ” 
  &&  “ (0 <= a) ” 
  &&  “ (a <= ax) ” 
  &&  “ (b = 0) ” 
  &&  “ (c = 0) ” 
  &&  “ (d = 0) ” 
  &&  “ (1 <= ax) ” 
  &&  “ (ax <= 46340) ” 
  &&  “ (1 <= bx) ” 
  &&  “ (bx <= 46340) ” 
  &&  “ (1 <= cn) ” 
  &&  “ (cn <= 46340) ” 
  &&  “ (1 <= dn) ” 
  &&  “ (dn <= 46340) ”
  &&  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
|--
  “ (0 <= (lenn + 1 )) ” 
  &&  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ (0 < sx) ” 
  &&  “ (sx < lenx) ” 
  &&  “ ((Znth (sx) (lx) (0)) = 47) ” 
  &&  “ (ax = (parse_digits ((sublist (0) (sx) (lx))))) ” 
  &&  “ (bx = (parse_digits ((sublist ((sx + 1 )) (lenx) (lx))))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < sx)) -> ((48 <= (Znth (k) (lx) (0))) /\ ((Znth (k) (lx) (0)) <= 57))) ” 
  &&  “ forall (k_2: Z) , (((sx < k_2) /\ (k_2 < lenx)) -> ((48 <= (Znth (k_2) (lx) (0))) /\ ((Znth (k_2) (lx) (0)) <= 57))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= sx) ” 
  &&  “ (a = (parse_digits ((sublist (0) (i) (lx))))) ” 
  &&  “ (0 <= a) ” 
  &&  “ (a <= ax) ” 
  &&  “ (b = 0) ” 
  &&  “ (c = 0) ” 
  &&  “ (d = 0) ” 
  &&  “ (1 <= ax) ” 
  &&  “ (ax <= 46340) ” 
  &&  “ (1 <= bx) ” 
  &&  “ (bx <= 46340) ” 
  &&  “ (1 <= cn) ” 
  &&  “ (cn <= 46340) ” 
  &&  “ (1 <= dn) ” 
  &&  “ (dn <= 46340) ”
  &&  (((x_pre + (i * sizeof(CHAR) ) )) # Char  |-> (Znth i (app (lx) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i x_pre i 0 (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
.

Definition p144_simplify_partial_solve_wit_3 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (b: Z) (a: Z) (i: Z) ,
  “ ((Znth i (app (lx) ((cons (0) (nil)))) 0) <> 47) ” 
  &&  “ (0 <= (lenn + 1 )) ” 
  &&  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ (0 < sx) ” 
  &&  “ (sx < lenx) ” 
  &&  “ ((Znth (sx) (lx) (0)) = 47) ” 
  &&  “ (ax = (parse_digits ((sublist (0) (sx) (lx))))) ” 
  &&  “ (bx = (parse_digits ((sublist ((sx + 1 )) (lenx) (lx))))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < sx)) -> ((48 <= (Znth (k) (lx) (0))) /\ ((Znth (k) (lx) (0)) <= 57))) ” 
  &&  “ forall (k_2: Z) , (((sx < k_2) /\ (k_2 < lenx)) -> ((48 <= (Znth (k_2) (lx) (0))) /\ ((Znth (k_2) (lx) (0)) <= 57))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= sx) ” 
  &&  “ (a = (parse_digits ((sublist (0) (i) (lx))))) ” 
  &&  “ (0 <= a) ” 
  &&  “ (a <= ax) ” 
  &&  “ (b = 0) ” 
  &&  “ (c = 0) ” 
  &&  “ (d = 0) ” 
  &&  “ (1 <= ax) ” 
  &&  “ (ax <= 46340) ” 
  &&  “ (1 <= bx) ” 
  &&  “ (bx <= 46340) ” 
  &&  “ (1 <= cn) ” 
  &&  “ (cn <= 46340) ” 
  &&  “ (1 <= dn) ” 
  &&  “ (dn <= 46340) ”
  &&  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
|--
  “ ((Znth i (app (lx) ((cons (0) (nil)))) 0) <> 47) ” 
  &&  “ (0 <= (lenn + 1 )) ” 
  &&  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ (0 < sx) ” 
  &&  “ (sx < lenx) ” 
  &&  “ ((Znth (sx) (lx) (0)) = 47) ” 
  &&  “ (ax = (parse_digits ((sublist (0) (sx) (lx))))) ” 
  &&  “ (bx = (parse_digits ((sublist ((sx + 1 )) (lenx) (lx))))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < sx)) -> ((48 <= (Znth (k) (lx) (0))) /\ ((Znth (k) (lx) (0)) <= 57))) ” 
  &&  “ forall (k_2: Z) , (((sx < k_2) /\ (k_2 < lenx)) -> ((48 <= (Znth (k_2) (lx) (0))) /\ ((Znth (k_2) (lx) (0)) <= 57))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= sx) ” 
  &&  “ (a = (parse_digits ((sublist (0) (i) (lx))))) ” 
  &&  “ (0 <= a) ” 
  &&  “ (a <= ax) ” 
  &&  “ (b = 0) ” 
  &&  “ (c = 0) ” 
  &&  “ (d = 0) ” 
  &&  “ (1 <= ax) ” 
  &&  “ (ax <= 46340) ” 
  &&  “ (1 <= bx) ” 
  &&  “ (bx <= 46340) ” 
  &&  “ (1 <= cn) ” 
  &&  “ (cn <= 46340) ” 
  &&  “ (1 <= dn) ” 
  &&  “ (dn <= 46340) ”
  &&  (((x_pre + (i * sizeof(CHAR) ) )) # Char  |-> (Znth i (app (lx) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i x_pre i 0 (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
.

Definition p144_simplify_partial_solve_wit_4 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (b: Z) (i: Z) ,
  “ (i < lenx) ” 
  &&  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ (0 < sx) ” 
  &&  “ (sx < lenx) ” 
  &&  “ (bx = (parse_digits ((sublist ((sx + 1 )) (lenx) (lx))))) ” 
  &&  “ forall (k: Z) , (((sx < k) /\ (k < lenx)) -> ((48 <= (Znth (k) (lx) (0))) /\ ((Znth (k) (lx) (0)) <= 57))) ” 
  &&  “ ((sx + 1 ) <= i) ” 
  &&  “ (i <= lenx) ” 
  &&  “ (b = (parse_digits ((sublist ((sx + 1 )) (i) (lx))))) ” 
  &&  “ (0 <= b) ” 
  &&  “ (b <= bx) ” 
  &&  “ (c = 0) ” 
  &&  “ (d = 0) ” 
  &&  “ (1 <= ax) ” 
  &&  “ (ax <= 46340) ” 
  &&  “ (1 <= bx) ” 
  &&  “ (bx <= 46340) ” 
  &&  “ (1 <= cn) ” 
  &&  “ (cn <= 46340) ” 
  &&  “ (1 <= dn) ” 
  &&  “ (dn <= 46340) ”
  &&  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
|--
  “ (0 <= (lenn + 1 )) ” 
  &&  “ (i < lenx) ” 
  &&  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ (0 < sx) ” 
  &&  “ (sx < lenx) ” 
  &&  “ (bx = (parse_digits ((sublist ((sx + 1 )) (lenx) (lx))))) ” 
  &&  “ forall (k: Z) , (((sx < k) /\ (k < lenx)) -> ((48 <= (Znth (k) (lx) (0))) /\ ((Znth (k) (lx) (0)) <= 57))) ” 
  &&  “ ((sx + 1 ) <= i) ” 
  &&  “ (i <= lenx) ” 
  &&  “ (b = (parse_digits ((sublist ((sx + 1 )) (i) (lx))))) ” 
  &&  “ (0 <= b) ” 
  &&  “ (b <= bx) ” 
  &&  “ (c = 0) ” 
  &&  “ (d = 0) ” 
  &&  “ (1 <= ax) ” 
  &&  “ (ax <= 46340) ” 
  &&  “ (1 <= bx) ” 
  &&  “ (bx <= 46340) ” 
  &&  “ (1 <= cn) ” 
  &&  “ (cn <= 46340) ” 
  &&  “ (1 <= dn) ” 
  &&  “ (dn <= 46340) ”
  &&  (((x_pre + (i * sizeof(CHAR) ) )) # Char  |-> (Znth i (app (lx) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i x_pre i 0 (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
.

Definition p144_simplify_partial_solve_wit_5_pure := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (i: Z) (c: Z) (d: Z) ,
  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ (i = lenx) ” 
  &&  “ (c = 0) ” 
  &&  “ (d = 0) ” 
  &&  “ (1 <= ax) ” 
  &&  “ (ax <= 46340) ” 
  &&  “ (1 <= bx) ” 
  &&  “ (bx <= 46340) ” 
  &&  “ (1 <= cn) ” 
  &&  “ (cn <= 46340) ” 
  &&  “ (1 <= dn) ” 
  &&  “ (dn <= 46340) ”
  &&  ((( &( "n_len" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> bx)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < lenn)) -> ((Znth (k) (ln) (0)) <> 0)) ” 
  &&  “ (((Znth (0) (ln) (0)) <> 0) /\ ((Znth ((lenn - 1 )) (ln) (0)) <> 0)) ” 
  &&  “ ((Zlength (ln)) = lenn) ” 
  &&  “ (lenn < INT_MAX) ” 
  &&  “ (0 <= lenn) ”
.

Definition p144_simplify_partial_solve_wit_5_aux := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (i: Z) (c: Z) (d: Z) ,
  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ (i = lenx) ” 
  &&  “ (c = 0) ” 
  &&  “ (d = 0) ” 
  &&  “ (1 <= ax) ” 
  &&  “ (ax <= 46340) ” 
  &&  “ (1 <= bx) ” 
  &&  “ (bx <= 46340) ” 
  &&  “ (1 <= cn) ” 
  &&  “ (cn <= 46340) ” 
  &&  “ (1 <= dn) ” 
  &&  “ (dn <= 46340) ”
  &&  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < lenn)) -> ((Znth (k) (ln) (0)) <> 0)) ” 
  &&  “ (((Znth (0) (ln) (0)) <> 0) /\ ((Znth ((lenn - 1 )) (ln) (0)) <> 0)) ” 
  &&  “ ((Zlength (ln)) = lenn) ” 
  &&  “ (lenn < INT_MAX) ” 
  &&  “ (0 <= lenn) ” 
  &&  “ (0 <= (lenx + 1 )) ” 
  &&  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ (i = lenx) ” 
  &&  “ (c = 0) ” 
  &&  “ (d = 0) ” 
  &&  “ (1 <= ax) ” 
  &&  “ (ax <= 46340) ” 
  &&  “ (1 <= bx) ” 
  &&  “ (bx <= 46340) ” 
  &&  “ (1 <= cn) ” 
  &&  “ (cn <= 46340) ” 
  &&  “ (1 <= dn) ” 
  &&  “ (dn <= 46340) ”
  &&  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
.

Definition p144_simplify_partial_solve_wit_5 := p144_simplify_partial_solve_wit_5_pure -> p144_simplify_partial_solve_wit_5_aux.

Definition p144_simplify_partial_solve_wit_6 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (i: Z) ,
  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ (0 < sn) ” 
  &&  “ (sn < lenn) ” 
  &&  “ ((Znth (sn) (ln) (0)) = 47) ” 
  &&  “ (cn = (parse_digits ((sublist (0) (sn) (ln))))) ” 
  &&  “ (dn = (parse_digits ((sublist ((sn + 1 )) (lenn) (ln))))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < sn)) -> ((48 <= (Znth (k) (ln) (0))) /\ ((Znth (k) (ln) (0)) <= 57))) ” 
  &&  “ forall (k_2: Z) , (((sn < k_2) /\ (k_2 < lenn)) -> ((48 <= (Znth (k_2) (ln) (0))) /\ ((Znth (k_2) (ln) (0)) <= 57))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= sn) ” 
  &&  “ (c = (parse_digits ((sublist (0) (i) (ln))))) ” 
  &&  “ (0 <= c) ” 
  &&  “ (c <= cn) ” 
  &&  “ (d = 0) ” 
  &&  “ (1 <= ax) ” 
  &&  “ (ax <= 46340) ” 
  &&  “ (1 <= bx) ” 
  &&  “ (bx <= 46340) ” 
  &&  “ (1 <= cn) ” 
  &&  “ (cn <= 46340) ” 
  &&  “ (1 <= dn) ” 
  &&  “ (dn <= 46340) ”
  &&  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
|--
  “ (0 <= (lenx + 1 )) ” 
  &&  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ (0 < sn) ” 
  &&  “ (sn < lenn) ” 
  &&  “ ((Znth (sn) (ln) (0)) = 47) ” 
  &&  “ (cn = (parse_digits ((sublist (0) (sn) (ln))))) ” 
  &&  “ (dn = (parse_digits ((sublist ((sn + 1 )) (lenn) (ln))))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < sn)) -> ((48 <= (Znth (k) (ln) (0))) /\ ((Znth (k) (ln) (0)) <= 57))) ” 
  &&  “ forall (k_2: Z) , (((sn < k_2) /\ (k_2 < lenn)) -> ((48 <= (Znth (k_2) (ln) (0))) /\ ((Znth (k_2) (ln) (0)) <= 57))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= sn) ” 
  &&  “ (c = (parse_digits ((sublist (0) (i) (ln))))) ” 
  &&  “ (0 <= c) ” 
  &&  “ (c <= cn) ” 
  &&  “ (d = 0) ” 
  &&  “ (1 <= ax) ” 
  &&  “ (ax <= 46340) ” 
  &&  “ (1 <= bx) ” 
  &&  “ (bx <= 46340) ” 
  &&  “ (1 <= cn) ” 
  &&  “ (cn <= 46340) ” 
  &&  “ (1 <= dn) ” 
  &&  “ (dn <= 46340) ”
  &&  (((n_pre + (i * sizeof(CHAR) ) )) # Char  |-> (Znth i (app (ln) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i n_pre i 0 (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
.

Definition p144_simplify_partial_solve_wit_7 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (i: Z) ,
  “ ((Znth i (app (ln) ((cons (0) (nil)))) 0) <> 47) ” 
  &&  “ (0 <= (lenx + 1 )) ” 
  &&  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ (0 < sn) ” 
  &&  “ (sn < lenn) ” 
  &&  “ ((Znth (sn) (ln) (0)) = 47) ” 
  &&  “ (cn = (parse_digits ((sublist (0) (sn) (ln))))) ” 
  &&  “ (dn = (parse_digits ((sublist ((sn + 1 )) (lenn) (ln))))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < sn)) -> ((48 <= (Znth (k) (ln) (0))) /\ ((Znth (k) (ln) (0)) <= 57))) ” 
  &&  “ forall (k_2: Z) , (((sn < k_2) /\ (k_2 < lenn)) -> ((48 <= (Znth (k_2) (ln) (0))) /\ ((Znth (k_2) (ln) (0)) <= 57))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= sn) ” 
  &&  “ (c = (parse_digits ((sublist (0) (i) (ln))))) ” 
  &&  “ (0 <= c) ” 
  &&  “ (c <= cn) ” 
  &&  “ (d = 0) ” 
  &&  “ (1 <= ax) ” 
  &&  “ (ax <= 46340) ” 
  &&  “ (1 <= bx) ” 
  &&  “ (bx <= 46340) ” 
  &&  “ (1 <= cn) ” 
  &&  “ (cn <= 46340) ” 
  &&  “ (1 <= dn) ” 
  &&  “ (dn <= 46340) ”
  &&  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
|--
  “ ((Znth i (app (ln) ((cons (0) (nil)))) 0) <> 47) ” 
  &&  “ (0 <= (lenx + 1 )) ” 
  &&  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ (0 < sn) ” 
  &&  “ (sn < lenn) ” 
  &&  “ ((Znth (sn) (ln) (0)) = 47) ” 
  &&  “ (cn = (parse_digits ((sublist (0) (sn) (ln))))) ” 
  &&  “ (dn = (parse_digits ((sublist ((sn + 1 )) (lenn) (ln))))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < sn)) -> ((48 <= (Znth (k) (ln) (0))) /\ ((Znth (k) (ln) (0)) <= 57))) ” 
  &&  “ forall (k_2: Z) , (((sn < k_2) /\ (k_2 < lenn)) -> ((48 <= (Znth (k_2) (ln) (0))) /\ ((Znth (k_2) (ln) (0)) <= 57))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= sn) ” 
  &&  “ (c = (parse_digits ((sublist (0) (i) (ln))))) ” 
  &&  “ (0 <= c) ” 
  &&  “ (c <= cn) ” 
  &&  “ (d = 0) ” 
  &&  “ (1 <= ax) ” 
  &&  “ (ax <= 46340) ” 
  &&  “ (1 <= bx) ” 
  &&  “ (bx <= 46340) ” 
  &&  “ (1 <= cn) ” 
  &&  “ (cn <= 46340) ” 
  &&  “ (1 <= dn) ” 
  &&  “ (dn <= 46340) ”
  &&  (((n_pre + (i * sizeof(CHAR) ) )) # Char  |-> (Znth i (app (ln) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i n_pre i 0 (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
.

Definition p144_simplify_partial_solve_wit_8 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (i: Z) ,
  “ (i < lenn) ” 
  &&  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ (0 < sn) ” 
  &&  “ (sn < lenn) ” 
  &&  “ (dn = (parse_digits ((sublist ((sn + 1 )) (lenn) (ln))))) ” 
  &&  “ forall (k: Z) , (((sn < k) /\ (k < lenn)) -> ((48 <= (Znth (k) (ln) (0))) /\ ((Znth (k) (ln) (0)) <= 57))) ” 
  &&  “ ((sn + 1 ) <= i) ” 
  &&  “ (i <= lenn) ” 
  &&  “ (d = (parse_digits ((sublist ((sn + 1 )) (i) (ln))))) ” 
  &&  “ (0 <= d) ” 
  &&  “ (d <= dn) ” 
  &&  “ (1 <= ax) ” 
  &&  “ (ax <= 46340) ” 
  &&  “ (1 <= bx) ” 
  &&  “ (bx <= 46340) ” 
  &&  “ (1 <= cn) ” 
  &&  “ (cn <= 46340) ” 
  &&  “ (1 <= dn) ” 
  &&  “ (dn <= 46340) ”
  &&  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
|--
  “ (0 <= (lenx + 1 )) ” 
  &&  “ (i < lenn) ” 
  &&  “ (fraction_parts lx sx ax bx ) ” 
  &&  “ (fraction_parts ln sn cn dn ) ” 
  &&  “ (fraction_values_safe ax bx cn dn ) ” 
  &&  “ (0 < sn) ” 
  &&  “ (sn < lenn) ” 
  &&  “ (dn = (parse_digits ((sublist ((sn + 1 )) (lenn) (ln))))) ” 
  &&  “ forall (k: Z) , (((sn < k) /\ (k < lenn)) -> ((48 <= (Znth (k) (ln) (0))) /\ ((Znth (k) (ln) (0)) <= 57))) ” 
  &&  “ ((sn + 1 ) <= i) ” 
  &&  “ (i <= lenn) ” 
  &&  “ (d = (parse_digits ((sublist ((sn + 1 )) (i) (ln))))) ” 
  &&  “ (0 <= d) ” 
  &&  “ (d <= dn) ” 
  &&  “ (1 <= ax) ” 
  &&  “ (ax <= 46340) ” 
  &&  “ (1 <= bx) ” 
  &&  “ (bx <= 46340) ” 
  &&  “ (1 <= cn) ” 
  &&  “ (cn <= 46340) ” 
  &&  “ (1 <= dn) ” 
  &&  “ (dn <= 46340) ”
  &&  (((n_pre + (i * sizeof(CHAR) ) )) # Char  |-> (Znth i (app (ln) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i n_pre i 0 (lenn + 1 ) (app (ln) ((cons (0) (nil)))) )
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) (nil)))) )
.

Module Type VC_Correct.

Include char_array_Strategy_Correct.

Axiom proof_of_p144_simplify_safety_wit_1 : p144_simplify_safety_wit_1.
Axiom proof_of_p144_simplify_safety_wit_2 : p144_simplify_safety_wit_2.
Axiom proof_of_p144_simplify_safety_wit_3 : p144_simplify_safety_wit_3.
Axiom proof_of_p144_simplify_safety_wit_4 : p144_simplify_safety_wit_4.
Axiom proof_of_p144_simplify_safety_wit_5 : p144_simplify_safety_wit_5.
Axiom proof_of_p144_simplify_safety_wit_6 : p144_simplify_safety_wit_6.
Axiom proof_of_p144_simplify_safety_wit_7 : p144_simplify_safety_wit_7.
Axiom proof_of_p144_simplify_safety_wit_8 : p144_simplify_safety_wit_8.
Axiom proof_of_p144_simplify_safety_wit_9 : p144_simplify_safety_wit_9.
Axiom proof_of_p144_simplify_safety_wit_10 : p144_simplify_safety_wit_10.
Axiom proof_of_p144_simplify_safety_wit_11 : p144_simplify_safety_wit_11.
Axiom proof_of_p144_simplify_safety_wit_12 : p144_simplify_safety_wit_12.
Axiom proof_of_p144_simplify_safety_wit_13 : p144_simplify_safety_wit_13.
Axiom proof_of_p144_simplify_safety_wit_14 : p144_simplify_safety_wit_14.
Axiom proof_of_p144_simplify_safety_wit_15 : p144_simplify_safety_wit_15.
Axiom proof_of_p144_simplify_safety_wit_16 : p144_simplify_safety_wit_16.
Axiom proof_of_p144_simplify_safety_wit_17 : p144_simplify_safety_wit_17.
Axiom proof_of_p144_simplify_safety_wit_18 : p144_simplify_safety_wit_18.
Axiom proof_of_p144_simplify_safety_wit_19 : p144_simplify_safety_wit_19.
Axiom proof_of_p144_simplify_safety_wit_20 : p144_simplify_safety_wit_20.
Axiom proof_of_p144_simplify_safety_wit_21 : p144_simplify_safety_wit_21.
Axiom proof_of_p144_simplify_safety_wit_22 : p144_simplify_safety_wit_22.
Axiom proof_of_p144_simplify_safety_wit_23 : p144_simplify_safety_wit_23.
Axiom proof_of_p144_simplify_safety_wit_24 : p144_simplify_safety_wit_24.
Axiom proof_of_p144_simplify_safety_wit_25 : p144_simplify_safety_wit_25.
Axiom proof_of_p144_simplify_safety_wit_26 : p144_simplify_safety_wit_26.
Axiom proof_of_p144_simplify_safety_wit_27 : p144_simplify_safety_wit_27.
Axiom proof_of_p144_simplify_safety_wit_28 : p144_simplify_safety_wit_28.
Axiom proof_of_p144_simplify_safety_wit_29 : p144_simplify_safety_wit_29.
Axiom proof_of_p144_simplify_safety_wit_30 : p144_simplify_safety_wit_30.
Axiom proof_of_p144_simplify_safety_wit_31 : p144_simplify_safety_wit_31.
Axiom proof_of_p144_simplify_safety_wit_32 : p144_simplify_safety_wit_32.
Axiom proof_of_p144_simplify_safety_wit_33 : p144_simplify_safety_wit_33.
Axiom proof_of_p144_simplify_safety_wit_34 : p144_simplify_safety_wit_34.
Axiom proof_of_p144_simplify_safety_wit_35 : p144_simplify_safety_wit_35.
Axiom proof_of_p144_simplify_safety_wit_36 : p144_simplify_safety_wit_36.
Axiom proof_of_p144_simplify_safety_wit_37 : p144_simplify_safety_wit_37.
Axiom proof_of_p144_simplify_safety_wit_38 : p144_simplify_safety_wit_38.
Axiom proof_of_p144_simplify_safety_wit_39 : p144_simplify_safety_wit_39.
Axiom proof_of_p144_simplify_safety_wit_40 : p144_simplify_safety_wit_40.
Axiom proof_of_p144_simplify_safety_wit_41 : p144_simplify_safety_wit_41.
Axiom proof_of_p144_simplify_safety_wit_42 : p144_simplify_safety_wit_42.
Axiom proof_of_p144_simplify_entail_wit_1 : p144_simplify_entail_wit_1.
Axiom proof_of_p144_simplify_entail_wit_2 : p144_simplify_entail_wit_2.
Axiom proof_of_p144_simplify_entail_wit_3 : p144_simplify_entail_wit_3.
Axiom proof_of_p144_simplify_entail_wit_4 : p144_simplify_entail_wit_4.
Axiom proof_of_p144_simplify_entail_wit_5 : p144_simplify_entail_wit_5.
Axiom proof_of_p144_simplify_entail_wit_6 : p144_simplify_entail_wit_6.
Axiom proof_of_p144_simplify_entail_wit_7 : p144_simplify_entail_wit_7.
Axiom proof_of_p144_simplify_entail_wit_8 : p144_simplify_entail_wit_8.
Axiom proof_of_p144_simplify_entail_wit_9 : p144_simplify_entail_wit_9.
Axiom proof_of_p144_simplify_entail_wit_10 : p144_simplify_entail_wit_10.
Axiom proof_of_p144_simplify_entail_wit_11 : p144_simplify_entail_wit_11.
Axiom proof_of_p144_simplify_entail_wit_12 : p144_simplify_entail_wit_12.
Axiom proof_of_p144_simplify_entail_wit_13 : p144_simplify_entail_wit_13.
Axiom proof_of_p144_simplify_entail_wit_14 : p144_simplify_entail_wit_14.
Axiom proof_of_p144_simplify_entail_wit_15 : p144_simplify_entail_wit_15.
Axiom proof_of_p144_simplify_return_wit_1 : p144_simplify_return_wit_1.
Axiom proof_of_p144_simplify_return_wit_2 : p144_simplify_return_wit_2.
Axiom proof_of_p144_simplify_partial_solve_wit_1_pure : p144_simplify_partial_solve_wit_1_pure.
Axiom proof_of_p144_simplify_partial_solve_wit_1 : p144_simplify_partial_solve_wit_1.
Axiom proof_of_p144_simplify_partial_solve_wit_2 : p144_simplify_partial_solve_wit_2.
Axiom proof_of_p144_simplify_partial_solve_wit_3 : p144_simplify_partial_solve_wit_3.
Axiom proof_of_p144_simplify_partial_solve_wit_4 : p144_simplify_partial_solve_wit_4.
Axiom proof_of_p144_simplify_partial_solve_wit_5_pure : p144_simplify_partial_solve_wit_5_pure.
Axiom proof_of_p144_simplify_partial_solve_wit_5 : p144_simplify_partial_solve_wit_5.
Axiom proof_of_p144_simplify_partial_solve_wit_6 : p144_simplify_partial_solve_wit_6.
Axiom proof_of_p144_simplify_partial_solve_wit_7 : p144_simplify_partial_solve_wit_7.
Axiom proof_of_p144_simplify_partial_solve_wit_8 : p144_simplify_partial_solve_wit_8.

End VC_Correct.
