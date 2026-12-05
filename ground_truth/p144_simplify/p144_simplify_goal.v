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
Require Import p144_simplify.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.

(*----- Function p144_simplify -----*)

Definition p144_simplify_safety_wit_1 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (PreH1 : (0 <= lenx)) (PreH2 : (lenx < INT_MAX)) (PreH3 : (0 <= lenn)) (PreH4 : (lenn < INT_MAX)) (PreH5 : (0 <= lenx)) (PreH6 : (lenx < INT_MAX)) (PreH7 : (0 <= lenn)) (PreH8 : (lenn < INT_MAX)) (PreH9 : ((Zlength (lx)) = lenx)) (PreH10 : ((Zlength (ln)) = lenn)) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH13 : (problem_144_pre lx ln )) (PreH14 : (ascii_range lx )) (PreH15 : (ascii_range ln )) (PreH16 : (fraction_parts lx sx ax bx )) (PreH17 : (fraction_parts ln sn cn dn )) (PreH18 : (fraction_values_safe ax bx cn dn )) (PreH19 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenx)) -> ((Znth (k_3) (lx) (0)) <> 0))) (PreH20 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < lenn)) -> ((Znth (k_4) (ln) (0)) <> 0))) ,
  ((( &( "a" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p144_simplify_safety_wit_2 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (PreH1 : (0 <= lenx)) (PreH2 : (lenx < INT_MAX)) (PreH3 : (0 <= lenn)) (PreH4 : (lenn < INT_MAX)) (PreH5 : (0 <= lenx)) (PreH6 : (lenx < INT_MAX)) (PreH7 : (0 <= lenn)) (PreH8 : (lenn < INT_MAX)) (PreH9 : ((Zlength (lx)) = lenx)) (PreH10 : ((Zlength (ln)) = lenn)) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH13 : (problem_144_pre lx ln )) (PreH14 : (ascii_range lx )) (PreH15 : (ascii_range ln )) (PreH16 : (fraction_parts lx sx ax bx )) (PreH17 : (fraction_parts ln sn cn dn )) (PreH18 : (fraction_values_safe ax bx cn dn )) (PreH19 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenx)) -> ((Znth (k_3) (lx) (0)) <> 0))) (PreH20 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < lenn)) -> ((Znth (k_4) (ln) (0)) <> 0))) ,
  ((( &( "b" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |-> 0)
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p144_simplify_safety_wit_3 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (PreH1 : (0 <= lenx)) (PreH2 : (lenx < INT_MAX)) (PreH3 : (0 <= lenn)) (PreH4 : (lenn < INT_MAX)) (PreH5 : (0 <= lenx)) (PreH6 : (lenx < INT_MAX)) (PreH7 : (0 <= lenn)) (PreH8 : (lenn < INT_MAX)) (PreH9 : ((Zlength (lx)) = lenx)) (PreH10 : ((Zlength (ln)) = lenn)) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH13 : (problem_144_pre lx ln )) (PreH14 : (ascii_range lx )) (PreH15 : (ascii_range ln )) (PreH16 : (fraction_parts lx sx ax bx )) (PreH17 : (fraction_parts ln sn cn dn )) (PreH18 : (fraction_values_safe ax bx cn dn )) (PreH19 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenx)) -> ((Znth (k_3) (lx) (0)) <> 0))) (PreH20 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < lenn)) -> ((Znth (k_4) (ln) (0)) <> 0))) ,
  ((( &( "c" ) )) # Int  |->_)
  **  ((( &( "b" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Int  |-> 0)
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p144_simplify_safety_wit_4 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (PreH1 : (0 <= lenx)) (PreH2 : (lenx < INT_MAX)) (PreH3 : (0 <= lenn)) (PreH4 : (lenn < INT_MAX)) (PreH5 : (0 <= lenx)) (PreH6 : (lenx < INT_MAX)) (PreH7 : (0 <= lenn)) (PreH8 : (lenn < INT_MAX)) (PreH9 : ((Zlength (lx)) = lenx)) (PreH10 : ((Zlength (ln)) = lenn)) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH12 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH13 : (problem_144_pre lx ln )) (PreH14 : (ascii_range lx )) (PreH15 : (ascii_range ln )) (PreH16 : (fraction_parts lx sx ax bx )) (PreH17 : (fraction_parts ln sn cn dn )) (PreH18 : (fraction_values_safe ax bx cn dn )) (PreH19 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenx)) -> ((Znth (k_3) (lx) (0)) <> 0))) (PreH20 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < lenn)) -> ((Znth (k_4) (ln) (0)) <> 0))) ,
  ((( &( "d" ) )) # Int  |->_)
  **  ((( &( "c" ) )) # Int  |-> 0)
  **  ((( &( "b" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Int  |-> 0)
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p144_simplify_safety_wit_5 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (retval: Z) (PreH1 : (retval = lenx)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH3 : (0 <= (lenn + 1 ))) (PreH4 : (0 <= lenx)) (PreH5 : (lenx < INT_MAX)) (PreH6 : (0 <= lenn)) (PreH7 : (lenn < INT_MAX)) (PreH8 : (0 <= lenx)) (PreH9 : (lenx < INT_MAX)) (PreH10 : (0 <= lenn)) (PreH11 : (lenn < INT_MAX)) (PreH12 : ((Zlength (lx)) = lenx)) (PreH13 : ((Zlength (ln)) = lenn)) (PreH14 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenx)) -> ((Znth (k_2) (lx) (0)) <> 0))) (PreH15 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenn)) -> ((Znth (k_3) (ln) (0)) <> 0))) (PreH16 : (problem_144_pre lx ln )) (PreH17 : (ascii_range lx )) (PreH18 : (ascii_range ln )) (PreH19 : (fraction_parts lx sx ax bx )) (PreH20 : (fraction_parts ln sn cn dn )) (PreH21 : (fraction_values_safe ax bx cn dn )) (PreH22 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < lenx)) -> ((Znth (k_4) (lx) (0)) <> 0))) (PreH23 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < lenn)) -> ((Znth (k_5) (ln) (0)) <> 0))) ,
  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  ((( &( "x_len" ) )) # Int  |-> retval)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "d" ) )) # Int  |-> 0)
  **  ((( &( "c" ) )) # Int  |-> 0)
  **  ((( &( "b" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Int  |-> 0)
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p144_simplify_safety_wit_6 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (b: Z) (a: Z) (i: Z) (PreH1 : (0 <= (lenn + 1 ))) (PreH2 : (0 <= lenx)) (PreH3 : (lenx < INT_MAX)) (PreH4 : (0 <= lenn)) (PreH5 : (lenn < INT_MAX)) (PreH6 : ((Zlength (lx)) = lenx)) (PreH7 : ((Zlength (ln)) = lenn)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH10 : (problem_144_pre lx ln )) (PreH11 : (ascii_range lx )) (PreH12 : (ascii_range ln )) (PreH13 : (fraction_parts lx sx ax bx )) (PreH14 : (fraction_parts ln sn cn dn )) (PreH15 : (fraction_values_safe ax bx cn dn )) (PreH16 : (0 < sx)) (PreH17 : (sx < lenx)) (PreH18 : (0 < sn)) (PreH19 : (sn < lenn)) (PreH20 : (0 <= i)) (PreH21 : (i <= sx)) (PreH22 : (0 <= a)) (PreH23 : (a <= ax)) (PreH24 : (b = 0)) (PreH25 : (c = 0)) (PreH26 : (d = 0)) (PreH27 : (a = (parse_digits ((sublist (0) (i) (lx)))))) ,
  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ (47 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 47) ”
.

Definition p144_simplify_safety_wit_7 := 
(
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (b: Z) (a: Z) (i: Z) (PreH1 : ((Znth i (app (lx) ((cons (0) ((@nil Z))))) 0) <> 47)) (PreH2 : (0 <= (lenn + 1 ))) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : (0 <= i)) (PreH22 : (i <= sx)) (PreH23 : (0 <= a)) (PreH24 : (a <= ax)) (PreH25 : (b = 0)) (PreH26 : (c = 0)) (PreH27 : (d = 0)) (PreH28 : (a = (parse_digits ((sublist (0) (i) (lx)))))) ,
  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ (((a * 10 ) + ((Znth i (app (lx) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((a * 10 ) + ((Znth i (app (lx) ((cons (0) ((@nil Z))))) 0) - 48 ) )) ”
) \/
(
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (b: Z) (a: Z) (i: Z) (PreH1 : ((Znth i (app (lx) ((cons (0) ((@nil Z))))) 0) <> 47)) (PreH2 : (0 <= (lenn + 1 ))) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : (0 <= i)) (PreH22 : (i <= sx)) (PreH23 : (0 <= a)) (PreH24 : (a <= ax)) (PreH25 : (b = 0)) (PreH26 : (c = 0)) (PreH27 : (d = 0)) (PreH28 : (a = (parse_digits ((sublist (0) (i) (lx)))))) ,
  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ (((a * 10 ) + ((Znth i (app (lx) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((a * 10 ) + ((Znth i (app (lx) ((cons (0) ((@nil Z))))) 0) - 48 ) )) ”
).

Definition p144_simplify_safety_wit_7_split_goal_1 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (b: Z) (a: Z) (i: Z) (PreH1 : ((Znth i (app (lx) ((cons (0) ((@nil Z))))) 0) <> 47)) (PreH2 : (0 <= (lenn + 1 ))) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : (0 <= i)) (PreH22 : (i <= sx)) (PreH23 : (0 <= a)) (PreH24 : (a <= ax)) (PreH25 : (b = 0)) (PreH26 : (c = 0)) (PreH27 : (d = 0)) (PreH28 : (a = (parse_digits ((sublist (0) (i) (lx)))))) ,
  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ (((a * 10 ) + ((Znth i (app (lx) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= INT_MAX) ”
.

Definition p144_simplify_safety_wit_7_split_goal_2 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (b: Z) (a: Z) (i: Z) (PreH1 : ((Znth i (app (lx) ((cons (0) ((@nil Z))))) 0) <> 47)) (PreH2 : (0 <= (lenn + 1 ))) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : (0 <= i)) (PreH22 : (i <= sx)) (PreH23 : (0 <= a)) (PreH24 : (a <= ax)) (PreH25 : (b = 0)) (PreH26 : (c = 0)) (PreH27 : (d = 0)) (PreH28 : (a = (parse_digits ((sublist (0) (i) (lx)))))) ,
  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ ((INT_MIN) <= ((a * 10 ) + ((Znth i (app (lx) ((cons (0) ((@nil Z))))) 0) - 48 ) )) ”
.

Definition p144_simplify_safety_wit_8 := 
(
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (b: Z) (a: Z) (i: Z) (PreH1 : ((Znth i (app (lx) ((cons (0) ((@nil Z))))) 0) <> 47)) (PreH2 : (0 <= (lenn + 1 ))) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : (0 <= i)) (PreH22 : (i <= sx)) (PreH23 : (0 <= a)) (PreH24 : (a <= ax)) (PreH25 : (b = 0)) (PreH26 : (c = 0)) (PreH27 : (d = 0)) (PreH28 : (a = (parse_digits ((sublist (0) (i) (lx)))))) ,
  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ (((Znth i (app (lx) ((cons (0) ((@nil Z))))) 0) - 48 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth i (app (lx) ((cons (0) ((@nil Z))))) 0) - 48 )) ”
) \/
(
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (b: Z) (a: Z) (i: Z) (PreH1 : ((Znth i (app (lx) ((cons (0) ((@nil Z))))) 0) <> 47)) (PreH2 : (0 <= (lenn + 1 ))) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : (0 <= i)) (PreH22 : (i <= sx)) (PreH23 : (0 <= a)) (PreH24 : (a <= ax)) (PreH25 : (b = 0)) (PreH26 : (c = 0)) (PreH27 : (d = 0)) (PreH28 : (a = (parse_digits ((sublist (0) (i) (lx)))))) ,
  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ (((Znth i (app (lx) ((cons (0) ((@nil Z))))) 0) - 48 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth i (app (lx) ((cons (0) ((@nil Z))))) 0) - 48 )) ”
).

Definition p144_simplify_safety_wit_8_split_goal_1 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (b: Z) (a: Z) (i: Z) (PreH1 : ((Znth i (app (lx) ((cons (0) ((@nil Z))))) 0) <> 47)) (PreH2 : (0 <= (lenn + 1 ))) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : (0 <= i)) (PreH22 : (i <= sx)) (PreH23 : (0 <= a)) (PreH24 : (a <= ax)) (PreH25 : (b = 0)) (PreH26 : (c = 0)) (PreH27 : (d = 0)) (PreH28 : (a = (parse_digits ((sublist (0) (i) (lx)))))) ,
  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ (((Znth i (app (lx) ((cons (0) ((@nil Z))))) 0) - 48 ) <= INT_MAX) ”
.

Definition p144_simplify_safety_wit_8_split_goal_2 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (b: Z) (a: Z) (i: Z) (PreH1 : ((Znth i (app (lx) ((cons (0) ((@nil Z))))) 0) <> 47)) (PreH2 : (0 <= (lenn + 1 ))) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : (0 <= i)) (PreH22 : (i <= sx)) (PreH23 : (0 <= a)) (PreH24 : (a <= ax)) (PreH25 : (b = 0)) (PreH26 : (c = 0)) (PreH27 : (d = 0)) (PreH28 : (a = (parse_digits ((sublist (0) (i) (lx)))))) ,
  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ ((INT_MIN) <= ((Znth i (app (lx) ((cons (0) ((@nil Z))))) 0) - 48 )) ”
.

Definition p144_simplify_safety_wit_9 := 
(
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (b: Z) (a: Z) (i: Z) (PreH1 : ((Znth i (app (lx) ((cons (0) ((@nil Z))))) 0) <> 47)) (PreH2 : (0 <= (lenn + 1 ))) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : (0 <= i)) (PreH22 : (i <= sx)) (PreH23 : (0 <= a)) (PreH24 : (a <= ax)) (PreH25 : (b = 0)) (PreH26 : (c = 0)) (PreH27 : (d = 0)) (PreH28 : (a = (parse_digits ((sublist (0) (i) (lx)))))) ,
  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ ((a * 10 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (a * 10 )) ”
) \/
(
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (b: Z) (a: Z) (i: Z) (PreH1 : ((Znth i (app (lx) ((cons (0) ((@nil Z))))) 0) <> 47)) (PreH2 : (0 <= (lenn + 1 ))) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : (0 <= i)) (PreH22 : (i <= sx)) (PreH23 : (0 <= a)) (PreH24 : (a <= ax)) (PreH25 : (b = 0)) (PreH26 : (c = 0)) (PreH27 : (d = 0)) (PreH28 : (a = (parse_digits ((sublist (0) (i) (lx)))))) ,
  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ ((a * 10 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (a * 10 )) ”
).

Definition p144_simplify_safety_wit_9_split_goal_1 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (b: Z) (a: Z) (i: Z) (PreH1 : ((Znth i (app (lx) ((cons (0) ((@nil Z))))) 0) <> 47)) (PreH2 : (0 <= (lenn + 1 ))) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : (0 <= i)) (PreH22 : (i <= sx)) (PreH23 : (0 <= a)) (PreH24 : (a <= ax)) (PreH25 : (b = 0)) (PreH26 : (c = 0)) (PreH27 : (d = 0)) (PreH28 : (a = (parse_digits ((sublist (0) (i) (lx)))))) ,
  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ ((a * 10 ) <= INT_MAX) ”
.

Definition p144_simplify_safety_wit_9_split_goal_2 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (b: Z) (a: Z) (i: Z) (PreH1 : ((Znth i (app (lx) ((cons (0) ((@nil Z))))) 0) <> 47)) (PreH2 : (0 <= (lenn + 1 ))) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : (0 <= i)) (PreH22 : (i <= sx)) (PreH23 : (0 <= a)) (PreH24 : (a <= ax)) (PreH25 : (b = 0)) (PreH26 : (c = 0)) (PreH27 : (d = 0)) (PreH28 : (a = (parse_digits ((sublist (0) (i) (lx)))))) ,
  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ ((INT_MIN) <= (a * 10 )) ”
.

Definition p144_simplify_safety_wit_10 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (b: Z) (a: Z) (i: Z) (PreH1 : ((Znth i (app (lx) ((cons (0) ((@nil Z))))) 0) <> 47)) (PreH2 : (0 <= (lenn + 1 ))) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : (0 <= i)) (PreH22 : (i <= sx)) (PreH23 : (0 <= a)) (PreH24 : (a <= ax)) (PreH25 : (b = 0)) (PreH26 : (c = 0)) (PreH27 : (d = 0)) (PreH28 : (a = (parse_digits ((sublist (0) (i) (lx)))))) ,
  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p144_simplify_safety_wit_11 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (b: Z) (a: Z) (i: Z) (PreH1 : ((Znth i (app (lx) ((cons (0) ((@nil Z))))) 0) <> 47)) (PreH2 : (0 <= (lenn + 1 ))) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : (0 <= i)) (PreH22 : (i <= sx)) (PreH23 : (0 <= a)) (PreH24 : (a <= ax)) (PreH25 : (b = 0)) (PreH26 : (c = 0)) (PreH27 : (d = 0)) (PreH28 : (a = (parse_digits ((sublist (0) (i) (lx)))))) ,
  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ (48 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 48) ”
.

Definition p144_simplify_safety_wit_12 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (b: Z) (a: Z) (i: Z) (PreH1 : ((Znth i (app (lx) ((cons (0) ((@nil Z))))) 0) <> 47)) (PreH2 : (0 <= (lenn + 1 ))) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : (0 <= i)) (PreH22 : (i <= sx)) (PreH23 : (0 <= a)) (PreH24 : (a <= ax)) (PreH25 : (b = 0)) (PreH26 : (c = 0)) (PreH27 : (d = 0)) (PreH28 : (a = (parse_digits ((sublist (0) (i) (lx)))))) ,
  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> ((a * 10 ) + ((Znth i (app (lx) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p144_simplify_safety_wit_13 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (b: Z) (c: Z) (d: Z) (PreH1 : (0 <= lenx)) (PreH2 : (lenx < INT_MAX)) (PreH3 : (0 <= lenn)) (PreH4 : (lenn < INT_MAX)) (PreH5 : ((Zlength (lx)) = lenx)) (PreH6 : ((Zlength (ln)) = lenn)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH9 : (problem_144_pre lx ln )) (PreH10 : (ascii_range lx )) (PreH11 : (ascii_range ln )) (PreH12 : (fraction_parts lx sx ax bx )) (PreH13 : (fraction_parts ln sn cn dn )) (PreH14 : (fraction_values_safe ax bx cn dn )) (PreH15 : (0 < sx)) (PreH16 : (sx < lenx)) (PreH17 : (0 < sn)) (PreH18 : (sn < lenn)) (PreH19 : (b = 0)) (PreH20 : (c = 0)) (PreH21 : (d = 0)) ,
  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "i" ) )) # Int  |-> sx)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ ((sx + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (sx + 1 )) ”
.

Definition p144_simplify_safety_wit_14 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (b: Z) (c: Z) (d: Z) (PreH1 : (0 <= lenx)) (PreH2 : (lenx < INT_MAX)) (PreH3 : (0 <= lenn)) (PreH4 : (lenn < INT_MAX)) (PreH5 : ((Zlength (lx)) = lenx)) (PreH6 : ((Zlength (ln)) = lenn)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH9 : (problem_144_pre lx ln )) (PreH10 : (ascii_range lx )) (PreH11 : (ascii_range ln )) (PreH12 : (fraction_parts lx sx ax bx )) (PreH13 : (fraction_parts ln sn cn dn )) (PreH14 : (fraction_values_safe ax bx cn dn )) (PreH15 : (0 < sx)) (PreH16 : (sx < lenx)) (PreH17 : (0 < sn)) (PreH18 : (sn < lenn)) (PreH19 : (b = 0)) (PreH20 : (c = 0)) (PreH21 : (d = 0)) ,
  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "i" ) )) # Int  |-> sx)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p144_simplify_safety_wit_15 := 
(
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (b: Z) (i: Z) (PreH1 : (0 <= (lenn + 1 ))) (PreH2 : (i < lenx)) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : ((sx + 1 ) <= i)) (PreH22 : (i <= lenx)) (PreH23 : (0 <= b)) (PreH24 : (b <= bx)) (PreH25 : (c = 0)) (PreH26 : (d = 0)) (PreH27 : (b = (parse_digits ((sublist ((sx + 1 )) (i) (lx)))))) ,
  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ (((b * 10 ) + ((Znth i (app (lx) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((b * 10 ) + ((Znth i (app (lx) ((cons (0) ((@nil Z))))) 0) - 48 ) )) ”
) \/
(
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (b: Z) (i: Z) (PreH1 : (0 <= (lenn + 1 ))) (PreH2 : (i < lenx)) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : ((sx + 1 ) <= i)) (PreH22 : (i <= lenx)) (PreH23 : (0 <= b)) (PreH24 : (b <= bx)) (PreH25 : (c = 0)) (PreH26 : (d = 0)) (PreH27 : (b = (parse_digits ((sublist ((sx + 1 )) (i) (lx)))))) ,
  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ (((b * 10 ) + ((Znth i (app (lx) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((b * 10 ) + ((Znth i (app (lx) ((cons (0) ((@nil Z))))) 0) - 48 ) )) ”
).

Definition p144_simplify_safety_wit_15_split_goal_1 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (b: Z) (i: Z) (PreH1 : (0 <= (lenn + 1 ))) (PreH2 : (i < lenx)) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : ((sx + 1 ) <= i)) (PreH22 : (i <= lenx)) (PreH23 : (0 <= b)) (PreH24 : (b <= bx)) (PreH25 : (c = 0)) (PreH26 : (d = 0)) (PreH27 : (b = (parse_digits ((sublist ((sx + 1 )) (i) (lx)))))) ,
  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ (((b * 10 ) + ((Znth i (app (lx) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= INT_MAX) ”
.

Definition p144_simplify_safety_wit_15_split_goal_2 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (b: Z) (i: Z) (PreH1 : (0 <= (lenn + 1 ))) (PreH2 : (i < lenx)) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : ((sx + 1 ) <= i)) (PreH22 : (i <= lenx)) (PreH23 : (0 <= b)) (PreH24 : (b <= bx)) (PreH25 : (c = 0)) (PreH26 : (d = 0)) (PreH27 : (b = (parse_digits ((sublist ((sx + 1 )) (i) (lx)))))) ,
  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ ((INT_MIN) <= ((b * 10 ) + ((Znth i (app (lx) ((cons (0) ((@nil Z))))) 0) - 48 ) )) ”
.

Definition p144_simplify_safety_wit_16 := 
(
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (b: Z) (i: Z) (PreH1 : (0 <= (lenn + 1 ))) (PreH2 : (i < lenx)) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : ((sx + 1 ) <= i)) (PreH22 : (i <= lenx)) (PreH23 : (0 <= b)) (PreH24 : (b <= bx)) (PreH25 : (c = 0)) (PreH26 : (d = 0)) (PreH27 : (b = (parse_digits ((sublist ((sx + 1 )) (i) (lx)))))) ,
  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ (((Znth i (app (lx) ((cons (0) ((@nil Z))))) 0) - 48 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth i (app (lx) ((cons (0) ((@nil Z))))) 0) - 48 )) ”
) \/
(
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (b: Z) (i: Z) (PreH1 : (0 <= (lenn + 1 ))) (PreH2 : (i < lenx)) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : ((sx + 1 ) <= i)) (PreH22 : (i <= lenx)) (PreH23 : (0 <= b)) (PreH24 : (b <= bx)) (PreH25 : (c = 0)) (PreH26 : (d = 0)) (PreH27 : (b = (parse_digits ((sublist ((sx + 1 )) (i) (lx)))))) ,
  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ (((Znth i (app (lx) ((cons (0) ((@nil Z))))) 0) - 48 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth i (app (lx) ((cons (0) ((@nil Z))))) 0) - 48 )) ”
).

Definition p144_simplify_safety_wit_16_split_goal_1 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (b: Z) (i: Z) (PreH1 : (0 <= (lenn + 1 ))) (PreH2 : (i < lenx)) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : ((sx + 1 ) <= i)) (PreH22 : (i <= lenx)) (PreH23 : (0 <= b)) (PreH24 : (b <= bx)) (PreH25 : (c = 0)) (PreH26 : (d = 0)) (PreH27 : (b = (parse_digits ((sublist ((sx + 1 )) (i) (lx)))))) ,
  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ (((Znth i (app (lx) ((cons (0) ((@nil Z))))) 0) - 48 ) <= INT_MAX) ”
.

Definition p144_simplify_safety_wit_16_split_goal_2 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (b: Z) (i: Z) (PreH1 : (0 <= (lenn + 1 ))) (PreH2 : (i < lenx)) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : ((sx + 1 ) <= i)) (PreH22 : (i <= lenx)) (PreH23 : (0 <= b)) (PreH24 : (b <= bx)) (PreH25 : (c = 0)) (PreH26 : (d = 0)) (PreH27 : (b = (parse_digits ((sublist ((sx + 1 )) (i) (lx)))))) ,
  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ ((INT_MIN) <= ((Znth i (app (lx) ((cons (0) ((@nil Z))))) 0) - 48 )) ”
.

Definition p144_simplify_safety_wit_17 := 
(
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (b: Z) (i: Z) (PreH1 : (i < lenx)) (PreH2 : (0 <= lenx)) (PreH3 : (lenx < INT_MAX)) (PreH4 : (0 <= lenn)) (PreH5 : (lenn < INT_MAX)) (PreH6 : ((Zlength (lx)) = lenx)) (PreH7 : ((Zlength (ln)) = lenn)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH10 : (problem_144_pre lx ln )) (PreH11 : (ascii_range lx )) (PreH12 : (ascii_range ln )) (PreH13 : (fraction_parts lx sx ax bx )) (PreH14 : (fraction_parts ln sn cn dn )) (PreH15 : (fraction_values_safe ax bx cn dn )) (PreH16 : (0 < sx)) (PreH17 : (sx < lenx)) (PreH18 : (0 < sn)) (PreH19 : (sn < lenn)) (PreH20 : ((sx + 1 ) <= i)) (PreH21 : (i <= lenx)) (PreH22 : (0 <= b)) (PreH23 : (b <= bx)) (PreH24 : (c = 0)) (PreH25 : (d = 0)) (PreH26 : (b = (parse_digits ((sublist ((sx + 1 )) (i) (lx)))))) ,
  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ ((b * 10 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (b * 10 )) ”
) \/
(
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (b: Z) (i: Z) (PreH1 : (i < lenx)) (PreH2 : (0 <= lenx)) (PreH3 : (lenx < INT_MAX)) (PreH4 : (0 <= lenn)) (PreH5 : (lenn < INT_MAX)) (PreH6 : ((Zlength (lx)) = lenx)) (PreH7 : ((Zlength (ln)) = lenn)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH10 : (problem_144_pre lx ln )) (PreH11 : (ascii_range lx )) (PreH12 : (ascii_range ln )) (PreH13 : (fraction_parts lx sx ax bx )) (PreH14 : (fraction_parts ln sn cn dn )) (PreH15 : (fraction_values_safe ax bx cn dn )) (PreH16 : (0 < sx)) (PreH17 : (sx < lenx)) (PreH18 : (0 < sn)) (PreH19 : (sn < lenn)) (PreH20 : ((sx + 1 ) <= i)) (PreH21 : (i <= lenx)) (PreH22 : (0 <= b)) (PreH23 : (b <= bx)) (PreH24 : (c = 0)) (PreH25 : (d = 0)) (PreH26 : (b = (parse_digits ((sublist ((sx + 1 )) (i) (lx)))))) ,
  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ ((b * 10 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (b * 10 )) ”
).

Definition p144_simplify_safety_wit_17_split_goal_1 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (b: Z) (i: Z) (PreH1 : (i < lenx)) (PreH2 : (0 <= lenx)) (PreH3 : (lenx < INT_MAX)) (PreH4 : (0 <= lenn)) (PreH5 : (lenn < INT_MAX)) (PreH6 : ((Zlength (lx)) = lenx)) (PreH7 : ((Zlength (ln)) = lenn)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH10 : (problem_144_pre lx ln )) (PreH11 : (ascii_range lx )) (PreH12 : (ascii_range ln )) (PreH13 : (fraction_parts lx sx ax bx )) (PreH14 : (fraction_parts ln sn cn dn )) (PreH15 : (fraction_values_safe ax bx cn dn )) (PreH16 : (0 < sx)) (PreH17 : (sx < lenx)) (PreH18 : (0 < sn)) (PreH19 : (sn < lenn)) (PreH20 : ((sx + 1 ) <= i)) (PreH21 : (i <= lenx)) (PreH22 : (0 <= b)) (PreH23 : (b <= bx)) (PreH24 : (c = 0)) (PreH25 : (d = 0)) (PreH26 : (b = (parse_digits ((sublist ((sx + 1 )) (i) (lx)))))) ,
  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ ((b * 10 ) <= INT_MAX) ”
.

Definition p144_simplify_safety_wit_17_split_goal_2 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (b: Z) (i: Z) (PreH1 : (i < lenx)) (PreH2 : (0 <= lenx)) (PreH3 : (lenx < INT_MAX)) (PreH4 : (0 <= lenn)) (PreH5 : (lenn < INT_MAX)) (PreH6 : ((Zlength (lx)) = lenx)) (PreH7 : ((Zlength (ln)) = lenn)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH10 : (problem_144_pre lx ln )) (PreH11 : (ascii_range lx )) (PreH12 : (ascii_range ln )) (PreH13 : (fraction_parts lx sx ax bx )) (PreH14 : (fraction_parts ln sn cn dn )) (PreH15 : (fraction_values_safe ax bx cn dn )) (PreH16 : (0 < sx)) (PreH17 : (sx < lenx)) (PreH18 : (0 < sn)) (PreH19 : (sn < lenn)) (PreH20 : ((sx + 1 ) <= i)) (PreH21 : (i <= lenx)) (PreH22 : (0 <= b)) (PreH23 : (b <= bx)) (PreH24 : (c = 0)) (PreH25 : (d = 0)) (PreH26 : (b = (parse_digits ((sublist ((sx + 1 )) (i) (lx)))))) ,
  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ ((INT_MIN) <= (b * 10 )) ”
.

Definition p144_simplify_safety_wit_18 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (b: Z) (i: Z) (PreH1 : (i < lenx)) (PreH2 : (0 <= lenx)) (PreH3 : (lenx < INT_MAX)) (PreH4 : (0 <= lenn)) (PreH5 : (lenn < INT_MAX)) (PreH6 : ((Zlength (lx)) = lenx)) (PreH7 : ((Zlength (ln)) = lenn)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH10 : (problem_144_pre lx ln )) (PreH11 : (ascii_range lx )) (PreH12 : (ascii_range ln )) (PreH13 : (fraction_parts lx sx ax bx )) (PreH14 : (fraction_parts ln sn cn dn )) (PreH15 : (fraction_values_safe ax bx cn dn )) (PreH16 : (0 < sx)) (PreH17 : (sx < lenx)) (PreH18 : (0 < sn)) (PreH19 : (sn < lenn)) (PreH20 : ((sx + 1 ) <= i)) (PreH21 : (i <= lenx)) (PreH22 : (0 <= b)) (PreH23 : (b <= bx)) (PreH24 : (c = 0)) (PreH25 : (d = 0)) (PreH26 : (b = (parse_digits ((sublist ((sx + 1 )) (i) (lx)))))) ,
  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p144_simplify_safety_wit_19 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (b: Z) (i: Z) (PreH1 : (0 <= (lenn + 1 ))) (PreH2 : (i < lenx)) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : ((sx + 1 ) <= i)) (PreH22 : (i <= lenx)) (PreH23 : (0 <= b)) (PreH24 : (b <= bx)) (PreH25 : (c = 0)) (PreH26 : (d = 0)) (PreH27 : (b = (parse_digits ((sublist ((sx + 1 )) (i) (lx)))))) ,
  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ (48 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 48) ”
.

Definition p144_simplify_safety_wit_20 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (b: Z) (i: Z) (PreH1 : (0 <= (lenn + 1 ))) (PreH2 : (i < lenx)) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : ((sx + 1 ) <= i)) (PreH22 : (i <= lenx)) (PreH23 : (0 <= b)) (PreH24 : (b <= bx)) (PreH25 : (c = 0)) (PreH26 : (d = 0)) (PreH27 : (b = (parse_digits ((sublist ((sx + 1 )) (i) (lx)))))) ,
  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> ((b * 10 ) + ((Znth i (app (lx) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p144_simplify_safety_wit_21 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (c: Z) (d: Z) (PreH1 : (0 <= lenx)) (PreH2 : (lenx < INT_MAX)) (PreH3 : (0 <= lenn)) (PreH4 : (lenn < INT_MAX)) (PreH5 : ((Zlength (lx)) = lenx)) (PreH6 : ((Zlength (ln)) = lenn)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH9 : (problem_144_pre lx ln )) (PreH10 : (ascii_range lx )) (PreH11 : (ascii_range ln )) (PreH12 : (fraction_parts lx sx ax bx )) (PreH13 : (fraction_parts ln sn cn dn )) (PreH14 : (fraction_values_safe ax bx cn dn )) (PreH15 : (0 < sx)) (PreH16 : (sx < lenx)) (PreH17 : (0 < sn)) (PreH18 : (sn < lenn)) (PreH19 : (c = 0)) (PreH20 : (d = 0)) ,
  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "n_len" ) )) # Int  |-> lenn)
  **  ((( &( "i" ) )) # Int  |-> lenx)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> bx)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p144_simplify_safety_wit_22 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (i: Z) (PreH1 : (0 <= (lenx + 1 ))) (PreH2 : (0 <= lenx)) (PreH3 : (lenx < INT_MAX)) (PreH4 : (0 <= lenn)) (PreH5 : (lenn < INT_MAX)) (PreH6 : ((Zlength (lx)) = lenx)) (PreH7 : ((Zlength (ln)) = lenn)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH10 : (problem_144_pre lx ln )) (PreH11 : (ascii_range lx )) (PreH12 : (ascii_range ln )) (PreH13 : (fraction_parts lx sx ax bx )) (PreH14 : (fraction_parts ln sn cn dn )) (PreH15 : (fraction_values_safe ax bx cn dn )) (PreH16 : (0 < sx)) (PreH17 : (sx < lenx)) (PreH18 : (0 < sn)) (PreH19 : (sn < lenn)) (PreH20 : (0 <= i)) (PreH21 : (i <= sn)) (PreH22 : (0 <= c)) (PreH23 : (c <= cn)) (PreH24 : (d = 0)) (PreH25 : (c = (parse_digits ((sublist (0) (i) (ln)))))) ,
  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "n_len" ) )) # Int  |-> lenn)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> bx)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
|--
  “ (47 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 47) ”
.

Definition p144_simplify_safety_wit_23 := 
(
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (i: Z) (PreH1 : ((Znth i (app (ln) ((cons (0) ((@nil Z))))) 0) <> 47)) (PreH2 : (0 <= (lenx + 1 ))) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : (0 <= i)) (PreH22 : (i <= sn)) (PreH23 : (0 <= c)) (PreH24 : (c <= cn)) (PreH25 : (d = 0)) (PreH26 : (c = (parse_digits ((sublist (0) (i) (ln)))))) ,
  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "n_len" ) )) # Int  |-> lenn)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> bx)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
|--
  “ (((c * 10 ) + ((Znth i (app (ln) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((c * 10 ) + ((Znth i (app (ln) ((cons (0) ((@nil Z))))) 0) - 48 ) )) ”
) \/
(
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (i: Z) (PreH1 : ((Znth i (app (ln) ((cons (0) ((@nil Z))))) 0) <> 47)) (PreH2 : (0 <= (lenx + 1 ))) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : (0 <= i)) (PreH22 : (i <= sn)) (PreH23 : (0 <= c)) (PreH24 : (c <= cn)) (PreH25 : (d = 0)) (PreH26 : (c = (parse_digits ((sublist (0) (i) (ln)))))) ,
  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "n_len" ) )) # Int  |-> lenn)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> bx)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
|--
  “ (((c * 10 ) + ((Znth i (app (ln) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((c * 10 ) + ((Znth i (app (ln) ((cons (0) ((@nil Z))))) 0) - 48 ) )) ”
).

Definition p144_simplify_safety_wit_23_split_goal_1 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (i: Z) (PreH1 : ((Znth i (app (ln) ((cons (0) ((@nil Z))))) 0) <> 47)) (PreH2 : (0 <= (lenx + 1 ))) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : (0 <= i)) (PreH22 : (i <= sn)) (PreH23 : (0 <= c)) (PreH24 : (c <= cn)) (PreH25 : (d = 0)) (PreH26 : (c = (parse_digits ((sublist (0) (i) (ln)))))) ,
  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "n_len" ) )) # Int  |-> lenn)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> bx)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
|--
  “ (((c * 10 ) + ((Znth i (app (ln) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= INT_MAX) ”
.

Definition p144_simplify_safety_wit_23_split_goal_2 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (i: Z) (PreH1 : ((Znth i (app (ln) ((cons (0) ((@nil Z))))) 0) <> 47)) (PreH2 : (0 <= (lenx + 1 ))) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : (0 <= i)) (PreH22 : (i <= sn)) (PreH23 : (0 <= c)) (PreH24 : (c <= cn)) (PreH25 : (d = 0)) (PreH26 : (c = (parse_digits ((sublist (0) (i) (ln)))))) ,
  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "n_len" ) )) # Int  |-> lenn)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> bx)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
|--
  “ ((INT_MIN) <= ((c * 10 ) + ((Znth i (app (ln) ((cons (0) ((@nil Z))))) 0) - 48 ) )) ”
.

Definition p144_simplify_safety_wit_24 := 
(
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (i: Z) (PreH1 : ((Znth i (app (ln) ((cons (0) ((@nil Z))))) 0) <> 47)) (PreH2 : (0 <= (lenx + 1 ))) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : (0 <= i)) (PreH22 : (i <= sn)) (PreH23 : (0 <= c)) (PreH24 : (c <= cn)) (PreH25 : (d = 0)) (PreH26 : (c = (parse_digits ((sublist (0) (i) (ln)))))) ,
  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "n_len" ) )) # Int  |-> lenn)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> bx)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
|--
  “ (((Znth i (app (ln) ((cons (0) ((@nil Z))))) 0) - 48 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth i (app (ln) ((cons (0) ((@nil Z))))) 0) - 48 )) ”
) \/
(
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (i: Z) (PreH1 : ((Znth i (app (ln) ((cons (0) ((@nil Z))))) 0) <> 47)) (PreH2 : (0 <= (lenx + 1 ))) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : (0 <= i)) (PreH22 : (i <= sn)) (PreH23 : (0 <= c)) (PreH24 : (c <= cn)) (PreH25 : (d = 0)) (PreH26 : (c = (parse_digits ((sublist (0) (i) (ln)))))) ,
  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "n_len" ) )) # Int  |-> lenn)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> bx)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
|--
  “ (((Znth i (app (ln) ((cons (0) ((@nil Z))))) 0) - 48 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth i (app (ln) ((cons (0) ((@nil Z))))) 0) - 48 )) ”
).

Definition p144_simplify_safety_wit_24_split_goal_1 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (i: Z) (PreH1 : ((Znth i (app (ln) ((cons (0) ((@nil Z))))) 0) <> 47)) (PreH2 : (0 <= (lenx + 1 ))) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : (0 <= i)) (PreH22 : (i <= sn)) (PreH23 : (0 <= c)) (PreH24 : (c <= cn)) (PreH25 : (d = 0)) (PreH26 : (c = (parse_digits ((sublist (0) (i) (ln)))))) ,
  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "n_len" ) )) # Int  |-> lenn)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> bx)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
|--
  “ (((Znth i (app (ln) ((cons (0) ((@nil Z))))) 0) - 48 ) <= INT_MAX) ”
.

Definition p144_simplify_safety_wit_24_split_goal_2 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (i: Z) (PreH1 : ((Znth i (app (ln) ((cons (0) ((@nil Z))))) 0) <> 47)) (PreH2 : (0 <= (lenx + 1 ))) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : (0 <= i)) (PreH22 : (i <= sn)) (PreH23 : (0 <= c)) (PreH24 : (c <= cn)) (PreH25 : (d = 0)) (PreH26 : (c = (parse_digits ((sublist (0) (i) (ln)))))) ,
  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "n_len" ) )) # Int  |-> lenn)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> bx)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
|--
  “ ((INT_MIN) <= ((Znth i (app (ln) ((cons (0) ((@nil Z))))) 0) - 48 )) ”
.

Definition p144_simplify_safety_wit_25 := 
(
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (i: Z) (PreH1 : ((Znth i (app (ln) ((cons (0) ((@nil Z))))) 0) <> 47)) (PreH2 : (0 <= (lenx + 1 ))) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : (0 <= i)) (PreH22 : (i <= sn)) (PreH23 : (0 <= c)) (PreH24 : (c <= cn)) (PreH25 : (d = 0)) (PreH26 : (c = (parse_digits ((sublist (0) (i) (ln)))))) ,
  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "n_len" ) )) # Int  |-> lenn)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> bx)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
|--
  “ ((c * 10 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (c * 10 )) ”
) \/
(
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (i: Z) (PreH1 : ((Znth i (app (ln) ((cons (0) ((@nil Z))))) 0) <> 47)) (PreH2 : (0 <= (lenx + 1 ))) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : (0 <= i)) (PreH22 : (i <= sn)) (PreH23 : (0 <= c)) (PreH24 : (c <= cn)) (PreH25 : (d = 0)) (PreH26 : (c = (parse_digits ((sublist (0) (i) (ln)))))) ,
  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "n_len" ) )) # Int  |-> lenn)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> bx)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
|--
  “ ((c * 10 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (c * 10 )) ”
).

Definition p144_simplify_safety_wit_25_split_goal_1 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (i: Z) (PreH1 : ((Znth i (app (ln) ((cons (0) ((@nil Z))))) 0) <> 47)) (PreH2 : (0 <= (lenx + 1 ))) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : (0 <= i)) (PreH22 : (i <= sn)) (PreH23 : (0 <= c)) (PreH24 : (c <= cn)) (PreH25 : (d = 0)) (PreH26 : (c = (parse_digits ((sublist (0) (i) (ln)))))) ,
  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "n_len" ) )) # Int  |-> lenn)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> bx)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
|--
  “ ((c * 10 ) <= INT_MAX) ”
.

Definition p144_simplify_safety_wit_25_split_goal_2 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (i: Z) (PreH1 : ((Znth i (app (ln) ((cons (0) ((@nil Z))))) 0) <> 47)) (PreH2 : (0 <= (lenx + 1 ))) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : (0 <= i)) (PreH22 : (i <= sn)) (PreH23 : (0 <= c)) (PreH24 : (c <= cn)) (PreH25 : (d = 0)) (PreH26 : (c = (parse_digits ((sublist (0) (i) (ln)))))) ,
  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "n_len" ) )) # Int  |-> lenn)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> bx)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
|--
  “ ((INT_MIN) <= (c * 10 )) ”
.

Definition p144_simplify_safety_wit_26 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (i: Z) (PreH1 : ((Znth i (app (ln) ((cons (0) ((@nil Z))))) 0) <> 47)) (PreH2 : (0 <= (lenx + 1 ))) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : (0 <= i)) (PreH22 : (i <= sn)) (PreH23 : (0 <= c)) (PreH24 : (c <= cn)) (PreH25 : (d = 0)) (PreH26 : (c = (parse_digits ((sublist (0) (i) (ln)))))) ,
  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "n_len" ) )) # Int  |-> lenn)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> bx)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p144_simplify_safety_wit_27 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (i: Z) (PreH1 : ((Znth i (app (ln) ((cons (0) ((@nil Z))))) 0) <> 47)) (PreH2 : (0 <= (lenx + 1 ))) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : (0 <= i)) (PreH22 : (i <= sn)) (PreH23 : (0 <= c)) (PreH24 : (c <= cn)) (PreH25 : (d = 0)) (PreH26 : (c = (parse_digits ((sublist (0) (i) (ln)))))) ,
  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "n_len" ) )) # Int  |-> lenn)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> bx)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
|--
  “ (48 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 48) ”
.

Definition p144_simplify_safety_wit_28 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (i: Z) (PreH1 : ((Znth i (app (ln) ((cons (0) ((@nil Z))))) 0) <> 47)) (PreH2 : (0 <= (lenx + 1 ))) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : (0 <= i)) (PreH22 : (i <= sn)) (PreH23 : (0 <= c)) (PreH24 : (c <= cn)) (PreH25 : (d = 0)) (PreH26 : (c = (parse_digits ((sublist (0) (i) (ln)))))) ,
  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "n_len" ) )) # Int  |-> lenn)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> bx)
  **  ((( &( "c" ) )) # Int  |-> ((c * 10 ) + ((Znth i (app (ln) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p144_simplify_safety_wit_29 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (PreH1 : (0 <= lenx)) (PreH2 : (lenx < INT_MAX)) (PreH3 : (0 <= lenn)) (PreH4 : (lenn < INT_MAX)) (PreH5 : ((Zlength (lx)) = lenx)) (PreH6 : ((Zlength (ln)) = lenn)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH9 : (problem_144_pre lx ln )) (PreH10 : (ascii_range lx )) (PreH11 : (ascii_range ln )) (PreH12 : (fraction_parts lx sx ax bx )) (PreH13 : (fraction_parts ln sn cn dn )) (PreH14 : (fraction_values_safe ax bx cn dn )) (PreH15 : (0 < sx)) (PreH16 : (sx < lenx)) (PreH17 : (0 < sn)) (PreH18 : (sn < lenn)) (PreH19 : (d = 0)) ,
  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "n_len" ) )) # Int  |-> lenn)
  **  ((( &( "i" ) )) # Int  |-> sn)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> bx)
  **  ((( &( "c" ) )) # Int  |-> cn)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ ((sn + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (sn + 1 )) ”
.

Definition p144_simplify_safety_wit_30 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (PreH1 : (0 <= lenx)) (PreH2 : (lenx < INT_MAX)) (PreH3 : (0 <= lenn)) (PreH4 : (lenn < INT_MAX)) (PreH5 : ((Zlength (lx)) = lenx)) (PreH6 : ((Zlength (ln)) = lenn)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH9 : (problem_144_pre lx ln )) (PreH10 : (ascii_range lx )) (PreH11 : (ascii_range ln )) (PreH12 : (fraction_parts lx sx ax bx )) (PreH13 : (fraction_parts ln sn cn dn )) (PreH14 : (fraction_values_safe ax bx cn dn )) (PreH15 : (0 < sx)) (PreH16 : (sx < lenx)) (PreH17 : (0 < sn)) (PreH18 : (sn < lenn)) (PreH19 : (d = 0)) ,
  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "n_len" ) )) # Int  |-> lenn)
  **  ((( &( "i" ) )) # Int  |-> sn)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> bx)
  **  ((( &( "c" ) )) # Int  |-> cn)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p144_simplify_safety_wit_31 := 
(
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (i: Z) (PreH1 : (0 <= (lenx + 1 ))) (PreH2 : (i < lenn)) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : ((sn + 1 ) <= i)) (PreH22 : (i <= lenn)) (PreH23 : (0 <= d)) (PreH24 : (d <= dn)) (PreH25 : (d = (parse_digits ((sublist ((sn + 1 )) (i) (ln)))))) ,
  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "n_len" ) )) # Int  |-> lenn)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> bx)
  **  ((( &( "c" ) )) # Int  |-> cn)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
|--
  “ (((d * 10 ) + ((Znth i (app (ln) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((d * 10 ) + ((Znth i (app (ln) ((cons (0) ((@nil Z))))) 0) - 48 ) )) ”
) \/
(
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (i: Z) (PreH1 : (0 <= (lenx + 1 ))) (PreH2 : (i < lenn)) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : ((sn + 1 ) <= i)) (PreH22 : (i <= lenn)) (PreH23 : (0 <= d)) (PreH24 : (d <= dn)) (PreH25 : (d = (parse_digits ((sublist ((sn + 1 )) (i) (ln)))))) ,
  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "n_len" ) )) # Int  |-> lenn)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> bx)
  **  ((( &( "c" ) )) # Int  |-> cn)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
|--
  “ (((d * 10 ) + ((Znth i (app (ln) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((d * 10 ) + ((Znth i (app (ln) ((cons (0) ((@nil Z))))) 0) - 48 ) )) ”
).

Definition p144_simplify_safety_wit_31_split_goal_1 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (i: Z) (PreH1 : (0 <= (lenx + 1 ))) (PreH2 : (i < lenn)) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : ((sn + 1 ) <= i)) (PreH22 : (i <= lenn)) (PreH23 : (0 <= d)) (PreH24 : (d <= dn)) (PreH25 : (d = (parse_digits ((sublist ((sn + 1 )) (i) (ln)))))) ,
  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "n_len" ) )) # Int  |-> lenn)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> bx)
  **  ((( &( "c" ) )) # Int  |-> cn)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
|--
  “ (((d * 10 ) + ((Znth i (app (ln) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= INT_MAX) ”
.

Definition p144_simplify_safety_wit_31_split_goal_2 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (i: Z) (PreH1 : (0 <= (lenx + 1 ))) (PreH2 : (i < lenn)) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : ((sn + 1 ) <= i)) (PreH22 : (i <= lenn)) (PreH23 : (0 <= d)) (PreH24 : (d <= dn)) (PreH25 : (d = (parse_digits ((sublist ((sn + 1 )) (i) (ln)))))) ,
  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "n_len" ) )) # Int  |-> lenn)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> bx)
  **  ((( &( "c" ) )) # Int  |-> cn)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
|--
  “ ((INT_MIN) <= ((d * 10 ) + ((Znth i (app (ln) ((cons (0) ((@nil Z))))) 0) - 48 ) )) ”
.

Definition p144_simplify_safety_wit_32 := 
(
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (i: Z) (PreH1 : (0 <= (lenx + 1 ))) (PreH2 : (i < lenn)) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : ((sn + 1 ) <= i)) (PreH22 : (i <= lenn)) (PreH23 : (0 <= d)) (PreH24 : (d <= dn)) (PreH25 : (d = (parse_digits ((sublist ((sn + 1 )) (i) (ln)))))) ,
  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "n_len" ) )) # Int  |-> lenn)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> bx)
  **  ((( &( "c" ) )) # Int  |-> cn)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
|--
  “ (((Znth i (app (ln) ((cons (0) ((@nil Z))))) 0) - 48 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth i (app (ln) ((cons (0) ((@nil Z))))) 0) - 48 )) ”
) \/
(
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (i: Z) (PreH1 : (0 <= (lenx + 1 ))) (PreH2 : (i < lenn)) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : ((sn + 1 ) <= i)) (PreH22 : (i <= lenn)) (PreH23 : (0 <= d)) (PreH24 : (d <= dn)) (PreH25 : (d = (parse_digits ((sublist ((sn + 1 )) (i) (ln)))))) ,
  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "n_len" ) )) # Int  |-> lenn)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> bx)
  **  ((( &( "c" ) )) # Int  |-> cn)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
|--
  “ (((Znth i (app (ln) ((cons (0) ((@nil Z))))) 0) - 48 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth i (app (ln) ((cons (0) ((@nil Z))))) 0) - 48 )) ”
).

Definition p144_simplify_safety_wit_32_split_goal_1 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (i: Z) (PreH1 : (0 <= (lenx + 1 ))) (PreH2 : (i < lenn)) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : ((sn + 1 ) <= i)) (PreH22 : (i <= lenn)) (PreH23 : (0 <= d)) (PreH24 : (d <= dn)) (PreH25 : (d = (parse_digits ((sublist ((sn + 1 )) (i) (ln)))))) ,
  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "n_len" ) )) # Int  |-> lenn)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> bx)
  **  ((( &( "c" ) )) # Int  |-> cn)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
|--
  “ (((Znth i (app (ln) ((cons (0) ((@nil Z))))) 0) - 48 ) <= INT_MAX) ”
.

Definition p144_simplify_safety_wit_32_split_goal_2 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (i: Z) (PreH1 : (0 <= (lenx + 1 ))) (PreH2 : (i < lenn)) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : ((sn + 1 ) <= i)) (PreH22 : (i <= lenn)) (PreH23 : (0 <= d)) (PreH24 : (d <= dn)) (PreH25 : (d = (parse_digits ((sublist ((sn + 1 )) (i) (ln)))))) ,
  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "n_len" ) )) # Int  |-> lenn)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> bx)
  **  ((( &( "c" ) )) # Int  |-> cn)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
|--
  “ ((INT_MIN) <= ((Znth i (app (ln) ((cons (0) ((@nil Z))))) 0) - 48 )) ”
.

Definition p144_simplify_safety_wit_33 := 
(
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (i: Z) (PreH1 : (i < lenn)) (PreH2 : (0 <= lenx)) (PreH3 : (lenx < INT_MAX)) (PreH4 : (0 <= lenn)) (PreH5 : (lenn < INT_MAX)) (PreH6 : ((Zlength (lx)) = lenx)) (PreH7 : ((Zlength (ln)) = lenn)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH10 : (problem_144_pre lx ln )) (PreH11 : (ascii_range lx )) (PreH12 : (ascii_range ln )) (PreH13 : (fraction_parts lx sx ax bx )) (PreH14 : (fraction_parts ln sn cn dn )) (PreH15 : (fraction_values_safe ax bx cn dn )) (PreH16 : (0 < sx)) (PreH17 : (sx < lenx)) (PreH18 : (0 < sn)) (PreH19 : (sn < lenn)) (PreH20 : ((sn + 1 ) <= i)) (PreH21 : (i <= lenn)) (PreH22 : (0 <= d)) (PreH23 : (d <= dn)) (PreH24 : (d = (parse_digits ((sublist ((sn + 1 )) (i) (ln)))))) ,
  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "n_len" ) )) # Int  |-> lenn)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> bx)
  **  ((( &( "c" ) )) # Int  |-> cn)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ ((d * 10 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (d * 10 )) ”
) \/
(
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (i: Z) (PreH1 : (i < lenn)) (PreH2 : (0 <= lenx)) (PreH3 : (lenx < INT_MAX)) (PreH4 : (0 <= lenn)) (PreH5 : (lenn < INT_MAX)) (PreH6 : ((Zlength (lx)) = lenx)) (PreH7 : ((Zlength (ln)) = lenn)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH10 : (problem_144_pre lx ln )) (PreH11 : (ascii_range lx )) (PreH12 : (ascii_range ln )) (PreH13 : (fraction_parts lx sx ax bx )) (PreH14 : (fraction_parts ln sn cn dn )) (PreH15 : (fraction_values_safe ax bx cn dn )) (PreH16 : (0 < sx)) (PreH17 : (sx < lenx)) (PreH18 : (0 < sn)) (PreH19 : (sn < lenn)) (PreH20 : ((sn + 1 ) <= i)) (PreH21 : (i <= lenn)) (PreH22 : (0 <= d)) (PreH23 : (d <= dn)) (PreH24 : (d = (parse_digits ((sublist ((sn + 1 )) (i) (ln)))))) ,
  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "n_len" ) )) # Int  |-> lenn)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> bx)
  **  ((( &( "c" ) )) # Int  |-> cn)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ ((d * 10 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (d * 10 )) ”
).

Definition p144_simplify_safety_wit_33_split_goal_1 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (i: Z) (PreH1 : (i < lenn)) (PreH2 : (0 <= lenx)) (PreH3 : (lenx < INT_MAX)) (PreH4 : (0 <= lenn)) (PreH5 : (lenn < INT_MAX)) (PreH6 : ((Zlength (lx)) = lenx)) (PreH7 : ((Zlength (ln)) = lenn)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH10 : (problem_144_pre lx ln )) (PreH11 : (ascii_range lx )) (PreH12 : (ascii_range ln )) (PreH13 : (fraction_parts lx sx ax bx )) (PreH14 : (fraction_parts ln sn cn dn )) (PreH15 : (fraction_values_safe ax bx cn dn )) (PreH16 : (0 < sx)) (PreH17 : (sx < lenx)) (PreH18 : (0 < sn)) (PreH19 : (sn < lenn)) (PreH20 : ((sn + 1 ) <= i)) (PreH21 : (i <= lenn)) (PreH22 : (0 <= d)) (PreH23 : (d <= dn)) (PreH24 : (d = (parse_digits ((sublist ((sn + 1 )) (i) (ln)))))) ,
  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "n_len" ) )) # Int  |-> lenn)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> bx)
  **  ((( &( "c" ) )) # Int  |-> cn)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ ((d * 10 ) <= INT_MAX) ”
.

Definition p144_simplify_safety_wit_33_split_goal_2 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (i: Z) (PreH1 : (i < lenn)) (PreH2 : (0 <= lenx)) (PreH3 : (lenx < INT_MAX)) (PreH4 : (0 <= lenn)) (PreH5 : (lenn < INT_MAX)) (PreH6 : ((Zlength (lx)) = lenx)) (PreH7 : ((Zlength (ln)) = lenn)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH10 : (problem_144_pre lx ln )) (PreH11 : (ascii_range lx )) (PreH12 : (ascii_range ln )) (PreH13 : (fraction_parts lx sx ax bx )) (PreH14 : (fraction_parts ln sn cn dn )) (PreH15 : (fraction_values_safe ax bx cn dn )) (PreH16 : (0 < sx)) (PreH17 : (sx < lenx)) (PreH18 : (0 < sn)) (PreH19 : (sn < lenn)) (PreH20 : ((sn + 1 ) <= i)) (PreH21 : (i <= lenn)) (PreH22 : (0 <= d)) (PreH23 : (d <= dn)) (PreH24 : (d = (parse_digits ((sublist ((sn + 1 )) (i) (ln)))))) ,
  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "n_len" ) )) # Int  |-> lenn)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> bx)
  **  ((( &( "c" ) )) # Int  |-> cn)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ ((INT_MIN) <= (d * 10 )) ”
.

Definition p144_simplify_safety_wit_34 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (i: Z) (PreH1 : (i < lenn)) (PreH2 : (0 <= lenx)) (PreH3 : (lenx < INT_MAX)) (PreH4 : (0 <= lenn)) (PreH5 : (lenn < INT_MAX)) (PreH6 : ((Zlength (lx)) = lenx)) (PreH7 : ((Zlength (ln)) = lenn)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH10 : (problem_144_pre lx ln )) (PreH11 : (ascii_range lx )) (PreH12 : (ascii_range ln )) (PreH13 : (fraction_parts lx sx ax bx )) (PreH14 : (fraction_parts ln sn cn dn )) (PreH15 : (fraction_values_safe ax bx cn dn )) (PreH16 : (0 < sx)) (PreH17 : (sx < lenx)) (PreH18 : (0 < sn)) (PreH19 : (sn < lenn)) (PreH20 : ((sn + 1 ) <= i)) (PreH21 : (i <= lenn)) (PreH22 : (0 <= d)) (PreH23 : (d <= dn)) (PreH24 : (d = (parse_digits ((sublist ((sn + 1 )) (i) (ln)))))) ,
  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "n_len" ) )) # Int  |-> lenn)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> bx)
  **  ((( &( "c" ) )) # Int  |-> cn)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p144_simplify_safety_wit_35 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (i: Z) (PreH1 : (0 <= (lenx + 1 ))) (PreH2 : (i < lenn)) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : ((sn + 1 ) <= i)) (PreH22 : (i <= lenn)) (PreH23 : (0 <= d)) (PreH24 : (d <= dn)) (PreH25 : (d = (parse_digits ((sublist ((sn + 1 )) (i) (ln)))))) ,
  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "n_len" ) )) # Int  |-> lenn)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> bx)
  **  ((( &( "c" ) )) # Int  |-> cn)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
|--
  “ (48 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 48) ”
.

Definition p144_simplify_safety_wit_36 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (i: Z) (PreH1 : (0 <= (lenx + 1 ))) (PreH2 : (i < lenn)) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : ((sn + 1 ) <= i)) (PreH22 : (i <= lenn)) (PreH23 : (0 <= d)) (PreH24 : (d <= dn)) (PreH25 : (d = (parse_digits ((sublist ((sn + 1 )) (i) (ln)))))) ,
  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "n_len" ) )) # Int  |-> lenn)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> bx)
  **  ((( &( "c" ) )) # Int  |-> cn)
  **  ((( &( "d" ) )) # Int  |-> ((d * 10 ) + ((Znth i (app (ln) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p144_simplify_safety_wit_37 := 
(
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (i: Z) (PreH1 : (i >= lenn)) (PreH2 : (0 <= lenx)) (PreH3 : (lenx < INT_MAX)) (PreH4 : (0 <= lenn)) (PreH5 : (lenn < INT_MAX)) (PreH6 : ((Zlength (lx)) = lenx)) (PreH7 : ((Zlength (ln)) = lenn)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH10 : (problem_144_pre lx ln )) (PreH11 : (ascii_range lx )) (PreH12 : (ascii_range ln )) (PreH13 : (fraction_parts lx sx ax bx )) (PreH14 : (fraction_parts ln sn cn dn )) (PreH15 : (fraction_values_safe ax bx cn dn )) (PreH16 : (0 < sx)) (PreH17 : (sx < lenx)) (PreH18 : (0 < sn)) (PreH19 : (sn < lenn)) (PreH20 : ((sn + 1 ) <= i)) (PreH21 : (i <= lenn)) (PreH22 : (0 <= d)) (PreH23 : (d <= dn)) (PreH24 : (d = (parse_digits ((sublist ((sn + 1 )) (i) (ln)))))) ,
  ((( &( "product_num" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "n_len" ) )) # Int  |-> lenn)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> bx)
  **  ((( &( "c" ) )) # Int  |-> cn)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ ((ax * cn ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (ax * cn )) ”
) \/
(
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (i: Z) (PreH1 : (i >= lenn)) (PreH2 : (0 <= lenx)) (PreH3 : (lenx < INT_MAX)) (PreH4 : (0 <= lenn)) (PreH5 : (lenn < INT_MAX)) (PreH6 : ((Zlength (lx)) = lenx)) (PreH7 : ((Zlength (ln)) = lenn)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH10 : (problem_144_pre lx ln )) (PreH11 : (ascii_range lx )) (PreH12 : (ascii_range ln )) (PreH13 : (fraction_parts lx sx ax bx )) (PreH14 : (fraction_parts ln sn cn dn )) (PreH15 : (fraction_values_safe ax bx cn dn )) (PreH16 : (0 < sx)) (PreH17 : (sx < lenx)) (PreH18 : (0 < sn)) (PreH19 : (sn < lenn)) (PreH20 : ((sn + 1 ) <= i)) (PreH21 : (i <= lenn)) (PreH22 : (0 <= d)) (PreH23 : (d <= dn)) (PreH24 : (d = (parse_digits ((sublist ((sn + 1 )) (i) (ln)))))) ,
  ((( &( "product_num" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "n_len" ) )) # Int  |-> lenn)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> bx)
  **  ((( &( "c" ) )) # Int  |-> cn)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ ((ax * cn ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (ax * cn )) ”
).

Definition p144_simplify_safety_wit_37_split_goal_1 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (i: Z) (PreH1 : (i >= lenn)) (PreH2 : (0 <= lenx)) (PreH3 : (lenx < INT_MAX)) (PreH4 : (0 <= lenn)) (PreH5 : (lenn < INT_MAX)) (PreH6 : ((Zlength (lx)) = lenx)) (PreH7 : ((Zlength (ln)) = lenn)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH10 : (problem_144_pre lx ln )) (PreH11 : (ascii_range lx )) (PreH12 : (ascii_range ln )) (PreH13 : (fraction_parts lx sx ax bx )) (PreH14 : (fraction_parts ln sn cn dn )) (PreH15 : (fraction_values_safe ax bx cn dn )) (PreH16 : (0 < sx)) (PreH17 : (sx < lenx)) (PreH18 : (0 < sn)) (PreH19 : (sn < lenn)) (PreH20 : ((sn + 1 ) <= i)) (PreH21 : (i <= lenn)) (PreH22 : (0 <= d)) (PreH23 : (d <= dn)) (PreH24 : (d = (parse_digits ((sublist ((sn + 1 )) (i) (ln)))))) ,
  ((( &( "product_num" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "n_len" ) )) # Int  |-> lenn)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> bx)
  **  ((( &( "c" ) )) # Int  |-> cn)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ ((ax * cn ) <= INT_MAX) ”
.

Definition p144_simplify_safety_wit_37_split_goal_2 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (i: Z) (PreH1 : (i >= lenn)) (PreH2 : (0 <= lenx)) (PreH3 : (lenx < INT_MAX)) (PreH4 : (0 <= lenn)) (PreH5 : (lenn < INT_MAX)) (PreH6 : ((Zlength (lx)) = lenx)) (PreH7 : ((Zlength (ln)) = lenn)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH10 : (problem_144_pre lx ln )) (PreH11 : (ascii_range lx )) (PreH12 : (ascii_range ln )) (PreH13 : (fraction_parts lx sx ax bx )) (PreH14 : (fraction_parts ln sn cn dn )) (PreH15 : (fraction_values_safe ax bx cn dn )) (PreH16 : (0 < sx)) (PreH17 : (sx < lenx)) (PreH18 : (0 < sn)) (PreH19 : (sn < lenn)) (PreH20 : ((sn + 1 ) <= i)) (PreH21 : (i <= lenn)) (PreH22 : (0 <= d)) (PreH23 : (d <= dn)) (PreH24 : (d = (parse_digits ((sublist ((sn + 1 )) (i) (ln)))))) ,
  ((( &( "product_num" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "n_len" ) )) # Int  |-> lenn)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> bx)
  **  ((( &( "c" ) )) # Int  |-> cn)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ ((INT_MIN) <= (ax * cn )) ”
.

Definition p144_simplify_safety_wit_38 := 
(
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (i: Z) (PreH1 : (i >= lenn)) (PreH2 : (0 <= lenx)) (PreH3 : (lenx < INT_MAX)) (PreH4 : (0 <= lenn)) (PreH5 : (lenn < INT_MAX)) (PreH6 : ((Zlength (lx)) = lenx)) (PreH7 : ((Zlength (ln)) = lenn)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH10 : (problem_144_pre lx ln )) (PreH11 : (ascii_range lx )) (PreH12 : (ascii_range ln )) (PreH13 : (fraction_parts lx sx ax bx )) (PreH14 : (fraction_parts ln sn cn dn )) (PreH15 : (fraction_values_safe ax bx cn dn )) (PreH16 : (0 < sx)) (PreH17 : (sx < lenx)) (PreH18 : (0 < sn)) (PreH19 : (sn < lenn)) (PreH20 : ((sn + 1 ) <= i)) (PreH21 : (i <= lenn)) (PreH22 : (0 <= d)) (PreH23 : (d <= dn)) (PreH24 : (d = (parse_digits ((sublist ((sn + 1 )) (i) (ln)))))) ,
  ((( &( "product_den" ) )) # Int  |->_)
  **  ((( &( "product_num" ) )) # Int  |-> (ax * cn ))
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "n_len" ) )) # Int  |-> lenn)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> bx)
  **  ((( &( "c" ) )) # Int  |-> cn)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ ((bx * d ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (bx * d )) ”
) \/
(
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (i: Z) (PreH1 : (i >= lenn)) (PreH2 : (0 <= lenx)) (PreH3 : (lenx < INT_MAX)) (PreH4 : (0 <= lenn)) (PreH5 : (lenn < INT_MAX)) (PreH6 : ((Zlength (lx)) = lenx)) (PreH7 : ((Zlength (ln)) = lenn)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH10 : (problem_144_pre lx ln )) (PreH11 : (ascii_range lx )) (PreH12 : (ascii_range ln )) (PreH13 : (fraction_parts lx sx ax bx )) (PreH14 : (fraction_parts ln sn cn dn )) (PreH15 : (fraction_values_safe ax bx cn dn )) (PreH16 : (0 < sx)) (PreH17 : (sx < lenx)) (PreH18 : (0 < sn)) (PreH19 : (sn < lenn)) (PreH20 : ((sn + 1 ) <= i)) (PreH21 : (i <= lenn)) (PreH22 : (0 <= d)) (PreH23 : (d <= dn)) (PreH24 : (d = (parse_digits ((sublist ((sn + 1 )) (i) (ln)))))) ,
  ((( &( "product_den" ) )) # Int  |->_)
  **  ((( &( "product_num" ) )) # Int  |-> (ax * cn ))
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "n_len" ) )) # Int  |-> lenn)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> bx)
  **  ((( &( "c" ) )) # Int  |-> cn)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ ((bx * d ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (bx * d )) ”
).

Definition p144_simplify_safety_wit_38_split_goal_1 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (i: Z) (PreH1 : (i >= lenn)) (PreH2 : (0 <= lenx)) (PreH3 : (lenx < INT_MAX)) (PreH4 : (0 <= lenn)) (PreH5 : (lenn < INT_MAX)) (PreH6 : ((Zlength (lx)) = lenx)) (PreH7 : ((Zlength (ln)) = lenn)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH10 : (problem_144_pre lx ln )) (PreH11 : (ascii_range lx )) (PreH12 : (ascii_range ln )) (PreH13 : (fraction_parts lx sx ax bx )) (PreH14 : (fraction_parts ln sn cn dn )) (PreH15 : (fraction_values_safe ax bx cn dn )) (PreH16 : (0 < sx)) (PreH17 : (sx < lenx)) (PreH18 : (0 < sn)) (PreH19 : (sn < lenn)) (PreH20 : ((sn + 1 ) <= i)) (PreH21 : (i <= lenn)) (PreH22 : (0 <= d)) (PreH23 : (d <= dn)) (PreH24 : (d = (parse_digits ((sublist ((sn + 1 )) (i) (ln)))))) ,
  ((( &( "product_den" ) )) # Int  |->_)
  **  ((( &( "product_num" ) )) # Int  |-> (ax * cn ))
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "n_len" ) )) # Int  |-> lenn)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> bx)
  **  ((( &( "c" ) )) # Int  |-> cn)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ ((bx * d ) <= INT_MAX) ”
.

Definition p144_simplify_safety_wit_38_split_goal_2 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (i: Z) (PreH1 : (i >= lenn)) (PreH2 : (0 <= lenx)) (PreH3 : (lenx < INT_MAX)) (PreH4 : (0 <= lenn)) (PreH5 : (lenn < INT_MAX)) (PreH6 : ((Zlength (lx)) = lenx)) (PreH7 : ((Zlength (ln)) = lenn)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH10 : (problem_144_pre lx ln )) (PreH11 : (ascii_range lx )) (PreH12 : (ascii_range ln )) (PreH13 : (fraction_parts lx sx ax bx )) (PreH14 : (fraction_parts ln sn cn dn )) (PreH15 : (fraction_values_safe ax bx cn dn )) (PreH16 : (0 < sx)) (PreH17 : (sx < lenx)) (PreH18 : (0 < sn)) (PreH19 : (sn < lenn)) (PreH20 : ((sn + 1 ) <= i)) (PreH21 : (i <= lenn)) (PreH22 : (0 <= d)) (PreH23 : (d <= dn)) (PreH24 : (d = (parse_digits ((sublist ((sn + 1 )) (i) (ln)))))) ,
  ((( &( "product_den" ) )) # Int  |->_)
  **  ((( &( "product_num" ) )) # Int  |-> (ax * cn ))
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "n_len" ) )) # Int  |-> lenn)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> bx)
  **  ((( &( "c" ) )) # Int  |-> cn)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ ((INT_MIN) <= (bx * d )) ”
.

Definition p144_simplify_safety_wit_39 := 
(
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (i: Z) (PreH1 : (i >= lenn)) (PreH2 : (0 <= lenx)) (PreH3 : (lenx < INT_MAX)) (PreH4 : (0 <= lenn)) (PreH5 : (lenn < INT_MAX)) (PreH6 : ((Zlength (lx)) = lenx)) (PreH7 : ((Zlength (ln)) = lenn)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH10 : (problem_144_pre lx ln )) (PreH11 : (ascii_range lx )) (PreH12 : (ascii_range ln )) (PreH13 : (fraction_parts lx sx ax bx )) (PreH14 : (fraction_parts ln sn cn dn )) (PreH15 : (fraction_values_safe ax bx cn dn )) (PreH16 : (0 < sx)) (PreH17 : (sx < lenx)) (PreH18 : (0 < sn)) (PreH19 : (sn < lenn)) (PreH20 : ((sn + 1 ) <= i)) (PreH21 : (i <= lenn)) (PreH22 : (0 <= d)) (PreH23 : (d <= dn)) (PreH24 : (d = (parse_digits ((sublist ((sn + 1 )) (i) (ln)))))) ,
  ((( &( "product_den" ) )) # Int  |-> (bx * d ))
  **  ((( &( "product_num" ) )) # Int  |-> (ax * cn ))
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "n_len" ) )) # Int  |-> lenn)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> bx)
  **  ((( &( "c" ) )) # Int  |-> cn)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ (((ax * cn ) <> (INT_MIN)) \/ ((bx * d ) <> (-1))) ” 
  &&  “ ((bx * d ) <> 0) ”
) \/
(
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (i: Z) (PreH1 : (i >= lenn)) (PreH2 : (0 <= lenx)) (PreH3 : (lenx < INT_MAX)) (PreH4 : (0 <= lenn)) (PreH5 : (lenn < INT_MAX)) (PreH6 : ((Zlength (lx)) = lenx)) (PreH7 : ((Zlength (ln)) = lenn)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH10 : (problem_144_pre lx ln )) (PreH11 : (ascii_range lx )) (PreH12 : (ascii_range ln )) (PreH13 : (fraction_parts lx sx ax bx )) (PreH14 : (fraction_parts ln sn cn dn )) (PreH15 : (fraction_values_safe ax bx cn dn )) (PreH16 : (0 < sx)) (PreH17 : (sx < lenx)) (PreH18 : (0 < sn)) (PreH19 : (sn < lenn)) (PreH20 : ((sn + 1 ) <= i)) (PreH21 : (i <= lenn)) (PreH22 : (0 <= d)) (PreH23 : (d <= dn)) (PreH24 : (d = (parse_digits ((sublist ((sn + 1 )) (i) (ln)))))) ,
  ((( &( "product_den" ) )) # Int  |-> (bx * d ))
  **  ((( &( "product_num" ) )) # Int  |-> (ax * cn ))
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "n_len" ) )) # Int  |-> lenn)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> bx)
  **  ((( &( "c" ) )) # Int  |-> cn)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ (((ax * cn ) <> (INT_MIN)) \/ ((bx * d ) <> (-1))) ” 
  &&  “ ((bx * d ) <> 0) ”
).

Definition p144_simplify_safety_wit_39_split_goal_1 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (i: Z) (PreH1 : (i >= lenn)) (PreH2 : (0 <= lenx)) (PreH3 : (lenx < INT_MAX)) (PreH4 : (0 <= lenn)) (PreH5 : (lenn < INT_MAX)) (PreH6 : ((Zlength (lx)) = lenx)) (PreH7 : ((Zlength (ln)) = lenn)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH10 : (problem_144_pre lx ln )) (PreH11 : (ascii_range lx )) (PreH12 : (ascii_range ln )) (PreH13 : (fraction_parts lx sx ax bx )) (PreH14 : (fraction_parts ln sn cn dn )) (PreH15 : (fraction_values_safe ax bx cn dn )) (PreH16 : (0 < sx)) (PreH17 : (sx < lenx)) (PreH18 : (0 < sn)) (PreH19 : (sn < lenn)) (PreH20 : ((sn + 1 ) <= i)) (PreH21 : (i <= lenn)) (PreH22 : (0 <= d)) (PreH23 : (d <= dn)) (PreH24 : (d = (parse_digits ((sublist ((sn + 1 )) (i) (ln)))))) ,
  ((( &( "product_den" ) )) # Int  |-> (bx * d ))
  **  ((( &( "product_num" ) )) # Int  |-> (ax * cn ))
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "n_len" ) )) # Int  |-> lenn)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> bx)
  **  ((( &( "c" ) )) # Int  |-> cn)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ (((ax * cn ) <> (INT_MIN)) \/ ((bx * d ) <> (-1))) ”
.

Definition p144_simplify_safety_wit_39_split_goal_2 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (i: Z) (PreH1 : (i >= lenn)) (PreH2 : (0 <= lenx)) (PreH3 : (lenx < INT_MAX)) (PreH4 : (0 <= lenn)) (PreH5 : (lenn < INT_MAX)) (PreH6 : ((Zlength (lx)) = lenx)) (PreH7 : ((Zlength (ln)) = lenn)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH10 : (problem_144_pre lx ln )) (PreH11 : (ascii_range lx )) (PreH12 : (ascii_range ln )) (PreH13 : (fraction_parts lx sx ax bx )) (PreH14 : (fraction_parts ln sn cn dn )) (PreH15 : (fraction_values_safe ax bx cn dn )) (PreH16 : (0 < sx)) (PreH17 : (sx < lenx)) (PreH18 : (0 < sn)) (PreH19 : (sn < lenn)) (PreH20 : ((sn + 1 ) <= i)) (PreH21 : (i <= lenn)) (PreH22 : (0 <= d)) (PreH23 : (d <= dn)) (PreH24 : (d = (parse_digits ((sublist ((sn + 1 )) (i) (ln)))))) ,
  ((( &( "product_den" ) )) # Int  |-> (bx * d ))
  **  ((( &( "product_num" ) )) # Int  |-> (ax * cn ))
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "n_len" ) )) # Int  |-> lenn)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> bx)
  **  ((( &( "c" ) )) # Int  |-> cn)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ ((bx * d ) <> 0) ”
.

Definition p144_simplify_safety_wit_40 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (i: Z) (PreH1 : (i >= lenn)) (PreH2 : (0 <= lenx)) (PreH3 : (lenx < INT_MAX)) (PreH4 : (0 <= lenn)) (PreH5 : (lenn < INT_MAX)) (PreH6 : ((Zlength (lx)) = lenx)) (PreH7 : ((Zlength (ln)) = lenn)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH10 : (problem_144_pre lx ln )) (PreH11 : (ascii_range lx )) (PreH12 : (ascii_range ln )) (PreH13 : (fraction_parts lx sx ax bx )) (PreH14 : (fraction_parts ln sn cn dn )) (PreH15 : (fraction_values_safe ax bx cn dn )) (PreH16 : (0 < sx)) (PreH17 : (sx < lenx)) (PreH18 : (0 < sn)) (PreH19 : (sn < lenn)) (PreH20 : ((sn + 1 ) <= i)) (PreH21 : (i <= lenn)) (PreH22 : (0 <= d)) (PreH23 : (d <= dn)) (PreH24 : (d = (parse_digits ((sublist ((sn + 1 )) (i) (ln)))))) ,
  ((( &( "product_den" ) )) # Int  |-> (bx * d ))
  **  ((( &( "product_num" ) )) # Int  |-> (ax * cn ))
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "n_len" ) )) # Int  |-> lenn)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> bx)
  **  ((( &( "c" ) )) # Int  |-> cn)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p144_simplify_safety_wit_41 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (i: Z) (PreH1 : (((ax * cn ) % ( (bx * d ) ) ) = 0)) (PreH2 : (i >= lenn)) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : ((sn + 1 ) <= i)) (PreH22 : (i <= lenn)) (PreH23 : (0 <= d)) (PreH24 : (d <= dn)) (PreH25 : (d = (parse_digits ((sublist ((sn + 1 )) (i) (ln)))))) ,
  ((( &( "product_den" ) )) # Int  |-> (bx * d ))
  **  ((( &( "product_num" ) )) # Int  |-> (ax * cn ))
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "n_len" ) )) # Int  |-> lenn)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> bx)
  **  ((( &( "c" ) )) # Int  |-> cn)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p144_simplify_safety_wit_42 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (i: Z) (PreH1 : (((ax * cn ) % ( (bx * d ) ) ) <> 0)) (PreH2 : (i >= lenn)) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : ((sn + 1 ) <= i)) (PreH22 : (i <= lenn)) (PreH23 : (0 <= d)) (PreH24 : (d <= dn)) (PreH25 : (d = (parse_digits ((sublist ((sn + 1 )) (i) (ln)))))) ,
  ((( &( "product_den" ) )) # Int  |-> (bx * d ))
  **  ((( &( "product_num" ) )) # Int  |-> (ax * cn ))
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "n_len" ) )) # Int  |-> lenn)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> bx)
  **  ((( &( "c" ) )) # Int  |-> cn)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p144_simplify_entail_wit_1 := 
(
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (retval: Z) (PreH1 : (retval = lenx)) (PreH2 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenx)) -> ((Znth (k_3) (lx) (0)) <> 0))) (PreH3 : (0 <= (lenn + 1 ))) (PreH4 : (0 <= lenx)) (PreH5 : (lenx < INT_MAX)) (PreH6 : (0 <= lenn)) (PreH7 : (lenn < INT_MAX)) (PreH8 : (0 <= lenx)) (PreH9 : (lenx < INT_MAX)) (PreH10 : (0 <= lenn)) (PreH11 : (lenn < INT_MAX)) (PreH12 : ((Zlength (lx)) = lenx)) (PreH13 : ((Zlength (ln)) = lenn)) (PreH14 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < lenx)) -> ((Znth (k_4) (lx) (0)) <> 0))) (PreH15 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < lenn)) -> ((Znth (k_5) (ln) (0)) <> 0))) (PreH16 : (problem_144_pre lx ln )) (PreH17 : (ascii_range lx )) (PreH18 : (ascii_range ln )) (PreH19 : (fraction_parts lx sx ax bx )) (PreH20 : (fraction_parts ln sn cn dn )) (PreH21 : (fraction_values_safe ax bx cn dn )) (PreH22 : forall (k_6: Z) , (((0 <= k_6) /\ (k_6 < lenx)) -> ((Znth (k_6) (lx) (0)) <> 0))) (PreH23 : forall (k_7: Z) , (((0 <= k_7) /\ (k_7 < lenn)) -> ((Znth (k_7) (ln) (0)) <> 0))) ,
  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  ((( &( "x_len" ) )) # Int  |-> retval)
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= lenx) ” 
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
  &&  “ (0 < sx) ” 
  &&  “ (sx < lenx) ” 
  &&  “ (0 < sn) ” 
  &&  “ (sn < lenn) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= sx) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= ax) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = 0) ” 
  &&  “ (0 = (parse_digits ((sublist (0) (0) (lx))))) ”
  &&  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
) \/
(
forall (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (retval: Z) (PreH1 : (retval = lenx)) (PreH2 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenx)) -> ((Znth (k_3) (lx) (0)) <> 0))) (PreH3 : (0 <= (lenn + 1 ))) (PreH4 : (0 <= lenx)) (PreH5 : (lenx < INT_MAX)) (PreH6 : (0 <= lenn)) (PreH7 : (lenn < INT_MAX)) (PreH8 : (0 <= lenx)) (PreH9 : (lenx < INT_MAX)) (PreH10 : (0 <= lenn)) (PreH11 : (lenn < INT_MAX)) (PreH12 : ((Zlength (lx)) = lenx)) (PreH13 : ((Zlength (ln)) = lenn)) (PreH14 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < lenx)) -> ((Znth (k_4) (lx) (0)) <> 0))) (PreH15 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < lenn)) -> ((Znth (k_5) (ln) (0)) <> 0))) (PreH16 : (problem_144_pre lx ln )) (PreH17 : (ascii_range lx )) (PreH18 : (ascii_range ln )) (PreH19 : (fraction_parts lx sx ax bx )) (PreH20 : (fraction_parts ln sn cn dn )) (PreH21 : (fraction_values_safe ax bx cn dn )) (PreH22 : forall (k_6: Z) , (((0 <= k_6) /\ (k_6 < lenx)) -> ((Znth (k_6) (lx) (0)) <> 0))) (PreH23 : forall (k_7: Z) , (((0 <= k_7) /\ (k_7 < lenn)) -> ((Znth (k_7) (ln) (0)) <> 0))) ,
  TT && emp 
|--
  “ (0 = (parse_digits ((sublist (0) (0) (lx))))) ” 
  &&  “ (0 <= ax) ” 
  &&  “ (0 <= sx) ” 
  &&  “ (sn < lenn) ” 
  &&  “ (0 < sn) ” 
  &&  “ (sx < lenx) ” 
  &&  “ (0 < sx) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0)) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0)) ”
  &&  emp
).

Definition p144_simplify_entail_wit_1_split_goal_1 := 
forall (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (retval: Z) (PreH1 : (retval = lenx)) (PreH2 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenx)) -> ((Znth (k_3) (lx) (0)) <> 0))) (PreH3 : (0 <= (lenn + 1 ))) (PreH4 : (0 <= lenx)) (PreH5 : (lenx < INT_MAX)) (PreH6 : (0 <= lenn)) (PreH7 : (lenn < INT_MAX)) (PreH8 : (0 <= lenx)) (PreH9 : (lenx < INT_MAX)) (PreH10 : (0 <= lenn)) (PreH11 : (lenn < INT_MAX)) (PreH12 : ((Zlength (lx)) = lenx)) (PreH13 : ((Zlength (ln)) = lenn)) (PreH14 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < lenx)) -> ((Znth (k_4) (lx) (0)) <> 0))) (PreH15 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < lenn)) -> ((Znth (k_5) (ln) (0)) <> 0))) (PreH16 : (problem_144_pre lx ln )) (PreH17 : (ascii_range lx )) (PreH18 : (ascii_range ln )) (PreH19 : (fraction_parts lx sx ax bx )) (PreH20 : (fraction_parts ln sn cn dn )) (PreH21 : (fraction_values_safe ax bx cn dn )) (PreH22 : forall (k_6: Z) , (((0 <= k_6) /\ (k_6 < lenx)) -> ((Znth (k_6) (lx) (0)) <> 0))) (PreH23 : forall (k_7: Z) , (((0 <= k_7) /\ (k_7 < lenn)) -> ((Znth (k_7) (ln) (0)) <> 0))) ,
  (0 = (parse_digits ((sublist (0) (0) (lx)))))
.

Definition p144_simplify_entail_wit_1_split_goal_2 := 
forall (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (retval: Z) (PreH1 : (retval = lenx)) (PreH2 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenx)) -> ((Znth (k_3) (lx) (0)) <> 0))) (PreH3 : (0 <= (lenn + 1 ))) (PreH4 : (0 <= lenx)) (PreH5 : (lenx < INT_MAX)) (PreH6 : (0 <= lenn)) (PreH7 : (lenn < INT_MAX)) (PreH8 : (0 <= lenx)) (PreH9 : (lenx < INT_MAX)) (PreH10 : (0 <= lenn)) (PreH11 : (lenn < INT_MAX)) (PreH12 : ((Zlength (lx)) = lenx)) (PreH13 : ((Zlength (ln)) = lenn)) (PreH14 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < lenx)) -> ((Znth (k_4) (lx) (0)) <> 0))) (PreH15 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < lenn)) -> ((Znth (k_5) (ln) (0)) <> 0))) (PreH16 : (problem_144_pre lx ln )) (PreH17 : (ascii_range lx )) (PreH18 : (ascii_range ln )) (PreH19 : (fraction_parts lx sx ax bx )) (PreH20 : (fraction_parts ln sn cn dn )) (PreH21 : (fraction_values_safe ax bx cn dn )) (PreH22 : forall (k_6: Z) , (((0 <= k_6) /\ (k_6 < lenx)) -> ((Znth (k_6) (lx) (0)) <> 0))) (PreH23 : forall (k_7: Z) , (((0 <= k_7) /\ (k_7 < lenn)) -> ((Znth (k_7) (ln) (0)) <> 0))) ,
  (0 <= ax)
.

Definition p144_simplify_entail_wit_1_split_goal_3 := 
forall (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (retval: Z) (PreH1 : (retval = lenx)) (PreH2 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenx)) -> ((Znth (k_3) (lx) (0)) <> 0))) (PreH3 : (0 <= (lenn + 1 ))) (PreH4 : (0 <= lenx)) (PreH5 : (lenx < INT_MAX)) (PreH6 : (0 <= lenn)) (PreH7 : (lenn < INT_MAX)) (PreH8 : (0 <= lenx)) (PreH9 : (lenx < INT_MAX)) (PreH10 : (0 <= lenn)) (PreH11 : (lenn < INT_MAX)) (PreH12 : ((Zlength (lx)) = lenx)) (PreH13 : ((Zlength (ln)) = lenn)) (PreH14 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < lenx)) -> ((Znth (k_4) (lx) (0)) <> 0))) (PreH15 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < lenn)) -> ((Znth (k_5) (ln) (0)) <> 0))) (PreH16 : (problem_144_pre lx ln )) (PreH17 : (ascii_range lx )) (PreH18 : (ascii_range ln )) (PreH19 : (fraction_parts lx sx ax bx )) (PreH20 : (fraction_parts ln sn cn dn )) (PreH21 : (fraction_values_safe ax bx cn dn )) (PreH22 : forall (k_6: Z) , (((0 <= k_6) /\ (k_6 < lenx)) -> ((Znth (k_6) (lx) (0)) <> 0))) (PreH23 : forall (k_7: Z) , (((0 <= k_7) /\ (k_7 < lenn)) -> ((Znth (k_7) (ln) (0)) <> 0))) ,
  (0 <= sx)
.

Definition p144_simplify_entail_wit_1_split_goal_4 := 
forall (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (retval: Z) (PreH1 : (retval = lenx)) (PreH2 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenx)) -> ((Znth (k_3) (lx) (0)) <> 0))) (PreH3 : (0 <= (lenn + 1 ))) (PreH4 : (0 <= lenx)) (PreH5 : (lenx < INT_MAX)) (PreH6 : (0 <= lenn)) (PreH7 : (lenn < INT_MAX)) (PreH8 : (0 <= lenx)) (PreH9 : (lenx < INT_MAX)) (PreH10 : (0 <= lenn)) (PreH11 : (lenn < INT_MAX)) (PreH12 : ((Zlength (lx)) = lenx)) (PreH13 : ((Zlength (ln)) = lenn)) (PreH14 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < lenx)) -> ((Znth (k_4) (lx) (0)) <> 0))) (PreH15 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < lenn)) -> ((Znth (k_5) (ln) (0)) <> 0))) (PreH16 : (problem_144_pre lx ln )) (PreH17 : (ascii_range lx )) (PreH18 : (ascii_range ln )) (PreH19 : (fraction_parts lx sx ax bx )) (PreH20 : (fraction_parts ln sn cn dn )) (PreH21 : (fraction_values_safe ax bx cn dn )) (PreH22 : forall (k_6: Z) , (((0 <= k_6) /\ (k_6 < lenx)) -> ((Znth (k_6) (lx) (0)) <> 0))) (PreH23 : forall (k_7: Z) , (((0 <= k_7) /\ (k_7 < lenn)) -> ((Znth (k_7) (ln) (0)) <> 0))) ,
  (sn < lenn)
.

Definition p144_simplify_entail_wit_1_split_goal_5 := 
forall (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (retval: Z) (PreH1 : (retval = lenx)) (PreH2 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenx)) -> ((Znth (k_3) (lx) (0)) <> 0))) (PreH3 : (0 <= (lenn + 1 ))) (PreH4 : (0 <= lenx)) (PreH5 : (lenx < INT_MAX)) (PreH6 : (0 <= lenn)) (PreH7 : (lenn < INT_MAX)) (PreH8 : (0 <= lenx)) (PreH9 : (lenx < INT_MAX)) (PreH10 : (0 <= lenn)) (PreH11 : (lenn < INT_MAX)) (PreH12 : ((Zlength (lx)) = lenx)) (PreH13 : ((Zlength (ln)) = lenn)) (PreH14 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < lenx)) -> ((Znth (k_4) (lx) (0)) <> 0))) (PreH15 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < lenn)) -> ((Znth (k_5) (ln) (0)) <> 0))) (PreH16 : (problem_144_pre lx ln )) (PreH17 : (ascii_range lx )) (PreH18 : (ascii_range ln )) (PreH19 : (fraction_parts lx sx ax bx )) (PreH20 : (fraction_parts ln sn cn dn )) (PreH21 : (fraction_values_safe ax bx cn dn )) (PreH22 : forall (k_6: Z) , (((0 <= k_6) /\ (k_6 < lenx)) -> ((Znth (k_6) (lx) (0)) <> 0))) (PreH23 : forall (k_7: Z) , (((0 <= k_7) /\ (k_7 < lenn)) -> ((Znth (k_7) (ln) (0)) <> 0))) ,
  (0 < sn)
.

Definition p144_simplify_entail_wit_1_split_goal_6 := 
forall (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (retval: Z) (PreH1 : (retval = lenx)) (PreH2 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenx)) -> ((Znth (k_3) (lx) (0)) <> 0))) (PreH3 : (0 <= (lenn + 1 ))) (PreH4 : (0 <= lenx)) (PreH5 : (lenx < INT_MAX)) (PreH6 : (0 <= lenn)) (PreH7 : (lenn < INT_MAX)) (PreH8 : (0 <= lenx)) (PreH9 : (lenx < INT_MAX)) (PreH10 : (0 <= lenn)) (PreH11 : (lenn < INT_MAX)) (PreH12 : ((Zlength (lx)) = lenx)) (PreH13 : ((Zlength (ln)) = lenn)) (PreH14 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < lenx)) -> ((Znth (k_4) (lx) (0)) <> 0))) (PreH15 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < lenn)) -> ((Znth (k_5) (ln) (0)) <> 0))) (PreH16 : (problem_144_pre lx ln )) (PreH17 : (ascii_range lx )) (PreH18 : (ascii_range ln )) (PreH19 : (fraction_parts lx sx ax bx )) (PreH20 : (fraction_parts ln sn cn dn )) (PreH21 : (fraction_values_safe ax bx cn dn )) (PreH22 : forall (k_6: Z) , (((0 <= k_6) /\ (k_6 < lenx)) -> ((Znth (k_6) (lx) (0)) <> 0))) (PreH23 : forall (k_7: Z) , (((0 <= k_7) /\ (k_7 < lenn)) -> ((Znth (k_7) (ln) (0)) <> 0))) ,
  (sx < lenx)
.

Definition p144_simplify_entail_wit_1_split_goal_7 := 
forall (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (retval: Z) (PreH1 : (retval = lenx)) (PreH2 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenx)) -> ((Znth (k_3) (lx) (0)) <> 0))) (PreH3 : (0 <= (lenn + 1 ))) (PreH4 : (0 <= lenx)) (PreH5 : (lenx < INT_MAX)) (PreH6 : (0 <= lenn)) (PreH7 : (lenn < INT_MAX)) (PreH8 : (0 <= lenx)) (PreH9 : (lenx < INT_MAX)) (PreH10 : (0 <= lenn)) (PreH11 : (lenn < INT_MAX)) (PreH12 : ((Zlength (lx)) = lenx)) (PreH13 : ((Zlength (ln)) = lenn)) (PreH14 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < lenx)) -> ((Znth (k_4) (lx) (0)) <> 0))) (PreH15 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < lenn)) -> ((Znth (k_5) (ln) (0)) <> 0))) (PreH16 : (problem_144_pre lx ln )) (PreH17 : (ascii_range lx )) (PreH18 : (ascii_range ln )) (PreH19 : (fraction_parts lx sx ax bx )) (PreH20 : (fraction_parts ln sn cn dn )) (PreH21 : (fraction_values_safe ax bx cn dn )) (PreH22 : forall (k_6: Z) , (((0 <= k_6) /\ (k_6 < lenx)) -> ((Znth (k_6) (lx) (0)) <> 0))) (PreH23 : forall (k_7: Z) , (((0 <= k_7) /\ (k_7 < lenn)) -> ((Znth (k_7) (ln) (0)) <> 0))) ,
  (0 < sx)
.

Definition p144_simplify_entail_wit_1_split_goal_8 := 
forall (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (retval: Z) (PreH1 : (retval = lenx)) (PreH2 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenx)) -> ((Znth (k_3) (lx) (0)) <> 0))) (PreH3 : (0 <= (lenn + 1 ))) (PreH4 : (0 <= lenx)) (PreH5 : (lenx < INT_MAX)) (PreH6 : (0 <= lenn)) (PreH7 : (lenn < INT_MAX)) (PreH8 : (0 <= lenx)) (PreH9 : (lenx < INT_MAX)) (PreH10 : (0 <= lenn)) (PreH11 : (lenn < INT_MAX)) (PreH12 : ((Zlength (lx)) = lenx)) (PreH13 : ((Zlength (ln)) = lenn)) (PreH14 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < lenx)) -> ((Znth (k_4) (lx) (0)) <> 0))) (PreH15 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < lenn)) -> ((Znth (k_5) (ln) (0)) <> 0))) (PreH16 : (problem_144_pre lx ln )) (PreH17 : (ascii_range lx )) (PreH18 : (ascii_range ln )) (PreH19 : (fraction_parts lx sx ax bx )) (PreH20 : (fraction_parts ln sn cn dn )) (PreH21 : (fraction_values_safe ax bx cn dn )) (PreH22 : forall (k_6: Z) , (((0 <= k_6) /\ (k_6 < lenx)) -> ((Znth (k_6) (lx) (0)) <> 0))) (PreH23 : forall (k_7: Z) , (((0 <= k_7) /\ (k_7 < lenn)) -> ((Znth (k_7) (ln) (0)) <> 0))) ,
  forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))
.

Definition p144_simplify_entail_wit_1_split_goal_9 := 
forall (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (retval: Z) (PreH1 : (retval = lenx)) (PreH2 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenx)) -> ((Znth (k_3) (lx) (0)) <> 0))) (PreH3 : (0 <= (lenn + 1 ))) (PreH4 : (0 <= lenx)) (PreH5 : (lenx < INT_MAX)) (PreH6 : (0 <= lenn)) (PreH7 : (lenn < INT_MAX)) (PreH8 : (0 <= lenx)) (PreH9 : (lenx < INT_MAX)) (PreH10 : (0 <= lenn)) (PreH11 : (lenn < INT_MAX)) (PreH12 : ((Zlength (lx)) = lenx)) (PreH13 : ((Zlength (ln)) = lenn)) (PreH14 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < lenx)) -> ((Znth (k_4) (lx) (0)) <> 0))) (PreH15 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < lenn)) -> ((Znth (k_5) (ln) (0)) <> 0))) (PreH16 : (problem_144_pre lx ln )) (PreH17 : (ascii_range lx )) (PreH18 : (ascii_range ln )) (PreH19 : (fraction_parts lx sx ax bx )) (PreH20 : (fraction_parts ln sn cn dn )) (PreH21 : (fraction_values_safe ax bx cn dn )) (PreH22 : forall (k_6: Z) , (((0 <= k_6) /\ (k_6 < lenx)) -> ((Znth (k_6) (lx) (0)) <> 0))) (PreH23 : forall (k_7: Z) , (((0 <= k_7) /\ (k_7 < lenn)) -> ((Znth (k_7) (ln) (0)) <> 0))) ,
  forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))
.

Definition p144_simplify_entail_wit_2 := 
(
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (b: Z) (a: Z) (i: Z) (PreH1 : ((Znth i (app (lx) ((cons (0) ((@nil Z))))) 0) <> 47)) (PreH2 : (0 <= (lenn + 1 ))) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : (0 <= i)) (PreH22 : (i <= sx)) (PreH23 : (0 <= a)) (PreH24 : (a <= ax)) (PreH25 : (b = 0)) (PreH26 : (c = 0)) (PreH27 : (d = 0)) (PreH28 : (a = (parse_digits ((sublist (0) (i) (lx)))))) ,
  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= lenx) ” 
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
  &&  “ (0 < sx) ” 
  &&  “ (sx < lenx) ” 
  &&  “ (0 < sn) ” 
  &&  “ (sn < lenn) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= sx) ” 
  &&  “ (0 <= ((a * 10 ) + ((Znth i (app (lx) ((cons (0) ((@nil Z))))) 0) - 48 ) )) ” 
  &&  “ (((a * 10 ) + ((Znth i (app (lx) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= ax) ” 
  &&  “ (b = 0) ” 
  &&  “ (c = 0) ” 
  &&  “ (d = 0) ” 
  &&  “ (((a * 10 ) + ((Znth i (app (lx) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = (parse_digits ((sublist (0) ((i + 1 )) (lx))))) ”
  &&  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
) \/
(
forall (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (b: Z) (a: Z) (i: Z) (PreH1 : ((Znth i (app (lx) ((cons (0) ((@nil Z))))) 0) <> 47)) (PreH2 : (0 <= (lenn + 1 ))) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : (0 <= i)) (PreH22 : (i <= sx)) (PreH23 : (0 <= a)) (PreH24 : (a <= ax)) (PreH25 : (b = 0)) (PreH26 : (c = 0)) (PreH27 : (d = 0)) (PreH28 : (a = (parse_digits ((sublist (0) (i) (lx)))))) ,
  TT && emp 
|--
  “ (((a * 10 ) + ((Znth i (app (lx) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = (parse_digits ((sublist (0) ((i + 1 )) (lx))))) ” 
  &&  “ (((a * 10 ) + ((Znth i (app (lx) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= ax) ” 
  &&  “ (0 <= ((a * 10 ) + ((Znth i (app (lx) ((cons (0) ((@nil Z))))) 0) - 48 ) )) ” 
  &&  “ ((i + 1 ) <= sx) ”
  &&  emp
).

Definition p144_simplify_entail_wit_2_split_goal_1 := 
forall (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (b: Z) (a: Z) (i: Z) (PreH1 : ((Znth i (app (lx) ((cons (0) ((@nil Z))))) 0) <> 47)) (PreH2 : (0 <= (lenn + 1 ))) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : (0 <= i)) (PreH22 : (i <= sx)) (PreH23 : (0 <= a)) (PreH24 : (a <= ax)) (PreH25 : (b = 0)) (PreH26 : (c = 0)) (PreH27 : (d = 0)) (PreH28 : (a = (parse_digits ((sublist (0) (i) (lx)))))) ,
  (((a * 10 ) + ((Znth i (app (lx) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = (parse_digits ((sublist (0) ((i + 1 )) (lx)))))
.

Definition p144_simplify_entail_wit_2_split_goal_2 := 
forall (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (b: Z) (a: Z) (i: Z) (PreH1 : ((Znth i (app (lx) ((cons (0) ((@nil Z))))) 0) <> 47)) (PreH2 : (0 <= (lenn + 1 ))) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : (0 <= i)) (PreH22 : (i <= sx)) (PreH23 : (0 <= a)) (PreH24 : (a <= ax)) (PreH25 : (b = 0)) (PreH26 : (c = 0)) (PreH27 : (d = 0)) (PreH28 : (a = (parse_digits ((sublist (0) (i) (lx)))))) ,
  (((a * 10 ) + ((Znth i (app (lx) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= ax)
.

Definition p144_simplify_entail_wit_2_split_goal_3 := 
forall (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (b: Z) (a: Z) (i: Z) (PreH1 : ((Znth i (app (lx) ((cons (0) ((@nil Z))))) 0) <> 47)) (PreH2 : (0 <= (lenn + 1 ))) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : (0 <= i)) (PreH22 : (i <= sx)) (PreH23 : (0 <= a)) (PreH24 : (a <= ax)) (PreH25 : (b = 0)) (PreH26 : (c = 0)) (PreH27 : (d = 0)) (PreH28 : (a = (parse_digits ((sublist (0) (i) (lx)))))) ,
  (0 <= ((a * 10 ) + ((Znth i (app (lx) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
.

Definition p144_simplify_entail_wit_2_split_goal_4 := 
forall (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (b: Z) (a: Z) (i: Z) (PreH1 : ((Znth i (app (lx) ((cons (0) ((@nil Z))))) 0) <> 47)) (PreH2 : (0 <= (lenn + 1 ))) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : (0 <= i)) (PreH22 : (i <= sx)) (PreH23 : (0 <= a)) (PreH24 : (a <= ax)) (PreH25 : (b = 0)) (PreH26 : (c = 0)) (PreH27 : (d = 0)) (PreH28 : (a = (parse_digits ((sublist (0) (i) (lx)))))) ,
  ((i + 1 ) <= sx)
.

Definition p144_simplify_entail_wit_3 := 
(
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (b: Z) (a: Z) (i: Z) (PreH1 : ((Znth i (app (lx) ((cons (0) ((@nil Z))))) 0) = 47)) (PreH2 : (0 <= (lenn + 1 ))) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenx)) -> ((Znth (k_3) (lx) (0)) <> 0))) (PreH10 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < lenn)) -> ((Znth (k_4) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : (0 <= i)) (PreH22 : (i <= sx)) (PreH23 : (0 <= a)) (PreH24 : (a <= ax)) (PreH25 : (b = 0)) (PreH26 : (c = 0)) (PreH27 : (d = 0)) (PreH28 : (a = (parse_digits ((sublist (0) (i) (lx)))))) ,
  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= lenx) ” 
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
  &&  “ (0 < sx) ” 
  &&  “ (sx < lenx) ” 
  &&  “ (0 < sn) ” 
  &&  “ (sn < lenn) ” 
  &&  “ (b = 0) ” 
  &&  “ (c = 0) ” 
  &&  “ (d = 0) ”
  &&  ((( &( "i" ) )) # Int  |-> sx)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
) \/
(
forall (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (b: Z) (a: Z) (i: Z) (PreH1 : ((Znth i (app (lx) ((cons (0) ((@nil Z))))) 0) = 47)) (PreH2 : (0 <= (lenn + 1 ))) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenx)) -> ((Znth (k_3) (lx) (0)) <> 0))) (PreH10 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < lenn)) -> ((Znth (k_4) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : (0 <= i)) (PreH22 : (i <= sx)) (PreH23 : (0 <= a)) (PreH24 : (a <= ax)) (PreH25 : (b = 0)) (PreH26 : (c = 0)) (PreH27 : (d = 0)) (PreH28 : (a = (parse_digits ((sublist (0) (i) (lx)))))) ,
  TT && emp 
|--
  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0)) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0)) ” 
  &&  “ (i = sx) ” 
  &&  “ (a = ax) ”
  &&  emp
).

Definition p144_simplify_entail_wit_3_split_goal_1 := 
forall (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (b: Z) (a: Z) (i: Z) (PreH1 : ((Znth i (app (lx) ((cons (0) ((@nil Z))))) 0) = 47)) (PreH2 : (0 <= (lenn + 1 ))) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenx)) -> ((Znth (k_3) (lx) (0)) <> 0))) (PreH10 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < lenn)) -> ((Znth (k_4) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : (0 <= i)) (PreH22 : (i <= sx)) (PreH23 : (0 <= a)) (PreH24 : (a <= ax)) (PreH25 : (b = 0)) (PreH26 : (c = 0)) (PreH27 : (d = 0)) (PreH28 : (a = (parse_digits ((sublist (0) (i) (lx)))))) ,
  forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))
.

Definition p144_simplify_entail_wit_3_split_goal_2 := 
forall (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (b: Z) (a: Z) (i: Z) (PreH1 : ((Znth i (app (lx) ((cons (0) ((@nil Z))))) 0) = 47)) (PreH2 : (0 <= (lenn + 1 ))) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenx)) -> ((Znth (k_3) (lx) (0)) <> 0))) (PreH10 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < lenn)) -> ((Znth (k_4) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : (0 <= i)) (PreH22 : (i <= sx)) (PreH23 : (0 <= a)) (PreH24 : (a <= ax)) (PreH25 : (b = 0)) (PreH26 : (c = 0)) (PreH27 : (d = 0)) (PreH28 : (a = (parse_digits ((sublist (0) (i) (lx)))))) ,
  forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))
.

Definition p144_simplify_entail_wit_3_split_goal_3 := 
forall (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (b: Z) (a: Z) (i: Z) (PreH1 : ((Znth i (app (lx) ((cons (0) ((@nil Z))))) 0) = 47)) (PreH2 : (0 <= (lenn + 1 ))) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenx)) -> ((Znth (k_3) (lx) (0)) <> 0))) (PreH10 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < lenn)) -> ((Znth (k_4) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : (0 <= i)) (PreH22 : (i <= sx)) (PreH23 : (0 <= a)) (PreH24 : (a <= ax)) (PreH25 : (b = 0)) (PreH26 : (c = 0)) (PreH27 : (d = 0)) (PreH28 : (a = (parse_digits ((sublist (0) (i) (lx)))))) ,
  (i = sx)
.

Definition p144_simplify_entail_wit_3_split_goal_4 := 
forall (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (b: Z) (a: Z) (i: Z) (PreH1 : ((Znth i (app (lx) ((cons (0) ((@nil Z))))) 0) = 47)) (PreH2 : (0 <= (lenn + 1 ))) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenx)) -> ((Znth (k_3) (lx) (0)) <> 0))) (PreH10 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < lenn)) -> ((Znth (k_4) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : (0 <= i)) (PreH22 : (i <= sx)) (PreH23 : (0 <= a)) (PreH24 : (a <= ax)) (PreH25 : (b = 0)) (PreH26 : (c = 0)) (PreH27 : (d = 0)) (PreH28 : (a = (parse_digits ((sublist (0) (i) (lx)))))) ,
  (a = ax)
.

Definition p144_simplify_entail_wit_4 := 
(
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (b: Z) (c: Z) (d: Z) (PreH1 : (0 <= lenx)) (PreH2 : (lenx < INT_MAX)) (PreH3 : (0 <= lenn)) (PreH4 : (lenn < INT_MAX)) (PreH5 : ((Zlength (lx)) = lenx)) (PreH6 : ((Zlength (ln)) = lenn)) (PreH7 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenx)) -> ((Znth (k_3) (lx) (0)) <> 0))) (PreH8 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < lenn)) -> ((Znth (k_4) (ln) (0)) <> 0))) (PreH9 : (problem_144_pre lx ln )) (PreH10 : (ascii_range lx )) (PreH11 : (ascii_range ln )) (PreH12 : (fraction_parts lx sx ax bx )) (PreH13 : (fraction_parts ln sn cn dn )) (PreH14 : (fraction_values_safe ax bx cn dn )) (PreH15 : (0 < sx)) (PreH16 : (sx < lenx)) (PreH17 : (0 < sn)) (PreH18 : (sn < lenn)) (PreH19 : (b = 0)) (PreH20 : (c = 0)) (PreH21 : (d = 0)) ,
  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= lenx) ” 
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
  &&  “ (0 < sx) ” 
  &&  “ (sx < lenx) ” 
  &&  “ (0 < sn) ” 
  &&  “ (sn < lenn) ” 
  &&  “ ((sx + 1 ) <= (sx + 1 )) ” 
  &&  “ ((sx + 1 ) <= lenx) ” 
  &&  “ (0 <= b) ” 
  &&  “ (b <= bx) ” 
  &&  “ (c = 0) ” 
  &&  “ (d = 0) ” 
  &&  “ (b = (parse_digits ((sublist ((sx + 1 )) ((sx + 1 )) (lx))))) ”
  &&  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
) \/
(
forall (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (b: Z) (c: Z) (d: Z) (PreH1 : (0 <= lenx)) (PreH2 : (lenx < INT_MAX)) (PreH3 : (0 <= lenn)) (PreH4 : (lenn < INT_MAX)) (PreH5 : ((Zlength (lx)) = lenx)) (PreH6 : ((Zlength (ln)) = lenn)) (PreH7 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenx)) -> ((Znth (k_3) (lx) (0)) <> 0))) (PreH8 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < lenn)) -> ((Znth (k_4) (ln) (0)) <> 0))) (PreH9 : (problem_144_pre lx ln )) (PreH10 : (ascii_range lx )) (PreH11 : (ascii_range ln )) (PreH12 : (fraction_parts lx sx ax bx )) (PreH13 : (fraction_parts ln sn cn dn )) (PreH14 : (fraction_values_safe ax bx cn dn )) (PreH15 : (0 < sx)) (PreH16 : (sx < lenx)) (PreH17 : (0 < sn)) (PreH18 : (sn < lenn)) (PreH19 : (b = 0)) (PreH20 : (c = 0)) (PreH21 : (d = 0)) ,
  TT && emp 
|--
  “ (0 = (parse_digits ((sublist ((sx + 1 )) ((sx + 1 )) (lx))))) ” 
  &&  “ (0 <= bx) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0)) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0)) ”
  &&  emp
).

Definition p144_simplify_entail_wit_4_split_goal_1 := 
forall (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (b: Z) (c: Z) (d: Z) (PreH1 : (0 <= lenx)) (PreH2 : (lenx < INT_MAX)) (PreH3 : (0 <= lenn)) (PreH4 : (lenn < INT_MAX)) (PreH5 : ((Zlength (lx)) = lenx)) (PreH6 : ((Zlength (ln)) = lenn)) (PreH7 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenx)) -> ((Znth (k_3) (lx) (0)) <> 0))) (PreH8 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < lenn)) -> ((Znth (k_4) (ln) (0)) <> 0))) (PreH9 : (problem_144_pre lx ln )) (PreH10 : (ascii_range lx )) (PreH11 : (ascii_range ln )) (PreH12 : (fraction_parts lx sx ax bx )) (PreH13 : (fraction_parts ln sn cn dn )) (PreH14 : (fraction_values_safe ax bx cn dn )) (PreH15 : (0 < sx)) (PreH16 : (sx < lenx)) (PreH17 : (0 < sn)) (PreH18 : (sn < lenn)) (PreH19 : (b = 0)) (PreH20 : (c = 0)) (PreH21 : (d = 0)) ,
  (0 = (parse_digits ((sublist ((sx + 1 )) ((sx + 1 )) (lx)))))
.

Definition p144_simplify_entail_wit_4_split_goal_2 := 
forall (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (b: Z) (c: Z) (d: Z) (PreH1 : (0 <= lenx)) (PreH2 : (lenx < INT_MAX)) (PreH3 : (0 <= lenn)) (PreH4 : (lenn < INT_MAX)) (PreH5 : ((Zlength (lx)) = lenx)) (PreH6 : ((Zlength (ln)) = lenn)) (PreH7 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenx)) -> ((Znth (k_3) (lx) (0)) <> 0))) (PreH8 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < lenn)) -> ((Znth (k_4) (ln) (0)) <> 0))) (PreH9 : (problem_144_pre lx ln )) (PreH10 : (ascii_range lx )) (PreH11 : (ascii_range ln )) (PreH12 : (fraction_parts lx sx ax bx )) (PreH13 : (fraction_parts ln sn cn dn )) (PreH14 : (fraction_values_safe ax bx cn dn )) (PreH15 : (0 < sx)) (PreH16 : (sx < lenx)) (PreH17 : (0 < sn)) (PreH18 : (sn < lenn)) (PreH19 : (b = 0)) (PreH20 : (c = 0)) (PreH21 : (d = 0)) ,
  (0 <= bx)
.

Definition p144_simplify_entail_wit_4_split_goal_3 := 
forall (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (b: Z) (c: Z) (d: Z) (PreH1 : (0 <= lenx)) (PreH2 : (lenx < INT_MAX)) (PreH3 : (0 <= lenn)) (PreH4 : (lenn < INT_MAX)) (PreH5 : ((Zlength (lx)) = lenx)) (PreH6 : ((Zlength (ln)) = lenn)) (PreH7 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenx)) -> ((Znth (k_3) (lx) (0)) <> 0))) (PreH8 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < lenn)) -> ((Znth (k_4) (ln) (0)) <> 0))) (PreH9 : (problem_144_pre lx ln )) (PreH10 : (ascii_range lx )) (PreH11 : (ascii_range ln )) (PreH12 : (fraction_parts lx sx ax bx )) (PreH13 : (fraction_parts ln sn cn dn )) (PreH14 : (fraction_values_safe ax bx cn dn )) (PreH15 : (0 < sx)) (PreH16 : (sx < lenx)) (PreH17 : (0 < sn)) (PreH18 : (sn < lenn)) (PreH19 : (b = 0)) (PreH20 : (c = 0)) (PreH21 : (d = 0)) ,
  forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))
.

Definition p144_simplify_entail_wit_4_split_goal_4 := 
forall (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (b: Z) (c: Z) (d: Z) (PreH1 : (0 <= lenx)) (PreH2 : (lenx < INT_MAX)) (PreH3 : (0 <= lenn)) (PreH4 : (lenn < INT_MAX)) (PreH5 : ((Zlength (lx)) = lenx)) (PreH6 : ((Zlength (ln)) = lenn)) (PreH7 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenx)) -> ((Znth (k_3) (lx) (0)) <> 0))) (PreH8 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < lenn)) -> ((Znth (k_4) (ln) (0)) <> 0))) (PreH9 : (problem_144_pre lx ln )) (PreH10 : (ascii_range lx )) (PreH11 : (ascii_range ln )) (PreH12 : (fraction_parts lx sx ax bx )) (PreH13 : (fraction_parts ln sn cn dn )) (PreH14 : (fraction_values_safe ax bx cn dn )) (PreH15 : (0 < sx)) (PreH16 : (sx < lenx)) (PreH17 : (0 < sn)) (PreH18 : (sn < lenn)) (PreH19 : (b = 0)) (PreH20 : (c = 0)) (PreH21 : (d = 0)) ,
  forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))
.

Definition p144_simplify_entail_wit_5 := 
(
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (b: Z) (i: Z) (PreH1 : (0 <= (lenn + 1 ))) (PreH2 : (i < lenx)) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : ((sx + 1 ) <= i)) (PreH22 : (i <= lenx)) (PreH23 : (0 <= b)) (PreH24 : (b <= bx)) (PreH25 : (c = 0)) (PreH26 : (d = 0)) (PreH27 : (b = (parse_digits ((sublist ((sx + 1 )) (i) (lx)))))) ,
  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= lenx) ” 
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
  &&  “ (0 < sx) ” 
  &&  “ (sx < lenx) ” 
  &&  “ (0 < sn) ” 
  &&  “ (sn < lenn) ” 
  &&  “ ((sx + 1 ) <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= lenx) ” 
  &&  “ (0 <= ((b * 10 ) + ((Znth i (app (lx) ((cons (0) ((@nil Z))))) 0) - 48 ) )) ” 
  &&  “ (((b * 10 ) + ((Znth i (app (lx) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= bx) ” 
  &&  “ (c = 0) ” 
  &&  “ (d = 0) ” 
  &&  “ (((b * 10 ) + ((Znth i (app (lx) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = (parse_digits ((sublist ((sx + 1 )) ((i + 1 )) (lx))))) ”
  &&  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
) \/
(
forall (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (b: Z) (i: Z) (PreH1 : (0 <= (lenn + 1 ))) (PreH2 : (i < lenx)) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : ((sx + 1 ) <= i)) (PreH22 : (i <= lenx)) (PreH23 : (0 <= b)) (PreH24 : (b <= bx)) (PreH25 : (c = 0)) (PreH26 : (d = 0)) (PreH27 : (b = (parse_digits ((sublist ((sx + 1 )) (i) (lx)))))) ,
  TT && emp 
|--
  “ (((b * 10 ) + ((Znth i (app (lx) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = (parse_digits ((sublist ((sx + 1 )) ((i + 1 )) (lx))))) ” 
  &&  “ (((b * 10 ) + ((Znth i (app (lx) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= bx) ” 
  &&  “ (0 <= ((b * 10 ) + ((Znth i (app (lx) ((cons (0) ((@nil Z))))) 0) - 48 ) )) ”
  &&  emp
).

Definition p144_simplify_entail_wit_5_split_goal_1 := 
forall (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (b: Z) (i: Z) (PreH1 : (0 <= (lenn + 1 ))) (PreH2 : (i < lenx)) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : ((sx + 1 ) <= i)) (PreH22 : (i <= lenx)) (PreH23 : (0 <= b)) (PreH24 : (b <= bx)) (PreH25 : (c = 0)) (PreH26 : (d = 0)) (PreH27 : (b = (parse_digits ((sublist ((sx + 1 )) (i) (lx)))))) ,
  (((b * 10 ) + ((Znth i (app (lx) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = (parse_digits ((sublist ((sx + 1 )) ((i + 1 )) (lx)))))
.

Definition p144_simplify_entail_wit_5_split_goal_2 := 
forall (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (b: Z) (i: Z) (PreH1 : (0 <= (lenn + 1 ))) (PreH2 : (i < lenx)) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : ((sx + 1 ) <= i)) (PreH22 : (i <= lenx)) (PreH23 : (0 <= b)) (PreH24 : (b <= bx)) (PreH25 : (c = 0)) (PreH26 : (d = 0)) (PreH27 : (b = (parse_digits ((sublist ((sx + 1 )) (i) (lx)))))) ,
  (((b * 10 ) + ((Znth i (app (lx) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= bx)
.

Definition p144_simplify_entail_wit_5_split_goal_3 := 
forall (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (b: Z) (i: Z) (PreH1 : (0 <= (lenn + 1 ))) (PreH2 : (i < lenx)) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : ((sx + 1 ) <= i)) (PreH22 : (i <= lenx)) (PreH23 : (0 <= b)) (PreH24 : (b <= bx)) (PreH25 : (c = 0)) (PreH26 : (d = 0)) (PreH27 : (b = (parse_digits ((sublist ((sx + 1 )) (i) (lx)))))) ,
  (0 <= ((b * 10 ) + ((Znth i (app (lx) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
.

Definition p144_simplify_entail_wit_6 := 
(
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (b: Z) (i: Z) (PreH1 : (i >= lenx)) (PreH2 : (0 <= lenx)) (PreH3 : (lenx < INT_MAX)) (PreH4 : (0 <= lenn)) (PreH5 : (lenn < INT_MAX)) (PreH6 : ((Zlength (lx)) = lenx)) (PreH7 : ((Zlength (ln)) = lenn)) (PreH8 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenx)) -> ((Znth (k_3) (lx) (0)) <> 0))) (PreH9 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < lenn)) -> ((Znth (k_4) (ln) (0)) <> 0))) (PreH10 : (problem_144_pre lx ln )) (PreH11 : (ascii_range lx )) (PreH12 : (ascii_range ln )) (PreH13 : (fraction_parts lx sx ax bx )) (PreH14 : (fraction_parts ln sn cn dn )) (PreH15 : (fraction_values_safe ax bx cn dn )) (PreH16 : (0 < sx)) (PreH17 : (sx < lenx)) (PreH18 : (0 < sn)) (PreH19 : (sn < lenn)) (PreH20 : ((sx + 1 ) <= i)) (PreH21 : (i <= lenx)) (PreH22 : (0 <= b)) (PreH23 : (b <= bx)) (PreH24 : (c = 0)) (PreH25 : (d = 0)) (PreH26 : (b = (parse_digits ((sublist ((sx + 1 )) (i) (lx)))))) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= lenx) ” 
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
  &&  “ (0 < sx) ” 
  &&  “ (sx < lenx) ” 
  &&  “ (0 < sn) ” 
  &&  “ (sn < lenn) ” 
  &&  “ (c = 0) ” 
  &&  “ (d = 0) ”
  &&  ((( &( "i" ) )) # Int  |-> lenx)
  **  ((( &( "b" ) )) # Int  |-> bx)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
) \/
(
forall (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (b: Z) (i: Z) (PreH1 : (i >= lenx)) (PreH2 : (0 <= lenx)) (PreH3 : (lenx < INT_MAX)) (PreH4 : (0 <= lenn)) (PreH5 : (lenn < INT_MAX)) (PreH6 : ((Zlength (lx)) = lenx)) (PreH7 : ((Zlength (ln)) = lenn)) (PreH8 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenx)) -> ((Znth (k_3) (lx) (0)) <> 0))) (PreH9 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < lenn)) -> ((Znth (k_4) (ln) (0)) <> 0))) (PreH10 : (problem_144_pre lx ln )) (PreH11 : (ascii_range lx )) (PreH12 : (ascii_range ln )) (PreH13 : (fraction_parts lx sx ax bx )) (PreH14 : (fraction_parts ln sn cn dn )) (PreH15 : (fraction_values_safe ax bx cn dn )) (PreH16 : (0 < sx)) (PreH17 : (sx < lenx)) (PreH18 : (0 < sn)) (PreH19 : (sn < lenn)) (PreH20 : ((sx + 1 ) <= i)) (PreH21 : (i <= lenx)) (PreH22 : (0 <= b)) (PreH23 : (b <= bx)) (PreH24 : (c = 0)) (PreH25 : (d = 0)) (PreH26 : (b = (parse_digits ((sublist ((sx + 1 )) (i) (lx)))))) ,
  TT && emp 
|--
  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0)) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0)) ” 
  &&  “ (b = bx) ”
  &&  emp
).

Definition p144_simplify_entail_wit_6_split_goal_1 := 
forall (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (b: Z) (i: Z) (PreH1 : (i >= lenx)) (PreH2 : (0 <= lenx)) (PreH3 : (lenx < INT_MAX)) (PreH4 : (0 <= lenn)) (PreH5 : (lenn < INT_MAX)) (PreH6 : ((Zlength (lx)) = lenx)) (PreH7 : ((Zlength (ln)) = lenn)) (PreH8 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenx)) -> ((Znth (k_3) (lx) (0)) <> 0))) (PreH9 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < lenn)) -> ((Znth (k_4) (ln) (0)) <> 0))) (PreH10 : (problem_144_pre lx ln )) (PreH11 : (ascii_range lx )) (PreH12 : (ascii_range ln )) (PreH13 : (fraction_parts lx sx ax bx )) (PreH14 : (fraction_parts ln sn cn dn )) (PreH15 : (fraction_values_safe ax bx cn dn )) (PreH16 : (0 < sx)) (PreH17 : (sx < lenx)) (PreH18 : (0 < sn)) (PreH19 : (sn < lenn)) (PreH20 : ((sx + 1 ) <= i)) (PreH21 : (i <= lenx)) (PreH22 : (0 <= b)) (PreH23 : (b <= bx)) (PreH24 : (c = 0)) (PreH25 : (d = 0)) (PreH26 : (b = (parse_digits ((sublist ((sx + 1 )) (i) (lx)))))) ,
  forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))
.

Definition p144_simplify_entail_wit_6_split_goal_2 := 
forall (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (b: Z) (i: Z) (PreH1 : (i >= lenx)) (PreH2 : (0 <= lenx)) (PreH3 : (lenx < INT_MAX)) (PreH4 : (0 <= lenn)) (PreH5 : (lenn < INT_MAX)) (PreH6 : ((Zlength (lx)) = lenx)) (PreH7 : ((Zlength (ln)) = lenn)) (PreH8 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenx)) -> ((Znth (k_3) (lx) (0)) <> 0))) (PreH9 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < lenn)) -> ((Znth (k_4) (ln) (0)) <> 0))) (PreH10 : (problem_144_pre lx ln )) (PreH11 : (ascii_range lx )) (PreH12 : (ascii_range ln )) (PreH13 : (fraction_parts lx sx ax bx )) (PreH14 : (fraction_parts ln sn cn dn )) (PreH15 : (fraction_values_safe ax bx cn dn )) (PreH16 : (0 < sx)) (PreH17 : (sx < lenx)) (PreH18 : (0 < sn)) (PreH19 : (sn < lenn)) (PreH20 : ((sx + 1 ) <= i)) (PreH21 : (i <= lenx)) (PreH22 : (0 <= b)) (PreH23 : (b <= bx)) (PreH24 : (c = 0)) (PreH25 : (d = 0)) (PreH26 : (b = (parse_digits ((sublist ((sx + 1 )) (i) (lx)))))) ,
  forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))
.

Definition p144_simplify_entail_wit_6_split_goal_3 := 
forall (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (b: Z) (i: Z) (PreH1 : (i >= lenx)) (PreH2 : (0 <= lenx)) (PreH3 : (lenx < INT_MAX)) (PreH4 : (0 <= lenn)) (PreH5 : (lenn < INT_MAX)) (PreH6 : ((Zlength (lx)) = lenx)) (PreH7 : ((Zlength (ln)) = lenn)) (PreH8 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenx)) -> ((Znth (k_3) (lx) (0)) <> 0))) (PreH9 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < lenn)) -> ((Znth (k_4) (ln) (0)) <> 0))) (PreH10 : (problem_144_pre lx ln )) (PreH11 : (ascii_range lx )) (PreH12 : (ascii_range ln )) (PreH13 : (fraction_parts lx sx ax bx )) (PreH14 : (fraction_parts ln sn cn dn )) (PreH15 : (fraction_values_safe ax bx cn dn )) (PreH16 : (0 < sx)) (PreH17 : (sx < lenx)) (PreH18 : (0 < sn)) (PreH19 : (sn < lenn)) (PreH20 : ((sx + 1 ) <= i)) (PreH21 : (i <= lenx)) (PreH22 : (0 <= b)) (PreH23 : (b <= bx)) (PreH24 : (c = 0)) (PreH25 : (d = 0)) (PreH26 : (b = (parse_digits ((sublist ((sx + 1 )) (i) (lx)))))) ,
  (b = bx)
.

Definition p144_simplify_entail_wit_7 := 
(
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (c: Z) (d: Z) (retval: Z) (PreH1 : (retval = lenn)) (PreH2 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenn)) -> ((Znth (k_3) (ln) (0)) <> 0))) (PreH3 : (0 <= (lenx + 1 ))) (PreH4 : (0 <= lenx)) (PreH5 : (lenx < INT_MAX)) (PreH6 : (0 <= lenn)) (PreH7 : (lenn < INT_MAX)) (PreH8 : ((Zlength (lx)) = lenx)) (PreH9 : ((Zlength (ln)) = lenn)) (PreH10 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < lenx)) -> ((Znth (k_4) (lx) (0)) <> 0))) (PreH11 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < lenn)) -> ((Znth (k_5) (ln) (0)) <> 0))) (PreH12 : (problem_144_pre lx ln )) (PreH13 : (ascii_range lx )) (PreH14 : (ascii_range ln )) (PreH15 : (fraction_parts lx sx ax bx )) (PreH16 : (fraction_parts ln sn cn dn )) (PreH17 : (fraction_values_safe ax bx cn dn )) (PreH18 : (0 < sx)) (PreH19 : (sx < lenx)) (PreH20 : (0 < sn)) (PreH21 : (sn < lenn)) (PreH22 : (c = 0)) (PreH23 : (d = 0)) ,
  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n_len" ) )) # Int  |-> retval)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= lenx) ” 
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
  &&  “ (0 < sx) ” 
  &&  “ (sx < lenx) ” 
  &&  “ (0 < sn) ” 
  &&  “ (sn < lenn) ” 
  &&  “ (c = 0) ” 
  &&  “ (d = 0) ”
  &&  ((( &( "n_len" ) )) # Int  |-> lenn)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
) \/
(
forall (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (c: Z) (d: Z) (retval: Z) (PreH1 : (retval = lenn)) (PreH2 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenn)) -> ((Znth (k_3) (ln) (0)) <> 0))) (PreH3 : (0 <= (lenx + 1 ))) (PreH4 : (0 <= lenx)) (PreH5 : (lenx < INT_MAX)) (PreH6 : (0 <= lenn)) (PreH7 : (lenn < INT_MAX)) (PreH8 : ((Zlength (lx)) = lenx)) (PreH9 : ((Zlength (ln)) = lenn)) (PreH10 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < lenx)) -> ((Znth (k_4) (lx) (0)) <> 0))) (PreH11 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < lenn)) -> ((Znth (k_5) (ln) (0)) <> 0))) (PreH12 : (problem_144_pre lx ln )) (PreH13 : (ascii_range lx )) (PreH14 : (ascii_range ln )) (PreH15 : (fraction_parts lx sx ax bx )) (PreH16 : (fraction_parts ln sn cn dn )) (PreH17 : (fraction_values_safe ax bx cn dn )) (PreH18 : (0 < sx)) (PreH19 : (sx < lenx)) (PreH20 : (0 < sn)) (PreH21 : (sn < lenn)) (PreH22 : (c = 0)) (PreH23 : (d = 0)) ,
  TT && emp 
|--
  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0)) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0)) ”
  &&  emp
).

Definition p144_simplify_entail_wit_7_split_goal_1 := 
forall (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (c: Z) (d: Z) (retval: Z) (PreH1 : (retval = lenn)) (PreH2 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenn)) -> ((Znth (k_3) (ln) (0)) <> 0))) (PreH3 : (0 <= (lenx + 1 ))) (PreH4 : (0 <= lenx)) (PreH5 : (lenx < INT_MAX)) (PreH6 : (0 <= lenn)) (PreH7 : (lenn < INT_MAX)) (PreH8 : ((Zlength (lx)) = lenx)) (PreH9 : ((Zlength (ln)) = lenn)) (PreH10 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < lenx)) -> ((Znth (k_4) (lx) (0)) <> 0))) (PreH11 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < lenn)) -> ((Znth (k_5) (ln) (0)) <> 0))) (PreH12 : (problem_144_pre lx ln )) (PreH13 : (ascii_range lx )) (PreH14 : (ascii_range ln )) (PreH15 : (fraction_parts lx sx ax bx )) (PreH16 : (fraction_parts ln sn cn dn )) (PreH17 : (fraction_values_safe ax bx cn dn )) (PreH18 : (0 < sx)) (PreH19 : (sx < lenx)) (PreH20 : (0 < sn)) (PreH21 : (sn < lenn)) (PreH22 : (c = 0)) (PreH23 : (d = 0)) ,
  forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))
.

Definition p144_simplify_entail_wit_7_split_goal_2 := 
forall (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (c: Z) (d: Z) (retval: Z) (PreH1 : (retval = lenn)) (PreH2 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenn)) -> ((Znth (k_3) (ln) (0)) <> 0))) (PreH3 : (0 <= (lenx + 1 ))) (PreH4 : (0 <= lenx)) (PreH5 : (lenx < INT_MAX)) (PreH6 : (0 <= lenn)) (PreH7 : (lenn < INT_MAX)) (PreH8 : ((Zlength (lx)) = lenx)) (PreH9 : ((Zlength (ln)) = lenn)) (PreH10 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < lenx)) -> ((Znth (k_4) (lx) (0)) <> 0))) (PreH11 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < lenn)) -> ((Znth (k_5) (ln) (0)) <> 0))) (PreH12 : (problem_144_pre lx ln )) (PreH13 : (ascii_range lx )) (PreH14 : (ascii_range ln )) (PreH15 : (fraction_parts lx sx ax bx )) (PreH16 : (fraction_parts ln sn cn dn )) (PreH17 : (fraction_values_safe ax bx cn dn )) (PreH18 : (0 < sx)) (PreH19 : (sx < lenx)) (PreH20 : (0 < sn)) (PreH21 : (sn < lenn)) (PreH22 : (c = 0)) (PreH23 : (d = 0)) ,
  forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))
.

Definition p144_simplify_entail_wit_8 := 
(
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (c: Z) (d: Z) (PreH1 : (0 <= lenx)) (PreH2 : (lenx < INT_MAX)) (PreH3 : (0 <= lenn)) (PreH4 : (lenn < INT_MAX)) (PreH5 : ((Zlength (lx)) = lenx)) (PreH6 : ((Zlength (ln)) = lenn)) (PreH7 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenx)) -> ((Znth (k_3) (lx) (0)) <> 0))) (PreH8 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < lenn)) -> ((Znth (k_4) (ln) (0)) <> 0))) (PreH9 : (problem_144_pre lx ln )) (PreH10 : (ascii_range lx )) (PreH11 : (ascii_range ln )) (PreH12 : (fraction_parts lx sx ax bx )) (PreH13 : (fraction_parts ln sn cn dn )) (PreH14 : (fraction_values_safe ax bx cn dn )) (PreH15 : (0 < sx)) (PreH16 : (sx < lenx)) (PreH17 : (0 < sn)) (PreH18 : (sn < lenn)) (PreH19 : (c = 0)) (PreH20 : (d = 0)) ,
  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= lenx) ” 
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
  &&  “ (0 < sx) ” 
  &&  “ (sx < lenx) ” 
  &&  “ (0 < sn) ” 
  &&  “ (sn < lenn) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= sn) ” 
  &&  “ (0 <= c) ” 
  &&  “ (c <= cn) ” 
  &&  “ (d = 0) ” 
  &&  “ (c = (parse_digits ((sublist (0) (0) (ln))))) ”
  &&  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
) \/
(
forall (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (c: Z) (d: Z) (PreH1 : (0 <= lenx)) (PreH2 : (lenx < INT_MAX)) (PreH3 : (0 <= lenn)) (PreH4 : (lenn < INT_MAX)) (PreH5 : ((Zlength (lx)) = lenx)) (PreH6 : ((Zlength (ln)) = lenn)) (PreH7 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenx)) -> ((Znth (k_3) (lx) (0)) <> 0))) (PreH8 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < lenn)) -> ((Znth (k_4) (ln) (0)) <> 0))) (PreH9 : (problem_144_pre lx ln )) (PreH10 : (ascii_range lx )) (PreH11 : (ascii_range ln )) (PreH12 : (fraction_parts lx sx ax bx )) (PreH13 : (fraction_parts ln sn cn dn )) (PreH14 : (fraction_values_safe ax bx cn dn )) (PreH15 : (0 < sx)) (PreH16 : (sx < lenx)) (PreH17 : (0 < sn)) (PreH18 : (sn < lenn)) (PreH19 : (c = 0)) (PreH20 : (d = 0)) ,
  TT && emp 
|--
  “ (0 = (parse_digits ((sublist (0) (0) (ln))))) ” 
  &&  “ (0 <= cn) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0)) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0)) ”
  &&  emp
).

Definition p144_simplify_entail_wit_8_split_goal_1 := 
forall (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (c: Z) (d: Z) (PreH1 : (0 <= lenx)) (PreH2 : (lenx < INT_MAX)) (PreH3 : (0 <= lenn)) (PreH4 : (lenn < INT_MAX)) (PreH5 : ((Zlength (lx)) = lenx)) (PreH6 : ((Zlength (ln)) = lenn)) (PreH7 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenx)) -> ((Znth (k_3) (lx) (0)) <> 0))) (PreH8 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < lenn)) -> ((Znth (k_4) (ln) (0)) <> 0))) (PreH9 : (problem_144_pre lx ln )) (PreH10 : (ascii_range lx )) (PreH11 : (ascii_range ln )) (PreH12 : (fraction_parts lx sx ax bx )) (PreH13 : (fraction_parts ln sn cn dn )) (PreH14 : (fraction_values_safe ax bx cn dn )) (PreH15 : (0 < sx)) (PreH16 : (sx < lenx)) (PreH17 : (0 < sn)) (PreH18 : (sn < lenn)) (PreH19 : (c = 0)) (PreH20 : (d = 0)) ,
  (0 = (parse_digits ((sublist (0) (0) (ln)))))
.

Definition p144_simplify_entail_wit_8_split_goal_2 := 
forall (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (c: Z) (d: Z) (PreH1 : (0 <= lenx)) (PreH2 : (lenx < INT_MAX)) (PreH3 : (0 <= lenn)) (PreH4 : (lenn < INT_MAX)) (PreH5 : ((Zlength (lx)) = lenx)) (PreH6 : ((Zlength (ln)) = lenn)) (PreH7 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenx)) -> ((Znth (k_3) (lx) (0)) <> 0))) (PreH8 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < lenn)) -> ((Znth (k_4) (ln) (0)) <> 0))) (PreH9 : (problem_144_pre lx ln )) (PreH10 : (ascii_range lx )) (PreH11 : (ascii_range ln )) (PreH12 : (fraction_parts lx sx ax bx )) (PreH13 : (fraction_parts ln sn cn dn )) (PreH14 : (fraction_values_safe ax bx cn dn )) (PreH15 : (0 < sx)) (PreH16 : (sx < lenx)) (PreH17 : (0 < sn)) (PreH18 : (sn < lenn)) (PreH19 : (c = 0)) (PreH20 : (d = 0)) ,
  (0 <= cn)
.

Definition p144_simplify_entail_wit_8_split_goal_3 := 
forall (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (c: Z) (d: Z) (PreH1 : (0 <= lenx)) (PreH2 : (lenx < INT_MAX)) (PreH3 : (0 <= lenn)) (PreH4 : (lenn < INT_MAX)) (PreH5 : ((Zlength (lx)) = lenx)) (PreH6 : ((Zlength (ln)) = lenn)) (PreH7 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenx)) -> ((Znth (k_3) (lx) (0)) <> 0))) (PreH8 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < lenn)) -> ((Znth (k_4) (ln) (0)) <> 0))) (PreH9 : (problem_144_pre lx ln )) (PreH10 : (ascii_range lx )) (PreH11 : (ascii_range ln )) (PreH12 : (fraction_parts lx sx ax bx )) (PreH13 : (fraction_parts ln sn cn dn )) (PreH14 : (fraction_values_safe ax bx cn dn )) (PreH15 : (0 < sx)) (PreH16 : (sx < lenx)) (PreH17 : (0 < sn)) (PreH18 : (sn < lenn)) (PreH19 : (c = 0)) (PreH20 : (d = 0)) ,
  forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))
.

Definition p144_simplify_entail_wit_8_split_goal_4 := 
forall (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (c: Z) (d: Z) (PreH1 : (0 <= lenx)) (PreH2 : (lenx < INT_MAX)) (PreH3 : (0 <= lenn)) (PreH4 : (lenn < INT_MAX)) (PreH5 : ((Zlength (lx)) = lenx)) (PreH6 : ((Zlength (ln)) = lenn)) (PreH7 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenx)) -> ((Znth (k_3) (lx) (0)) <> 0))) (PreH8 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < lenn)) -> ((Znth (k_4) (ln) (0)) <> 0))) (PreH9 : (problem_144_pre lx ln )) (PreH10 : (ascii_range lx )) (PreH11 : (ascii_range ln )) (PreH12 : (fraction_parts lx sx ax bx )) (PreH13 : (fraction_parts ln sn cn dn )) (PreH14 : (fraction_values_safe ax bx cn dn )) (PreH15 : (0 < sx)) (PreH16 : (sx < lenx)) (PreH17 : (0 < sn)) (PreH18 : (sn < lenn)) (PreH19 : (c = 0)) (PreH20 : (d = 0)) ,
  forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))
.

Definition p144_simplify_entail_wit_9 := 
(
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (i: Z) (PreH1 : ((Znth i (app (ln) ((cons (0) ((@nil Z))))) 0) <> 47)) (PreH2 : (0 <= (lenx + 1 ))) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : (0 <= i)) (PreH22 : (i <= sn)) (PreH23 : (0 <= c)) (PreH24 : (c <= cn)) (PreH25 : (d = 0)) (PreH26 : (c = (parse_digits ((sublist (0) (i) (ln)))))) ,
  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= lenx) ” 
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
  &&  “ (0 < sx) ” 
  &&  “ (sx < lenx) ” 
  &&  “ (0 < sn) ” 
  &&  “ (sn < lenn) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= sn) ” 
  &&  “ (0 <= ((c * 10 ) + ((Znth i (app (ln) ((cons (0) ((@nil Z))))) 0) - 48 ) )) ” 
  &&  “ (((c * 10 ) + ((Znth i (app (ln) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= cn) ” 
  &&  “ (d = 0) ” 
  &&  “ (((c * 10 ) + ((Znth i (app (ln) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = (parse_digits ((sublist (0) ((i + 1 )) (ln))))) ”
  &&  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
) \/
(
forall (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (i: Z) (PreH1 : ((Znth i (app (ln) ((cons (0) ((@nil Z))))) 0) <> 47)) (PreH2 : (0 <= (lenx + 1 ))) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : (0 <= i)) (PreH22 : (i <= sn)) (PreH23 : (0 <= c)) (PreH24 : (c <= cn)) (PreH25 : (d = 0)) (PreH26 : (c = (parse_digits ((sublist (0) (i) (ln)))))) ,
  TT && emp 
|--
  “ (((c * 10 ) + ((Znth i (app (ln) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = (parse_digits ((sublist (0) ((i + 1 )) (ln))))) ” 
  &&  “ (((c * 10 ) + ((Znth i (app (ln) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= cn) ” 
  &&  “ (0 <= ((c * 10 ) + ((Znth i (app (ln) ((cons (0) ((@nil Z))))) 0) - 48 ) )) ” 
  &&  “ ((i + 1 ) <= sn) ”
  &&  emp
).

Definition p144_simplify_entail_wit_9_split_goal_1 := 
forall (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (i: Z) (PreH1 : ((Znth i (app (ln) ((cons (0) ((@nil Z))))) 0) <> 47)) (PreH2 : (0 <= (lenx + 1 ))) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : (0 <= i)) (PreH22 : (i <= sn)) (PreH23 : (0 <= c)) (PreH24 : (c <= cn)) (PreH25 : (d = 0)) (PreH26 : (c = (parse_digits ((sublist (0) (i) (ln)))))) ,
  (((c * 10 ) + ((Znth i (app (ln) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = (parse_digits ((sublist (0) ((i + 1 )) (ln)))))
.

Definition p144_simplify_entail_wit_9_split_goal_2 := 
forall (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (i: Z) (PreH1 : ((Znth i (app (ln) ((cons (0) ((@nil Z))))) 0) <> 47)) (PreH2 : (0 <= (lenx + 1 ))) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : (0 <= i)) (PreH22 : (i <= sn)) (PreH23 : (0 <= c)) (PreH24 : (c <= cn)) (PreH25 : (d = 0)) (PreH26 : (c = (parse_digits ((sublist (0) (i) (ln)))))) ,
  (((c * 10 ) + ((Znth i (app (ln) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= cn)
.

Definition p144_simplify_entail_wit_9_split_goal_3 := 
forall (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (i: Z) (PreH1 : ((Znth i (app (ln) ((cons (0) ((@nil Z))))) 0) <> 47)) (PreH2 : (0 <= (lenx + 1 ))) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : (0 <= i)) (PreH22 : (i <= sn)) (PreH23 : (0 <= c)) (PreH24 : (c <= cn)) (PreH25 : (d = 0)) (PreH26 : (c = (parse_digits ((sublist (0) (i) (ln)))))) ,
  (0 <= ((c * 10 ) + ((Znth i (app (ln) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
.

Definition p144_simplify_entail_wit_9_split_goal_4 := 
forall (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (i: Z) (PreH1 : ((Znth i (app (ln) ((cons (0) ((@nil Z))))) 0) <> 47)) (PreH2 : (0 <= (lenx + 1 ))) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : (0 <= i)) (PreH22 : (i <= sn)) (PreH23 : (0 <= c)) (PreH24 : (c <= cn)) (PreH25 : (d = 0)) (PreH26 : (c = (parse_digits ((sublist (0) (i) (ln)))))) ,
  ((i + 1 ) <= sn)
.

Definition p144_simplify_entail_wit_10 := 
(
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (i: Z) (PreH1 : ((Znth i (app (ln) ((cons (0) ((@nil Z))))) 0) = 47)) (PreH2 : (0 <= (lenx + 1 ))) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenx)) -> ((Znth (k_3) (lx) (0)) <> 0))) (PreH10 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < lenn)) -> ((Znth (k_4) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : (0 <= i)) (PreH22 : (i <= sn)) (PreH23 : (0 <= c)) (PreH24 : (c <= cn)) (PreH25 : (d = 0)) (PreH26 : (c = (parse_digits ((sublist (0) (i) (ln)))))) ,
  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= lenx) ” 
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
  &&  “ (0 < sx) ” 
  &&  “ (sx < lenx) ” 
  &&  “ (0 < sn) ” 
  &&  “ (sn < lenn) ” 
  &&  “ (d = 0) ”
  &&  ((( &( "i" ) )) # Int  |-> sn)
  **  ((( &( "c" ) )) # Int  |-> cn)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
) \/
(
forall (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (i: Z) (PreH1 : ((Znth i (app (ln) ((cons (0) ((@nil Z))))) 0) = 47)) (PreH2 : (0 <= (lenx + 1 ))) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenx)) -> ((Znth (k_3) (lx) (0)) <> 0))) (PreH10 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < lenn)) -> ((Znth (k_4) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : (0 <= i)) (PreH22 : (i <= sn)) (PreH23 : (0 <= c)) (PreH24 : (c <= cn)) (PreH25 : (d = 0)) (PreH26 : (c = (parse_digits ((sublist (0) (i) (ln)))))) ,
  TT && emp 
|--
  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0)) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0)) ” 
  &&  “ (i = sn) ” 
  &&  “ (c = cn) ”
  &&  emp
).

Definition p144_simplify_entail_wit_10_split_goal_1 := 
forall (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (i: Z) (PreH1 : ((Znth i (app (ln) ((cons (0) ((@nil Z))))) 0) = 47)) (PreH2 : (0 <= (lenx + 1 ))) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenx)) -> ((Znth (k_3) (lx) (0)) <> 0))) (PreH10 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < lenn)) -> ((Znth (k_4) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : (0 <= i)) (PreH22 : (i <= sn)) (PreH23 : (0 <= c)) (PreH24 : (c <= cn)) (PreH25 : (d = 0)) (PreH26 : (c = (parse_digits ((sublist (0) (i) (ln)))))) ,
  forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))
.

Definition p144_simplify_entail_wit_10_split_goal_2 := 
forall (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (i: Z) (PreH1 : ((Znth i (app (ln) ((cons (0) ((@nil Z))))) 0) = 47)) (PreH2 : (0 <= (lenx + 1 ))) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenx)) -> ((Znth (k_3) (lx) (0)) <> 0))) (PreH10 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < lenn)) -> ((Znth (k_4) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : (0 <= i)) (PreH22 : (i <= sn)) (PreH23 : (0 <= c)) (PreH24 : (c <= cn)) (PreH25 : (d = 0)) (PreH26 : (c = (parse_digits ((sublist (0) (i) (ln)))))) ,
  forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))
.

Definition p144_simplify_entail_wit_10_split_goal_3 := 
forall (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (i: Z) (PreH1 : ((Znth i (app (ln) ((cons (0) ((@nil Z))))) 0) = 47)) (PreH2 : (0 <= (lenx + 1 ))) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenx)) -> ((Znth (k_3) (lx) (0)) <> 0))) (PreH10 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < lenn)) -> ((Znth (k_4) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : (0 <= i)) (PreH22 : (i <= sn)) (PreH23 : (0 <= c)) (PreH24 : (c <= cn)) (PreH25 : (d = 0)) (PreH26 : (c = (parse_digits ((sublist (0) (i) (ln)))))) ,
  (i = sn)
.

Definition p144_simplify_entail_wit_10_split_goal_4 := 
forall (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (i: Z) (PreH1 : ((Znth i (app (ln) ((cons (0) ((@nil Z))))) 0) = 47)) (PreH2 : (0 <= (lenx + 1 ))) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenx)) -> ((Znth (k_3) (lx) (0)) <> 0))) (PreH10 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < lenn)) -> ((Znth (k_4) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : (0 <= i)) (PreH22 : (i <= sn)) (PreH23 : (0 <= c)) (PreH24 : (c <= cn)) (PreH25 : (d = 0)) (PreH26 : (c = (parse_digits ((sublist (0) (i) (ln)))))) ,
  (c = cn)
.

Definition p144_simplify_entail_wit_11 := 
(
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (PreH1 : (0 <= lenx)) (PreH2 : (lenx < INT_MAX)) (PreH3 : (0 <= lenn)) (PreH4 : (lenn < INT_MAX)) (PreH5 : ((Zlength (lx)) = lenx)) (PreH6 : ((Zlength (ln)) = lenn)) (PreH7 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenx)) -> ((Znth (k_3) (lx) (0)) <> 0))) (PreH8 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < lenn)) -> ((Znth (k_4) (ln) (0)) <> 0))) (PreH9 : (problem_144_pre lx ln )) (PreH10 : (ascii_range lx )) (PreH11 : (ascii_range ln )) (PreH12 : (fraction_parts lx sx ax bx )) (PreH13 : (fraction_parts ln sn cn dn )) (PreH14 : (fraction_values_safe ax bx cn dn )) (PreH15 : (0 < sx)) (PreH16 : (sx < lenx)) (PreH17 : (0 < sn)) (PreH18 : (sn < lenn)) (PreH19 : (d = 0)) ,
  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= lenx) ” 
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
  &&  “ (0 < sx) ” 
  &&  “ (sx < lenx) ” 
  &&  “ (0 < sn) ” 
  &&  “ (sn < lenn) ” 
  &&  “ ((sn + 1 ) <= (sn + 1 )) ” 
  &&  “ ((sn + 1 ) <= lenn) ” 
  &&  “ (0 <= d) ” 
  &&  “ (d <= dn) ” 
  &&  “ (d = (parse_digits ((sublist ((sn + 1 )) ((sn + 1 )) (ln))))) ”
  &&  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
) \/
(
forall (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (PreH1 : (0 <= lenx)) (PreH2 : (lenx < INT_MAX)) (PreH3 : (0 <= lenn)) (PreH4 : (lenn < INT_MAX)) (PreH5 : ((Zlength (lx)) = lenx)) (PreH6 : ((Zlength (ln)) = lenn)) (PreH7 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenx)) -> ((Znth (k_3) (lx) (0)) <> 0))) (PreH8 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < lenn)) -> ((Znth (k_4) (ln) (0)) <> 0))) (PreH9 : (problem_144_pre lx ln )) (PreH10 : (ascii_range lx )) (PreH11 : (ascii_range ln )) (PreH12 : (fraction_parts lx sx ax bx )) (PreH13 : (fraction_parts ln sn cn dn )) (PreH14 : (fraction_values_safe ax bx cn dn )) (PreH15 : (0 < sx)) (PreH16 : (sx < lenx)) (PreH17 : (0 < sn)) (PreH18 : (sn < lenn)) (PreH19 : (d = 0)) ,
  TT && emp 
|--
  “ (0 = (parse_digits ((sublist ((sn + 1 )) ((sn + 1 )) (ln))))) ” 
  &&  “ (0 <= dn) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0)) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0)) ”
  &&  emp
).

Definition p144_simplify_entail_wit_11_split_goal_1 := 
forall (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (PreH1 : (0 <= lenx)) (PreH2 : (lenx < INT_MAX)) (PreH3 : (0 <= lenn)) (PreH4 : (lenn < INT_MAX)) (PreH5 : ((Zlength (lx)) = lenx)) (PreH6 : ((Zlength (ln)) = lenn)) (PreH7 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenx)) -> ((Znth (k_3) (lx) (0)) <> 0))) (PreH8 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < lenn)) -> ((Znth (k_4) (ln) (0)) <> 0))) (PreH9 : (problem_144_pre lx ln )) (PreH10 : (ascii_range lx )) (PreH11 : (ascii_range ln )) (PreH12 : (fraction_parts lx sx ax bx )) (PreH13 : (fraction_parts ln sn cn dn )) (PreH14 : (fraction_values_safe ax bx cn dn )) (PreH15 : (0 < sx)) (PreH16 : (sx < lenx)) (PreH17 : (0 < sn)) (PreH18 : (sn < lenn)) (PreH19 : (d = 0)) ,
  (0 = (parse_digits ((sublist ((sn + 1 )) ((sn + 1 )) (ln)))))
.

Definition p144_simplify_entail_wit_11_split_goal_2 := 
forall (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (PreH1 : (0 <= lenx)) (PreH2 : (lenx < INT_MAX)) (PreH3 : (0 <= lenn)) (PreH4 : (lenn < INT_MAX)) (PreH5 : ((Zlength (lx)) = lenx)) (PreH6 : ((Zlength (ln)) = lenn)) (PreH7 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenx)) -> ((Znth (k_3) (lx) (0)) <> 0))) (PreH8 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < lenn)) -> ((Znth (k_4) (ln) (0)) <> 0))) (PreH9 : (problem_144_pre lx ln )) (PreH10 : (ascii_range lx )) (PreH11 : (ascii_range ln )) (PreH12 : (fraction_parts lx sx ax bx )) (PreH13 : (fraction_parts ln sn cn dn )) (PreH14 : (fraction_values_safe ax bx cn dn )) (PreH15 : (0 < sx)) (PreH16 : (sx < lenx)) (PreH17 : (0 < sn)) (PreH18 : (sn < lenn)) (PreH19 : (d = 0)) ,
  (0 <= dn)
.

Definition p144_simplify_entail_wit_11_split_goal_3 := 
forall (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (PreH1 : (0 <= lenx)) (PreH2 : (lenx < INT_MAX)) (PreH3 : (0 <= lenn)) (PreH4 : (lenn < INT_MAX)) (PreH5 : ((Zlength (lx)) = lenx)) (PreH6 : ((Zlength (ln)) = lenn)) (PreH7 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenx)) -> ((Znth (k_3) (lx) (0)) <> 0))) (PreH8 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < lenn)) -> ((Znth (k_4) (ln) (0)) <> 0))) (PreH9 : (problem_144_pre lx ln )) (PreH10 : (ascii_range lx )) (PreH11 : (ascii_range ln )) (PreH12 : (fraction_parts lx sx ax bx )) (PreH13 : (fraction_parts ln sn cn dn )) (PreH14 : (fraction_values_safe ax bx cn dn )) (PreH15 : (0 < sx)) (PreH16 : (sx < lenx)) (PreH17 : (0 < sn)) (PreH18 : (sn < lenn)) (PreH19 : (d = 0)) ,
  forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))
.

Definition p144_simplify_entail_wit_11_split_goal_4 := 
forall (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (PreH1 : (0 <= lenx)) (PreH2 : (lenx < INT_MAX)) (PreH3 : (0 <= lenn)) (PreH4 : (lenn < INT_MAX)) (PreH5 : ((Zlength (lx)) = lenx)) (PreH6 : ((Zlength (ln)) = lenn)) (PreH7 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenx)) -> ((Znth (k_3) (lx) (0)) <> 0))) (PreH8 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < lenn)) -> ((Znth (k_4) (ln) (0)) <> 0))) (PreH9 : (problem_144_pre lx ln )) (PreH10 : (ascii_range lx )) (PreH11 : (ascii_range ln )) (PreH12 : (fraction_parts lx sx ax bx )) (PreH13 : (fraction_parts ln sn cn dn )) (PreH14 : (fraction_values_safe ax bx cn dn )) (PreH15 : (0 < sx)) (PreH16 : (sx < lenx)) (PreH17 : (0 < sn)) (PreH18 : (sn < lenn)) (PreH19 : (d = 0)) ,
  forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))
.

Definition p144_simplify_entail_wit_12 := 
(
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (i: Z) (PreH1 : (0 <= (lenx + 1 ))) (PreH2 : (i < lenn)) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : ((sn + 1 ) <= i)) (PreH22 : (i <= lenn)) (PreH23 : (0 <= d)) (PreH24 : (d <= dn)) (PreH25 : (d = (parse_digits ((sublist ((sn + 1 )) (i) (ln)))))) ,
  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= lenx) ” 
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
  &&  “ (0 < sx) ” 
  &&  “ (sx < lenx) ” 
  &&  “ (0 < sn) ” 
  &&  “ (sn < lenn) ” 
  &&  “ ((sn + 1 ) <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= lenn) ” 
  &&  “ (0 <= ((d * 10 ) + ((Znth i (app (ln) ((cons (0) ((@nil Z))))) 0) - 48 ) )) ” 
  &&  “ (((d * 10 ) + ((Znth i (app (ln) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= dn) ” 
  &&  “ (((d * 10 ) + ((Znth i (app (ln) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = (parse_digits ((sublist ((sn + 1 )) ((i + 1 )) (ln))))) ”
  &&  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
) \/
(
forall (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (i: Z) (PreH1 : (0 <= (lenx + 1 ))) (PreH2 : (i < lenn)) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : ((sn + 1 ) <= i)) (PreH22 : (i <= lenn)) (PreH23 : (0 <= d)) (PreH24 : (d <= dn)) (PreH25 : (d = (parse_digits ((sublist ((sn + 1 )) (i) (ln)))))) ,
  TT && emp 
|--
  “ (((d * 10 ) + ((Znth i (app (ln) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = (parse_digits ((sublist ((sn + 1 )) ((i + 1 )) (ln))))) ” 
  &&  “ (((d * 10 ) + ((Znth i (app (ln) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= dn) ” 
  &&  “ (0 <= ((d * 10 ) + ((Znth i (app (ln) ((cons (0) ((@nil Z))))) 0) - 48 ) )) ”
  &&  emp
).

Definition p144_simplify_entail_wit_12_split_goal_1 := 
forall (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (i: Z) (PreH1 : (0 <= (lenx + 1 ))) (PreH2 : (i < lenn)) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : ((sn + 1 ) <= i)) (PreH22 : (i <= lenn)) (PreH23 : (0 <= d)) (PreH24 : (d <= dn)) (PreH25 : (d = (parse_digits ((sublist ((sn + 1 )) (i) (ln)))))) ,
  (((d * 10 ) + ((Znth i (app (ln) ((cons (0) ((@nil Z))))) 0) - 48 ) ) = (parse_digits ((sublist ((sn + 1 )) ((i + 1 )) (ln)))))
.

Definition p144_simplify_entail_wit_12_split_goal_2 := 
forall (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (i: Z) (PreH1 : (0 <= (lenx + 1 ))) (PreH2 : (i < lenn)) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : ((sn + 1 ) <= i)) (PreH22 : (i <= lenn)) (PreH23 : (0 <= d)) (PreH24 : (d <= dn)) (PreH25 : (d = (parse_digits ((sublist ((sn + 1 )) (i) (ln)))))) ,
  (((d * 10 ) + ((Znth i (app (ln) ((cons (0) ((@nil Z))))) 0) - 48 ) ) <= dn)
.

Definition p144_simplify_entail_wit_12_split_goal_3 := 
forall (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (i: Z) (PreH1 : (0 <= (lenx + 1 ))) (PreH2 : (i < lenn)) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : ((sn + 1 ) <= i)) (PreH22 : (i <= lenn)) (PreH23 : (0 <= d)) (PreH24 : (d <= dn)) (PreH25 : (d = (parse_digits ((sublist ((sn + 1 )) (i) (ln)))))) ,
  (0 <= ((d * 10 ) + ((Znth i (app (ln) ((cons (0) ((@nil Z))))) 0) - 48 ) ))
.

Definition p144_simplify_return_wit_1 := 
(
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (i: Z) (PreH1 : (((ax * cn ) % ( (bx * d ) ) ) <> 0)) (PreH2 : (i >= lenn)) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenx)) -> ((Znth (k_3) (lx) (0)) <> 0))) (PreH10 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < lenn)) -> ((Znth (k_4) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : ((sn + 1 ) <= i)) (PreH22 : (i <= lenn)) (PreH23 : (0 <= d)) (PreH24 : (d <= dn)) (PreH25 : (d = (parse_digits ((sublist ((sn + 1 )) (i) (ln)))))) ,
  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ (0 = 0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0)) ” 
  &&  “ (problem_144_spec lx ln 0 ) ”
  &&  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
) \/
(
forall (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (i: Z) (PreH1 : (((ax * cn ) % ( (bx * d ) ) ) <> 0)) (PreH2 : (i >= lenn)) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenx)) -> ((Znth (k_3) (lx) (0)) <> 0))) (PreH10 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < lenn)) -> ((Znth (k_4) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : ((sn + 1 ) <= i)) (PreH22 : (i <= lenn)) (PreH23 : (0 <= d)) (PreH24 : (d <= dn)) (PreH25 : (d = (parse_digits ((sublist ((sn + 1 )) (i) (ln)))))) ,
  TT && emp 
|--
  “ (problem_144_spec lx ln 0 ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0)) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0)) ”
  &&  emp
).

Definition p144_simplify_return_wit_1_split_goal_1 := 
forall (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (i: Z) (PreH1 : (((ax * cn ) % ( (bx * d ) ) ) <> 0)) (PreH2 : (i >= lenn)) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenx)) -> ((Znth (k_3) (lx) (0)) <> 0))) (PreH10 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < lenn)) -> ((Znth (k_4) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : ((sn + 1 ) <= i)) (PreH22 : (i <= lenn)) (PreH23 : (0 <= d)) (PreH24 : (d <= dn)) (PreH25 : (d = (parse_digits ((sublist ((sn + 1 )) (i) (ln)))))) ,
  (problem_144_spec lx ln 0 )
.

Definition p144_simplify_return_wit_1_split_goal_2 := 
forall (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (i: Z) (PreH1 : (((ax * cn ) % ( (bx * d ) ) ) <> 0)) (PreH2 : (i >= lenn)) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenx)) -> ((Znth (k_3) (lx) (0)) <> 0))) (PreH10 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < lenn)) -> ((Znth (k_4) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : ((sn + 1 ) <= i)) (PreH22 : (i <= lenn)) (PreH23 : (0 <= d)) (PreH24 : (d <= dn)) (PreH25 : (d = (parse_digits ((sublist ((sn + 1 )) (i) (ln)))))) ,
  forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))
.

Definition p144_simplify_return_wit_1_split_goal_3 := 
forall (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (i: Z) (PreH1 : (((ax * cn ) % ( (bx * d ) ) ) <> 0)) (PreH2 : (i >= lenn)) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenx)) -> ((Znth (k_3) (lx) (0)) <> 0))) (PreH10 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < lenn)) -> ((Znth (k_4) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : ((sn + 1 ) <= i)) (PreH22 : (i <= lenn)) (PreH23 : (0 <= d)) (PreH24 : (d <= dn)) (PreH25 : (d = (parse_digits ((sublist ((sn + 1 )) (i) (ln)))))) ,
  forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))
.

Definition p144_simplify_return_wit_2 := 
(
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (i: Z) (PreH1 : (((ax * cn ) % ( (bx * d ) ) ) = 0)) (PreH2 : (i >= lenn)) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenx)) -> ((Znth (k_3) (lx) (0)) <> 0))) (PreH10 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < lenn)) -> ((Znth (k_4) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : ((sn + 1 ) <= i)) (PreH22 : (i <= lenn)) (PreH23 : (0 <= d)) (PreH24 : (d <= dn)) (PreH25 : (d = (parse_digits ((sublist ((sn + 1 )) (i) (ln)))))) ,
  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ (1 = 1) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0)) ” 
  &&  “ (problem_144_spec lx ln 1 ) ”
  &&  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
) \/
(
forall (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (i: Z) (PreH1 : (((ax * cn ) % ( (bx * d ) ) ) = 0)) (PreH2 : (i >= lenn)) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenx)) -> ((Znth (k_3) (lx) (0)) <> 0))) (PreH10 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < lenn)) -> ((Znth (k_4) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : ((sn + 1 ) <= i)) (PreH22 : (i <= lenn)) (PreH23 : (0 <= d)) (PreH24 : (d <= dn)) (PreH25 : (d = (parse_digits ((sublist ((sn + 1 )) (i) (ln)))))) ,
  TT && emp 
|--
  “ (problem_144_spec lx ln 1 ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0)) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0)) ”
  &&  emp
).

Definition p144_simplify_return_wit_2_split_goal_1 := 
forall (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (i: Z) (PreH1 : (((ax * cn ) % ( (bx * d ) ) ) = 0)) (PreH2 : (i >= lenn)) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenx)) -> ((Znth (k_3) (lx) (0)) <> 0))) (PreH10 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < lenn)) -> ((Znth (k_4) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : ((sn + 1 ) <= i)) (PreH22 : (i <= lenn)) (PreH23 : (0 <= d)) (PreH24 : (d <= dn)) (PreH25 : (d = (parse_digits ((sublist ((sn + 1 )) (i) (ln)))))) ,
  (problem_144_spec lx ln 1 )
.

Definition p144_simplify_return_wit_2_split_goal_2 := 
forall (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (i: Z) (PreH1 : (((ax * cn ) % ( (bx * d ) ) ) = 0)) (PreH2 : (i >= lenn)) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenx)) -> ((Znth (k_3) (lx) (0)) <> 0))) (PreH10 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < lenn)) -> ((Znth (k_4) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : ((sn + 1 ) <= i)) (PreH22 : (i <= lenn)) (PreH23 : (0 <= d)) (PreH24 : (d <= dn)) (PreH25 : (d = (parse_digits ((sublist ((sn + 1 )) (i) (ln)))))) ,
  forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))
.

Definition p144_simplify_return_wit_2_split_goal_3 := 
forall (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (i: Z) (PreH1 : (((ax * cn ) % ( (bx * d ) ) ) = 0)) (PreH2 : (i >= lenn)) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenx)) -> ((Znth (k_3) (lx) (0)) <> 0))) (PreH10 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < lenn)) -> ((Znth (k_4) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : ((sn + 1 ) <= i)) (PreH22 : (i <= lenn)) (PreH23 : (0 <= d)) (PreH24 : (d <= dn)) (PreH25 : (d = (parse_digits ((sublist ((sn + 1 )) (i) (ln)))))) ,
  forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))
.

Definition p144_simplify_partial_solve_wit_1_pure := 
(
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (PreH1 : (0 <= lenx)) (PreH2 : (lenx < INT_MAX)) (PreH3 : (0 <= lenn)) (PreH4 : (lenn < INT_MAX)) (PreH5 : (0 <= lenx)) (PreH6 : (lenx < INT_MAX)) (PreH7 : (0 <= lenn)) (PreH8 : (lenn < INT_MAX)) (PreH9 : ((Zlength (lx)) = lenx)) (PreH10 : ((Zlength (ln)) = lenn)) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenx)) -> ((Znth (k_2) (lx) (0)) <> 0))) (PreH12 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenn)) -> ((Znth (k_3) (ln) (0)) <> 0))) (PreH13 : (problem_144_pre lx ln )) (PreH14 : (ascii_range lx )) (PreH15 : (ascii_range ln )) (PreH16 : (fraction_parts lx sx ax bx )) (PreH17 : (fraction_parts ln sn cn dn )) (PreH18 : (fraction_values_safe ax bx cn dn )) (PreH19 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < lenx)) -> ((Znth (k_4) (lx) (0)) <> 0))) (PreH20 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < lenn)) -> ((Znth (k_5) (ln) (0)) <> 0))) ,
  ((( &( "x_len" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "d" ) )) # Int  |-> 0)
  **  ((( &( "c" ) )) # Int  |-> 0)
  **  ((( &( "b" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Int  |-> 0)
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= lenx) ” 
  &&  “ (lenx < INT_MAX) ” 
  &&  “ ((Zlength (lx)) = lenx) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0)) ”
) \/
(
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (PreH1 : (0 <= INT_MAX)) (PreH2 : (0 >= INT_MIN)) (PreH3 : (0 <= (lenn + 1 ))) (PreH4 : (0 <= (lenx + 1 ))) (PreH5 : (0 <= lenx)) (PreH6 : (lenx < INT_MAX)) (PreH7 : (0 <= lenn)) (PreH8 : (lenn < INT_MAX)) (PreH9 : (0 <= lenx)) (PreH10 : (lenx < INT_MAX)) (PreH11 : (0 <= lenn)) (PreH12 : (lenn < INT_MAX)) (PreH13 : ((Zlength (lx)) = lenx)) (PreH14 : ((Zlength (ln)) = lenn)) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenx)) -> ((Znth (k_2) (lx) (0)) <> 0))) (PreH16 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenn)) -> ((Znth (k_3) (ln) (0)) <> 0))) (PreH17 : (problem_144_pre lx ln )) (PreH18 : (ascii_range lx )) (PreH19 : (ascii_range ln )) (PreH20 : (fraction_parts lx sx ax bx )) (PreH21 : (fraction_parts ln sn cn dn )) (PreH22 : (fraction_values_safe ax bx cn dn )) (PreH23 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < lenx)) -> ((Znth (k_4) (lx) (0)) <> 0))) (PreH24 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < lenn)) -> ((Znth (k_5) (ln) (0)) <> 0))) ,
  ((( &( "x_len" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "d" ) )) # Int  |-> 0)
  **  ((( &( "c" ) )) # Int  |-> 0)
  **  ((( &( "b" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Int  |-> 0)
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0)) ”
).

Definition p144_simplify_partial_solve_wit_1_pure_split_goal_1 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (PreH1 : (0 <= INT_MAX)) (PreH2 : (0 >= INT_MIN)) (PreH3 : (0 <= (lenn + 1 ))) (PreH4 : (0 <= (lenx + 1 ))) (PreH5 : (0 <= lenx)) (PreH6 : (lenx < INT_MAX)) (PreH7 : (0 <= lenn)) (PreH8 : (lenn < INT_MAX)) (PreH9 : (0 <= lenx)) (PreH10 : (lenx < INT_MAX)) (PreH11 : (0 <= lenn)) (PreH12 : (lenn < INT_MAX)) (PreH13 : ((Zlength (lx)) = lenx)) (PreH14 : ((Zlength (ln)) = lenn)) (PreH15 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenx)) -> ((Znth (k_2) (lx) (0)) <> 0))) (PreH16 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenn)) -> ((Znth (k_3) (ln) (0)) <> 0))) (PreH17 : (problem_144_pre lx ln )) (PreH18 : (ascii_range lx )) (PreH19 : (ascii_range ln )) (PreH20 : (fraction_parts lx sx ax bx )) (PreH21 : (fraction_parts ln sn cn dn )) (PreH22 : (fraction_values_safe ax bx cn dn )) (PreH23 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < lenx)) -> ((Znth (k_4) (lx) (0)) <> 0))) (PreH24 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < lenn)) -> ((Znth (k_5) (ln) (0)) <> 0))) ,
  ((( &( "x_len" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "d" ) )) # Int  |-> 0)
  **  ((( &( "c" ) )) # Int  |-> 0)
  **  ((( &( "b" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Int  |-> 0)
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0)) ”
.

Definition p144_simplify_partial_solve_wit_1_aux := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (PreH1 : (0 <= lenx)) (PreH2 : (lenx < INT_MAX)) (PreH3 : (0 <= lenn)) (PreH4 : (lenn < INT_MAX)) (PreH5 : (0 <= lenx)) (PreH6 : (lenx < INT_MAX)) (PreH7 : (0 <= lenn)) (PreH8 : (lenn < INT_MAX)) (PreH9 : ((Zlength (lx)) = lenx)) (PreH10 : ((Zlength (ln)) = lenn)) (PreH11 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenx)) -> ((Znth (k_2) (lx) (0)) <> 0))) (PreH12 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenn)) -> ((Znth (k_3) (ln) (0)) <> 0))) (PreH13 : (problem_144_pre lx ln )) (PreH14 : (ascii_range lx )) (PreH15 : (ascii_range ln )) (PreH16 : (fraction_parts lx sx ax bx )) (PreH17 : (fraction_parts ln sn cn dn )) (PreH18 : (fraction_values_safe ax bx cn dn )) (PreH19 : forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < lenx)) -> ((Znth (k_4) (lx) (0)) <> 0))) (PreH20 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < lenn)) -> ((Znth (k_5) (ln) (0)) <> 0))) ,
  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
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
  &&  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
.

Definition p144_simplify_partial_solve_wit_1 := p144_simplify_partial_solve_wit_1_pure -> p144_simplify_partial_solve_wit_1_aux.

Definition p144_simplify_partial_solve_wit_2 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (b: Z) (a: Z) (i: Z) (PreH1 : (0 <= lenx)) (PreH2 : (lenx < INT_MAX)) (PreH3 : (0 <= lenn)) (PreH4 : (lenn < INT_MAX)) (PreH5 : ((Zlength (lx)) = lenx)) (PreH6 : ((Zlength (ln)) = lenn)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH9 : (problem_144_pre lx ln )) (PreH10 : (ascii_range lx )) (PreH11 : (ascii_range ln )) (PreH12 : (fraction_parts lx sx ax bx )) (PreH13 : (fraction_parts ln sn cn dn )) (PreH14 : (fraction_values_safe ax bx cn dn )) (PreH15 : (0 < sx)) (PreH16 : (sx < lenx)) (PreH17 : (0 < sn)) (PreH18 : (sn < lenn)) (PreH19 : (0 <= i)) (PreH20 : (i <= sx)) (PreH21 : (0 <= a)) (PreH22 : (a <= ax)) (PreH23 : (b = 0)) (PreH24 : (c = 0)) (PreH25 : (d = 0)) (PreH26 : (a = (parse_digits ((sublist (0) (i) (lx)))))) ,
  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= (lenn + 1 )) ” 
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
  &&  “ (0 < sx) ” 
  &&  “ (sx < lenx) ” 
  &&  “ (0 < sn) ” 
  &&  “ (sn < lenn) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= sx) ” 
  &&  “ (0 <= a) ” 
  &&  “ (a <= ax) ” 
  &&  “ (b = 0) ” 
  &&  “ (c = 0) ” 
  &&  “ (d = 0) ” 
  &&  “ (a = (parse_digits ((sublist (0) (i) (lx))))) ”
  &&  (((x_pre + (i * sizeof(CHAR)))) # Char  |-> (Znth i (app (lx) ((cons (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i x_pre i 0 (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
.

Definition p144_simplify_partial_solve_wit_3 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (b: Z) (a: Z) (i: Z) (PreH1 : ((Znth i (app (lx) ((cons (0) ((@nil Z))))) 0) <> 47)) (PreH2 : (0 <= (lenn + 1 ))) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : (0 <= i)) (PreH22 : (i <= sx)) (PreH23 : (0 <= a)) (PreH24 : (a <= ax)) (PreH25 : (b = 0)) (PreH26 : (c = 0)) (PreH27 : (d = 0)) (PreH28 : (a = (parse_digits ((sublist (0) (i) (lx)))))) ,
  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ ((Znth i (app (lx) ((cons (0) ((@nil Z))))) 0) <> 47) ” 
  &&  “ (0 <= (lenn + 1 )) ” 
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
  &&  “ (0 < sx) ” 
  &&  “ (sx < lenx) ” 
  &&  “ (0 < sn) ” 
  &&  “ (sn < lenn) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= sx) ” 
  &&  “ (0 <= a) ” 
  &&  “ (a <= ax) ” 
  &&  “ (b = 0) ” 
  &&  “ (c = 0) ” 
  &&  “ (d = 0) ” 
  &&  “ (a = (parse_digits ((sublist (0) (i) (lx))))) ”
  &&  (((x_pre + (i * sizeof(CHAR)))) # Char  |-> (Znth i (app (lx) ((cons (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i x_pre i 0 (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
.

Definition p144_simplify_partial_solve_wit_4 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (b: Z) (i: Z) (PreH1 : (i < lenx)) (PreH2 : (0 <= lenx)) (PreH3 : (lenx < INT_MAX)) (PreH4 : (0 <= lenn)) (PreH5 : (lenn < INT_MAX)) (PreH6 : ((Zlength (lx)) = lenx)) (PreH7 : ((Zlength (ln)) = lenn)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH10 : (problem_144_pre lx ln )) (PreH11 : (ascii_range lx )) (PreH12 : (ascii_range ln )) (PreH13 : (fraction_parts lx sx ax bx )) (PreH14 : (fraction_parts ln sn cn dn )) (PreH15 : (fraction_values_safe ax bx cn dn )) (PreH16 : (0 < sx)) (PreH17 : (sx < lenx)) (PreH18 : (0 < sn)) (PreH19 : (sn < lenn)) (PreH20 : ((sx + 1 ) <= i)) (PreH21 : (i <= lenx)) (PreH22 : (0 <= b)) (PreH23 : (b <= bx)) (PreH24 : (c = 0)) (PreH25 : (d = 0)) (PreH26 : (b = (parse_digits ((sublist ((sx + 1 )) (i) (lx)))))) ,
  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= (lenn + 1 )) ” 
  &&  “ (i < lenx) ” 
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
  &&  “ (0 < sx) ” 
  &&  “ (sx < lenx) ” 
  &&  “ (0 < sn) ” 
  &&  “ (sn < lenn) ” 
  &&  “ ((sx + 1 ) <= i) ” 
  &&  “ (i <= lenx) ” 
  &&  “ (0 <= b) ” 
  &&  “ (b <= bx) ” 
  &&  “ (c = 0) ” 
  &&  “ (d = 0) ” 
  &&  “ (b = (parse_digits ((sublist ((sx + 1 )) (i) (lx))))) ”
  &&  (((x_pre + (i * sizeof(CHAR)))) # Char  |-> (Znth i (app (lx) ((cons (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i x_pre i 0 (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
.

Definition p144_simplify_partial_solve_wit_5_pure := 
(
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (c: Z) (d: Z) (PreH1 : (0 <= lenx)) (PreH2 : (lenx < INT_MAX)) (PreH3 : (0 <= lenn)) (PreH4 : (lenn < INT_MAX)) (PreH5 : ((Zlength (lx)) = lenx)) (PreH6 : ((Zlength (ln)) = lenn)) (PreH7 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenx)) -> ((Znth (k_2) (lx) (0)) <> 0))) (PreH8 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenn)) -> ((Znth (k_3) (ln) (0)) <> 0))) (PreH9 : (problem_144_pre lx ln )) (PreH10 : (ascii_range lx )) (PreH11 : (ascii_range ln )) (PreH12 : (fraction_parts lx sx ax bx )) (PreH13 : (fraction_parts ln sn cn dn )) (PreH14 : (fraction_values_safe ax bx cn dn )) (PreH15 : (0 < sx)) (PreH16 : (sx < lenx)) (PreH17 : (0 < sn)) (PreH18 : (sn < lenn)) (PreH19 : (c = 0)) (PreH20 : (d = 0)) ,
  ((( &( "n_len" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "i" ) )) # Int  |-> lenx)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> bx)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= lenn) ” 
  &&  “ (lenn < INT_MAX) ” 
  &&  “ ((Zlength (ln)) = lenn) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < lenn)) -> ((Znth (k) (ln) (0)) <> 0)) ”
) \/
(
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (c: Z) (d: Z) (PreH1 : (d <= INT_MAX)) (PreH2 : (c <= INT_MAX)) (PreH3 : (bx <= INT_MAX)) (PreH4 : (ax <= INT_MAX)) (PreH5 : (lenx <= INT_MAX)) (PreH6 : (d >= INT_MIN)) (PreH7 : (c >= INT_MIN)) (PreH8 : (bx >= INT_MIN)) (PreH9 : (ax >= INT_MIN)) (PreH10 : (lenx >= INT_MIN)) (PreH11 : (0 <= (lenn + 1 ))) (PreH12 : (0 <= (lenx + 1 ))) (PreH13 : (0 <= lenx)) (PreH14 : (lenx < INT_MAX)) (PreH15 : (0 <= lenn)) (PreH16 : (lenn < INT_MAX)) (PreH17 : ((Zlength (lx)) = lenx)) (PreH18 : ((Zlength (ln)) = lenn)) (PreH19 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenx)) -> ((Znth (k_2) (lx) (0)) <> 0))) (PreH20 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenn)) -> ((Znth (k_3) (ln) (0)) <> 0))) (PreH21 : (problem_144_pre lx ln )) (PreH22 : (ascii_range lx )) (PreH23 : (ascii_range ln )) (PreH24 : (fraction_parts lx sx ax bx )) (PreH25 : (fraction_parts ln sn cn dn )) (PreH26 : (fraction_values_safe ax bx cn dn )) (PreH27 : (0 < sx)) (PreH28 : (sx < lenx)) (PreH29 : (0 < sn)) (PreH30 : (sn < lenn)) (PreH31 : (c = 0)) (PreH32 : (d = 0)) ,
  ((( &( "n_len" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "i" ) )) # Int  |-> lenx)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> bx)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < lenn)) -> ((Znth (k) (ln) (0)) <> 0)) ”
).

Definition p144_simplify_partial_solve_wit_5_pure_split_goal_1 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (c: Z) (d: Z) (PreH1 : (d <= INT_MAX)) (PreH2 : (c <= INT_MAX)) (PreH3 : (bx <= INT_MAX)) (PreH4 : (ax <= INT_MAX)) (PreH5 : (lenx <= INT_MAX)) (PreH6 : (d >= INT_MIN)) (PreH7 : (c >= INT_MIN)) (PreH8 : (bx >= INT_MIN)) (PreH9 : (ax >= INT_MIN)) (PreH10 : (lenx >= INT_MIN)) (PreH11 : (0 <= (lenn + 1 ))) (PreH12 : (0 <= (lenx + 1 ))) (PreH13 : (0 <= lenx)) (PreH14 : (lenx < INT_MAX)) (PreH15 : (0 <= lenn)) (PreH16 : (lenn < INT_MAX)) (PreH17 : ((Zlength (lx)) = lenx)) (PreH18 : ((Zlength (ln)) = lenn)) (PreH19 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenx)) -> ((Znth (k_2) (lx) (0)) <> 0))) (PreH20 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenn)) -> ((Znth (k_3) (ln) (0)) <> 0))) (PreH21 : (problem_144_pre lx ln )) (PreH22 : (ascii_range lx )) (PreH23 : (ascii_range ln )) (PreH24 : (fraction_parts lx sx ax bx )) (PreH25 : (fraction_parts ln sn cn dn )) (PreH26 : (fraction_values_safe ax bx cn dn )) (PreH27 : (0 < sx)) (PreH28 : (sx < lenx)) (PreH29 : (0 < sn)) (PreH30 : (sn < lenn)) (PreH31 : (c = 0)) (PreH32 : (d = 0)) ,
  ((( &( "n_len" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len" ) )) # Int  |-> lenx)
  **  ((( &( "i" ) )) # Int  |-> lenx)
  **  ((( &( "a" ) )) # Int  |-> ax)
  **  ((( &( "b" ) )) # Int  |-> bx)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < lenn)) -> ((Znth (k) (ln) (0)) <> 0)) ”
.

Definition p144_simplify_partial_solve_wit_5_aux := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (c: Z) (d: Z) (PreH1 : (0 <= lenx)) (PreH2 : (lenx < INT_MAX)) (PreH3 : (0 <= lenn)) (PreH4 : (lenn < INT_MAX)) (PreH5 : ((Zlength (lx)) = lenx)) (PreH6 : ((Zlength (ln)) = lenn)) (PreH7 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenx)) -> ((Znth (k_2) (lx) (0)) <> 0))) (PreH8 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < lenn)) -> ((Znth (k_3) (ln) (0)) <> 0))) (PreH9 : (problem_144_pre lx ln )) (PreH10 : (ascii_range lx )) (PreH11 : (ascii_range ln )) (PreH12 : (fraction_parts lx sx ax bx )) (PreH13 : (fraction_parts ln sn cn dn )) (PreH14 : (fraction_values_safe ax bx cn dn )) (PreH15 : (0 < sx)) (PreH16 : (sx < lenx)) (PreH17 : (0 < sn)) (PreH18 : (sn < lenn)) (PreH19 : (c = 0)) (PreH20 : (d = 0)) ,
  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= lenn) ” 
  &&  “ (lenn < INT_MAX) ” 
  &&  “ ((Zlength (ln)) = lenn) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < lenn)) -> ((Znth (k) (ln) (0)) <> 0)) ” 
  &&  “ (0 <= (lenx + 1 )) ” 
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
  &&  “ (0 < sx) ” 
  &&  “ (sx < lenx) ” 
  &&  “ (0 < sn) ” 
  &&  “ (sn < lenn) ” 
  &&  “ (c = 0) ” 
  &&  “ (d = 0) ”
  &&  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
.

Definition p144_simplify_partial_solve_wit_5 := p144_simplify_partial_solve_wit_5_pure -> p144_simplify_partial_solve_wit_5_aux.

Definition p144_simplify_partial_solve_wit_6 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (i: Z) (PreH1 : (0 <= lenx)) (PreH2 : (lenx < INT_MAX)) (PreH3 : (0 <= lenn)) (PreH4 : (lenn < INT_MAX)) (PreH5 : ((Zlength (lx)) = lenx)) (PreH6 : ((Zlength (ln)) = lenn)) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH9 : (problem_144_pre lx ln )) (PreH10 : (ascii_range lx )) (PreH11 : (ascii_range ln )) (PreH12 : (fraction_parts lx sx ax bx )) (PreH13 : (fraction_parts ln sn cn dn )) (PreH14 : (fraction_values_safe ax bx cn dn )) (PreH15 : (0 < sx)) (PreH16 : (sx < lenx)) (PreH17 : (0 < sn)) (PreH18 : (sn < lenn)) (PreH19 : (0 <= i)) (PreH20 : (i <= sn)) (PreH21 : (0 <= c)) (PreH22 : (c <= cn)) (PreH23 : (d = 0)) (PreH24 : (c = (parse_digits ((sublist (0) (i) (ln)))))) ,
  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= (lenx + 1 )) ” 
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
  &&  “ (0 < sx) ” 
  &&  “ (sx < lenx) ” 
  &&  “ (0 < sn) ” 
  &&  “ (sn < lenn) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= sn) ” 
  &&  “ (0 <= c) ” 
  &&  “ (c <= cn) ” 
  &&  “ (d = 0) ” 
  &&  “ (c = (parse_digits ((sublist (0) (i) (ln))))) ”
  &&  (((n_pre + (i * sizeof(CHAR)))) # Char  |-> (Znth i (app (ln) ((cons (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i n_pre i 0 (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
.

Definition p144_simplify_partial_solve_wit_7 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (c: Z) (i: Z) (PreH1 : ((Znth i (app (ln) ((cons (0) ((@nil Z))))) 0) <> 47)) (PreH2 : (0 <= (lenx + 1 ))) (PreH3 : (0 <= lenx)) (PreH4 : (lenx < INT_MAX)) (PreH5 : (0 <= lenn)) (PreH6 : (lenn < INT_MAX)) (PreH7 : ((Zlength (lx)) = lenx)) (PreH8 : ((Zlength (ln)) = lenn)) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH10 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH11 : (problem_144_pre lx ln )) (PreH12 : (ascii_range lx )) (PreH13 : (ascii_range ln )) (PreH14 : (fraction_parts lx sx ax bx )) (PreH15 : (fraction_parts ln sn cn dn )) (PreH16 : (fraction_values_safe ax bx cn dn )) (PreH17 : (0 < sx)) (PreH18 : (sx < lenx)) (PreH19 : (0 < sn)) (PreH20 : (sn < lenn)) (PreH21 : (0 <= i)) (PreH22 : (i <= sn)) (PreH23 : (0 <= c)) (PreH24 : (c <= cn)) (PreH25 : (d = 0)) (PreH26 : (c = (parse_digits ((sublist (0) (i) (ln)))))) ,
  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
|--
  “ ((Znth i (app (ln) ((cons (0) ((@nil Z))))) 0) <> 47) ” 
  &&  “ (0 <= (lenx + 1 )) ” 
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
  &&  “ (0 < sx) ” 
  &&  “ (sx < lenx) ” 
  &&  “ (0 < sn) ” 
  &&  “ (sn < lenn) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= sn) ” 
  &&  “ (0 <= c) ” 
  &&  “ (c <= cn) ” 
  &&  “ (d = 0) ” 
  &&  “ (c = (parse_digits ((sublist (0) (i) (ln))))) ”
  &&  (((n_pre + (i * sizeof(CHAR)))) # Char  |-> (Znth i (app (ln) ((cons (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i n_pre i 0 (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
.

Definition p144_simplify_partial_solve_wit_8 := 
forall (n_pre: Z) (x_pre: Z) (dn: Z) (cn: Z) (bx: Z) (ax: Z) (sn: Z) (sx: Z) (lenn: Z) (lenx: Z) (ln: (@list Z)) (lx: (@list Z)) (d: Z) (i: Z) (PreH1 : (i < lenn)) (PreH2 : (0 <= lenx)) (PreH3 : (lenx < INT_MAX)) (PreH4 : (0 <= lenn)) (PreH5 : (lenn < INT_MAX)) (PreH6 : ((Zlength (lx)) = lenx)) (PreH7 : ((Zlength (ln)) = lenn)) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < lenx)) -> ((Znth (k) (lx) (0)) <> 0))) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < lenn)) -> ((Znth (k_2) (ln) (0)) <> 0))) (PreH10 : (problem_144_pre lx ln )) (PreH11 : (ascii_range lx )) (PreH12 : (ascii_range ln )) (PreH13 : (fraction_parts lx sx ax bx )) (PreH14 : (fraction_parts ln sn cn dn )) (PreH15 : (fraction_values_safe ax bx cn dn )) (PreH16 : (0 < sx)) (PreH17 : (sx < lenx)) (PreH18 : (0 < sn)) (PreH19 : (sn < lenn)) (PreH20 : ((sn + 1 ) <= i)) (PreH21 : (i <= lenn)) (PreH22 : (0 <= d)) (PreH23 : (d <= dn)) (PreH24 : (d = (parse_digits ((sublist ((sn + 1 )) (i) (ln)))))) ,
  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full n_pre (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= (lenx + 1 )) ” 
  &&  “ (i < lenn) ” 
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
  &&  “ (0 < sx) ” 
  &&  “ (sx < lenx) ” 
  &&  “ (0 < sn) ” 
  &&  “ (sn < lenn) ” 
  &&  “ ((sn + 1 ) <= i) ” 
  &&  “ (i <= lenn) ” 
  &&  “ (0 <= d) ” 
  &&  “ (d <= dn) ” 
  &&  “ (d = (parse_digits ((sublist ((sn + 1 )) (i) (ln))))) ”
  &&  (((n_pre + (i * sizeof(CHAR)))) # Char  |-> (Znth i (app (ln) ((cons (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i n_pre i 0 (lenn + 1 ) (app (ln) ((cons (0) ((@nil Z))))) )
  **  (CharArray.full x_pre (lenx + 1 ) (app (lx) ((cons (0) ((@nil Z))))) )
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
