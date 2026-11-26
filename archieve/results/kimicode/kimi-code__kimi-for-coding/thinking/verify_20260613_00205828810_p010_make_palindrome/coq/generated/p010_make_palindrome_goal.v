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
Require Import SimpleC.EE.CAV.verify_20260613_00205828810_p010_make_palindrome.deps.p010_make_palindrome.
Require Import SimpleC.EE.CAV.verify_20260613_00205828810_p010_make_palindrome.deps.string_bridge.
Local Open Scope sac.
Require Import char_array_strategy_goal.
Require Import char_array_strategy_proof.

(*----- Function is_pal_suffix -----*)

Definition is_pal_suffix_safety_wit_1 := 
forall (n_pre: Z) (start_pre: Z) (s_pre: Z) (l: (@list Z)) ,
  “ (0 <= start_pre) ” 
  &&  “ (start_pre <= n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n_pre) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> start_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "start" ) )) # Int  |-> start_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  (CharArray.full s_pre (n_pre + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ ((n_pre - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n_pre - 1 )) ”
.

Definition is_pal_suffix_safety_wit_2 := 
forall (n_pre: Z) (start_pre: Z) (s_pre: Z) (l: (@list Z)) ,
  “ (0 <= start_pre) ” 
  &&  “ (start_pre <= n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n_pre) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> start_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "start" ) )) # Int  |-> start_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  (CharArray.full s_pre (n_pre + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition is_pal_suffix_safety_wit_3 := 
forall (l: (@list Z)) (start: Z) (i_addr_v: Z) (j_addr_v: Z) (n: Z) (s: Z) ,
  “ (pal_suffix start l ) ”
  &&  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i_addr_v)
  **  ((( &( "j" ) )) # Int  |-> j_addr_v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (CharArray.full s (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition is_pal_suffix_safety_wit_4 := 
forall (l: (@list Z)) (i: Z) (j: Z) (start: Z) (n: Z) (s: Z) ,
  “ ((Znth (i) (l) (0)) <> (Znth (j) (l) (0))) ” 
  &&  “ ((i - start ) = ((n - 1 ) - j )) ” 
  &&  “ (0 <= (i - start )) ” 
  &&  “ ~((pal_suffix start l )) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (CharArray.full s (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition is_pal_suffix_safety_wit_5 := 
forall (l: (@list Z)) (s: Z) (j: Z) (i: Z) (n: Z) (start: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = (Znth j (app (l) ((cons (0) (nil)))) 0)) ” 
  &&  “ (i < j) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (start <= i) ” 
  &&  “ (i <= (j + 1 )) ” 
  &&  “ (j < n) ” 
  &&  “ ((i - start ) = ((n - 1 ) - j )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i - start ))) -> ((Znth ((start + k_2 )) (l) (0)) = (Znth (((n - 1 ) - k_2 )) (l) (0)))) ”
  &&  (CharArray.full s (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition is_pal_suffix_safety_wit_6 := 
forall (l: (@list Z)) (s: Z) (j: Z) (i: Z) (n: Z) (start: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = (Znth j (app (l) ((cons (0) (nil)))) 0)) ” 
  &&  “ (i < j) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (start <= i) ” 
  &&  “ (i <= (j + 1 )) ” 
  &&  “ (j < n) ” 
  &&  “ ((i - start ) = ((n - 1 ) - j )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i - start ))) -> ((Znth ((start + k_2 )) (l) (0)) = (Znth (((n - 1 ) - k_2 )) (l) (0)))) ”
  &&  (CharArray.full s (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition is_pal_suffix_safety_wit_7 := 
forall (l: (@list Z)) (s: Z) (j: Z) (i: Z) (n: Z) (start: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = (Znth j (app (l) ((cons (0) (nil)))) 0)) ” 
  &&  “ (i < j) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (start <= i) ” 
  &&  “ (i <= (j + 1 )) ” 
  &&  “ (j < n) ” 
  &&  “ ((i - start ) = ((n - 1 ) - j )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i - start ))) -> ((Znth ((start + k_2 )) (l) (0)) = (Znth (((n - 1 ) - k_2 )) (l) (0)))) ”
  &&  (CharArray.full s (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> (i + 1 ))
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((j - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition is_pal_suffix_safety_wit_8 := 
forall (l: (@list Z)) (s: Z) (j: Z) (i: Z) (n: Z) (start: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = (Znth j (app (l) ((cons (0) (nil)))) 0)) ” 
  &&  “ (i < j) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (start <= i) ” 
  &&  “ (i <= (j + 1 )) ” 
  &&  “ (j < n) ” 
  &&  “ ((i - start ) = ((n - 1 ) - j )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i - start ))) -> ((Znth ((start + k_2 )) (l) (0)) = (Znth (((n - 1 ) - k_2 )) (l) (0)))) ”
  &&  (CharArray.full s (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> (i + 1 ))
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition is_pal_suffix_safety_wit_9 := 
forall (l: (@list Z)) (start: Z) (i_addr_v: Z) (j_addr_v: Z) (n: Z) (s: Z) ,
  “ (pal_suffix start l ) ”
  &&  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "i" ) )) # Int  |-> i_addr_v)
  **  ((( &( "j" ) )) # Int  |-> j_addr_v)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (CharArray.full s (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition is_pal_suffix_entail_wit_1 := 
forall (n_pre: Z) (start_pre: Z) (s_pre: Z) (l: (@list Z)) ,
  “ (start_pre = n_pre) ” 
  &&  “ (0 <= start_pre) ” 
  &&  “ (start_pre <= n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n_pre) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full s_pre (n_pre + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (pal_suffix start_pre l ) ”
  &&  (CharArray.full s_pre (n_pre + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition is_pal_suffix_entail_wit_2 := 
forall (n_pre: Z) (start_pre: Z) (s_pre: Z) (l: (@list Z)) ,
  “ (start_pre <> n_pre) ” 
  &&  “ (0 <= start_pre) ” 
  &&  “ (start_pre <= n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n_pre) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_pre)) -> ((Znth (k_3) (l) (0)) <> 0)) ”
  &&  (CharArray.full s_pre (n_pre + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= start_pre) ” 
  &&  “ (start_pre <= n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n_pre) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (start_pre <= start_pre) ” 
  &&  “ (start_pre <= ((n_pre - 1 ) + 1 )) ” 
  &&  “ ((n_pre - 1 ) < n_pre) ” 
  &&  “ ((start_pre - start_pre ) = ((n_pre - 1 ) - (n_pre - 1 ) )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (start_pre - start_pre ))) -> ((Znth ((start_pre + k_2 )) (l) (0)) = (Znth (((n_pre - 1 ) - k_2 )) (l) (0)))) ”
  &&  (CharArray.full s_pre (n_pre + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition is_pal_suffix_entail_wit_3 := 
forall (l: (@list Z)) (s: Z) (j: Z) (i: Z) (n: Z) (start: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> (Znth j (app (l) ((cons (0) (nil)))) 0)) ” 
  &&  “ (i < j) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (start <= i) ” 
  &&  “ (i <= (j + 1 )) ” 
  &&  “ (j < n) ” 
  &&  “ ((i - start ) = ((n - 1 ) - j )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i - start ))) -> ((Znth ((start + k_2 )) (l) (0)) = (Znth (((n - 1 ) - k_2 )) (l) (0)))) ”
  &&  (CharArray.full s (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ ((Znth (i) (l) (0)) <> (Znth (j) (l) (0))) ” 
  &&  “ ((i - start ) = ((n - 1 ) - j )) ” 
  &&  “ (0 <= (i - start )) ” 
  &&  “ ~((pal_suffix start l )) ”
  &&  (CharArray.full s (n + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition is_pal_suffix_entail_wit_4 := 
forall (l: (@list Z)) (s: Z) (j: Z) (i: Z) (n: Z) (start: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = (Znth j (app (l) ((cons (0) (nil)))) 0)) ” 
  &&  “ (i < j) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (start <= i) ” 
  &&  “ (i <= (j + 1 )) ” 
  &&  “ (j < n) ” 
  &&  “ ((i - start ) = ((n - 1 ) - j )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i - start ))) -> ((Znth ((start + k_2 )) (l) (0)) = (Znth (((n - 1 ) - k_2 )) (l) (0)))) ”
  &&  (CharArray.full s (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= start) ” 
  &&  “ (start <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (start <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= ((j - 1 ) + 1 )) ” 
  &&  “ ((j - 1 ) < n) ” 
  &&  “ (((i + 1 ) - start ) = ((n - 1 ) - (j - 1 ) )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((i + 1 ) - start ))) -> ((Znth ((start + k_2 )) (l) (0)) = (Znth (((n - 1 ) - k_2 )) (l) (0)))) ”
  &&  (CharArray.full s (n + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition is_pal_suffix_entail_wit_5 := 
forall (l: (@list Z)) (s: Z) (j: Z) (i: Z) (n: Z) (start: Z) ,
  “ (i >= j) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (start <= i) ” 
  &&  “ (i <= (j + 1 )) ” 
  &&  “ (j < n) ” 
  &&  “ ((i - start ) = ((n - 1 ) - j )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i - start ))) -> ((Znth ((start + k_2 )) (l) (0)) = (Znth (((n - 1 ) - k_2 )) (l) (0)))) ”
  &&  (CharArray.full s (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (pal_suffix start l ) ”
  &&  (CharArray.full s (n + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition is_pal_suffix_return_wit_1 := 
forall (n_pre: Z) (start_pre: Z) (s_pre: Z) (l: (@list Z)) (start: Z) (n: Z) (s: Z) ,
  “ (pal_suffix start l ) ”
  &&  (CharArray.full s (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  (“ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (1 = 1) ” 
  &&  “ (pal_suffix start_pre l ) ”
  &&  (CharArray.full s_pre (n_pre + 1 ) (app (l) ((cons (0) (nil)))) ))
  ||
  (“ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (1 = 0) ” 
  &&  “ ~((pal_suffix start_pre l )) ”
  &&  (CharArray.full s_pre (n_pre + 1 ) (app (l) ((cons (0) (nil)))) ))
.

Definition is_pal_suffix_return_wit_2 := 
forall (n_pre: Z) (start_pre: Z) (s_pre: Z) (l: (@list Z)) (i: Z) (j: Z) (start: Z) (n: Z) (s: Z) ,
  “ ((Znth (i) (l) (0)) <> (Znth (j) (l) (0))) ” 
  &&  “ ((i - start ) = ((n - 1 ) - j )) ” 
  &&  “ (0 <= (i - start )) ” 
  &&  “ ~((pal_suffix start l )) ”
  &&  (CharArray.full s (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  (“ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 = 1) ” 
  &&  “ (pal_suffix start_pre l ) ”
  &&  (CharArray.full s_pre (n_pre + 1 ) (app (l) ((cons (0) (nil)))) ))
  ||
  (“ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 = 0) ” 
  &&  “ ~((pal_suffix start_pre l )) ”
  &&  (CharArray.full s_pre (n_pre + 1 ) (app (l) ((cons (0) (nil)))) ))
.

Definition is_pal_suffix_return_wit_3 := 
forall (n_pre: Z) (start_pre: Z) (s_pre: Z) (l: (@list Z)) (start: Z) (n: Z) (s: Z) ,
  “ (pal_suffix start l ) ”
  &&  (CharArray.full s (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  (“ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (1 = 1) ” 
  &&  “ (pal_suffix start_pre l ) ”
  &&  (CharArray.full s_pre (n_pre + 1 ) (app (l) ((cons (0) (nil)))) ))
  ||
  (“ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (1 = 0) ” 
  &&  “ ~((pal_suffix start_pre l )) ”
  &&  (CharArray.full s_pre (n_pre + 1 ) (app (l) ((cons (0) (nil)))) ))
.

Definition is_pal_suffix_partial_solve_wit_1 := 
forall (l: (@list Z)) (s: Z) (j: Z) (i: Z) (n: Z) (start: Z) ,
  “ (i < j) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (start <= i) ” 
  &&  “ (i <= (j + 1 )) ” 
  &&  “ (j < n) ” 
  &&  “ ((i - start ) = ((n - 1 ) - j )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i - start ))) -> ((Znth ((start + k_2 )) (l) (0)) = (Znth (((n - 1 ) - k_2 )) (l) (0)))) ”
  &&  (CharArray.full s (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (i < j) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (start <= i) ” 
  &&  “ (i <= (j + 1 )) ” 
  &&  “ (j < n) ” 
  &&  “ ((i - start ) = ((n - 1 ) - j )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i - start ))) -> ((Znth ((start + k_2 )) (l) (0)) = (Znth (((n - 1 ) - k_2 )) (l) (0)))) ”
  &&  (((s + (i * sizeof(CHAR) ) )) # Char  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i s i 0 (n + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition is_pal_suffix_partial_solve_wit_2 := 
forall (l: (@list Z)) (s: Z) (j: Z) (i: Z) (n: Z) (start: Z) ,
  “ (i < j) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (start <= i) ” 
  &&  “ (i <= (j + 1 )) ” 
  &&  “ (j < n) ” 
  &&  “ ((i - start ) = ((n - 1 ) - j )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i - start ))) -> ((Znth ((start + k_2 )) (l) (0)) = (Znth (((n - 1 ) - k_2 )) (l) (0)))) ”
  &&  (CharArray.full s (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (i < j) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (start <= i) ” 
  &&  “ (i <= (j + 1 )) ” 
  &&  “ (j < n) ” 
  &&  “ ((i - start ) = ((n - 1 ) - j )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i - start ))) -> ((Znth ((start + k_2 )) (l) (0)) = (Znth (((n - 1 ) - k_2 )) (l) (0)))) ”
  &&  (((s + (j * sizeof(CHAR) ) )) # Char  |-> (Znth j (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i s j 0 (n + 1 ) (app (l) ((cons (0) (nil)))) )
.

(*----- Function p010_make_palindrome -----*)

Definition p010_make_palindrome_safety_wit_1 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |-> retval)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p010_make_palindrome_safety_wit_2 := 
forall (str_pre: Z) (l: (@list Z)) (best: Z) (n: Z) (i: Z) ,
  “ (best <> n) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (best = n) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l ))) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ False ”
.

Definition p010_make_palindrome_safety_wit_3 := 
forall (str_pre: Z) (l: (@list Z)) (best: Z) (n: Z) (i: Z) ,
  “ (best = n) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best < i) ” 
  &&  “ (best < n) ” 
  &&  “ (pal_suffix best l ) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < best)) -> ~((pal_suffix t l ))) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ False ”
.

Definition p010_make_palindrome_safety_wit_4 := 
forall (str_pre: Z) (l: (@list Z)) (best: Z) (n: Z) (i: Z) (retval: Z) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (retval = 0) ” 
  &&  “ ~((pal_suffix i l )) ” 
  &&  “ (best = n) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (best = n) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l ))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "ok" ) )) # Int  |-> retval)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p010_make_palindrome_safety_wit_5 := 
forall (str_pre: Z) (l: (@list Z)) (best: Z) (n: Z) (i: Z) (retval: Z) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (retval = 1) ” 
  &&  “ (pal_suffix i l ) ” 
  &&  “ (best = n) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (best = n) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l ))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "ok" ) )) # Int  |-> retval)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p010_make_palindrome_safety_wit_6 := 
forall (str_pre: Z) (l: (@list Z)) (best: Z) (n: Z) (i: Z) (retval: Z) ,
  “ (retval = 1) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (retval = 0) ” 
  &&  “ ~((pal_suffix i l )) ” 
  &&  “ (best = n) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (best = n) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l ))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "ok" ) )) # Int  |-> retval)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ False ”
.

Definition p010_make_palindrome_safety_wit_7 := 
forall (str_pre: Z) (l: (@list Z)) (best: Z) (n: Z) (i: Z) (retval: Z) ,
  “ (retval <> 1) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (retval = 1) ” 
  &&  “ (pal_suffix i l ) ” 
  &&  “ (best = n) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (best = n) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l ))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "ok" ) )) # Int  |-> retval)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ False ”
.

Definition p010_make_palindrome_safety_wit_8 := 
forall (str_pre: Z) (l: (@list Z)) (best: Z) (n: Z) (i: Z) ,
  “ (best <> n) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best < i) ” 
  &&  “ (best < n) ” 
  &&  “ (pal_suffix best l ) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < best)) -> ~((pal_suffix t l ))) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p010_make_palindrome_safety_wit_9 := 
forall (str_pre: Z) (l: (@list Z)) (best: Z) (n: Z) (i: Z) (retval: Z) ,
  “ (retval <> 1) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (retval = 0) ” 
  &&  “ ~((pal_suffix i l )) ” 
  &&  “ (best = n) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (best = n) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l ))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p010_make_palindrome_safety_wit_10 := 
forall (str_pre: Z) (l: (@list Z)) (best: Z) (n: Z) (i: Z) (retval: Z) ,
  “ (retval = 1) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (retval = 1) ” 
  &&  “ (pal_suffix i l ) ” 
  &&  “ (best = n) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (best = n) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l ))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "best" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p010_make_palindrome_safety_wit_11 := 
forall (str_pre: Z) (l: (@list Z)) (best: Z) (n: Z) (i: Z) ,
  “ (best <> n) ” 
  &&  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (best = n) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l ))) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ False ”
.

Definition p010_make_palindrome_safety_wit_12 := 
forall (str_pre: Z) (l: (@list Z)) (best: Z) (n: Z) (i: Z) ,
  “ (best = n) ” 
  &&  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best < i) ” 
  &&  “ (best < n) ” 
  &&  “ (pal_suffix best l ) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < best)) -> ~((pal_suffix t l ))) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ False ”
.

Definition p010_make_palindrome_safety_wit_13 := 
forall (str_pre: Z) (l: (@list Z)) (best: Z) (n: Z) (i: Z) ,
  “ (best = n) ” 
  &&  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (best = n) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l ))) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p010_make_palindrome_safety_wit_14 := 
forall (str_pre: Z) (l: (@list Z)) (best: Z) (n: Z) (i: Z) ,
  “ (best <> n) ” 
  &&  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best < i) ” 
  &&  “ (best < n) ” 
  &&  “ (pal_suffix best l ) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < best)) -> ~((pal_suffix t l ))) ”
  &&  ((( &( "out_len" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ ((n + best ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n + best )) ”
.

Definition p010_make_palindrome_safety_wit_15 := 
forall (str_pre: Z) (l: (@list Z)) (best: Z) (n: Z) (i: Z) ,
  “ (best = n) ” 
  &&  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (best = n) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l ))) ”
  &&  ((( &( "out_len" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "best" ) )) # Int  |-> 0)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ ((n + 0 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n + 0 )) ”
.

Definition p010_make_palindrome_safety_wit_16 := 
forall (str_pre: Z) (l: (@list Z)) (best: Z) (n: Z) (i: Z) ,
  “ (best = n) ” 
  &&  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (best = n) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l ))) ”
  &&  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "out_len" ) )) # Int  |-> (n + 0 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "best" ) )) # Int  |-> 0)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (((n + 0 ) + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((n + 0 ) + 1 )) ”
.

Definition p010_make_palindrome_safety_wit_17 := 
forall (str_pre: Z) (l: (@list Z)) (best: Z) (n: Z) (i: Z) ,
  “ (best = n) ” 
  &&  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (best = n) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l ))) ”
  &&  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "out_len" ) )) # Int  |-> (n + 0 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "best" ) )) # Int  |-> 0)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p010_make_palindrome_safety_wit_18 := 
forall (str_pre: Z) (l: (@list Z)) (best: Z) (n: Z) (i: Z) ,
  “ (best <> n) ” 
  &&  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best < i) ” 
  &&  “ (best < n) ” 
  &&  “ (pal_suffix best l ) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < best)) -> ~((pal_suffix t l ))) ”
  &&  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "out_len" ) )) # Int  |-> (n + best ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (((n + best ) + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((n + best ) + 1 )) ”
.

Definition p010_make_palindrome_safety_wit_19 := 
forall (str_pre: Z) (l: (@list Z)) (best: Z) (n: Z) (i: Z) ,
  “ (best <> n) ” 
  &&  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best < i) ” 
  &&  “ (best < n) ” 
  &&  “ (pal_suffix best l ) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < best)) -> ~((pal_suffix t l ))) ”
  &&  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "out_len" ) )) # Int  |-> (n + best ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p010_make_palindrome_safety_wit_20 := 
forall (str_pre: Z) (l: (@list Z)) (best: Z) (n: Z) (i: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (best <> n) ” 
  &&  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best < i) ” 
  &&  “ (best < n) ” 
  &&  “ (pal_suffix best l ) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < best)) -> ~((pal_suffix t l ))) ”
  &&  (CharArray.undef_full retval ((n + best ) + 1 ) )
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "out_len" ) )) # Int  |-> (n + best ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p010_make_palindrome_safety_wit_21 := 
forall (str_pre: Z) (l: (@list Z)) (best: Z) (n: Z) (i: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (best = n) ” 
  &&  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (best = n) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l ))) ”
  &&  (CharArray.undef_full retval ((n + 0 ) + 1 ) )
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "out_len" ) )) # Int  |-> (n + 0 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "best" ) )) # Int  |-> 0)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p010_make_palindrome_safety_wit_22 := 
forall (str_pre: Z) (l: (@list Z)) (out: Z) (out_len: Z) (best: Z) (n: Z) (i: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < (INT_MAX ÷ 2 )) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < INT_MAX) ” 
  &&  “ (out_len = (n + best )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (out <> 0) ”
  &&  (CharArray.full out (i + 1 ) (app ((sublist (0) (i) (l))) ((cons ((Znth i (app (l) ((cons (0) (nil)))) 0)) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (out_len + 1 ) )
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p010_make_palindrome_safety_wit_23 := 
forall (str_pre: Z) (l: (@list Z)) (out: Z) (out_len: Z) (best: Z) (n: Z) (i: Z) ,
  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < (INT_MAX ÷ 2 )) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < INT_MAX) ” 
  &&  “ (out_len = (n + best )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (out <> 0) ”
  &&  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out i (sublist (0) (i) (l)) )
  **  (CharArray.undef_seg out i (out_len + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p010_make_palindrome_safety_wit_24 := 
forall (str_pre: Z) (l: (@list Z)) (out: Z) (out_len: Z) (n: Z) (best: Z) (k: Z) ,
  “ (k < best) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= best) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < INT_MAX) ” 
  &&  “ (out_len = (n + best )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < n)) -> ((Znth (t) (l) (0)) <> 0)) ” 
  &&  “ (out <> 0) ”
  &&  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (n + k ) (app (l) ((rev ((sublist (0) (k) (l)))))) )
  **  (CharArray.undef_seg out (n + k ) (out_len + 1 ) )
|--
  “ ((n + k ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n + k )) ”
.

Definition p010_make_palindrome_safety_wit_25 := 
forall (str_pre: Z) (l: (@list Z)) (out: Z) (out_len: Z) (n: Z) (best: Z) (k: Z) ,
  “ (k < best) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= best) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < INT_MAX) ” 
  &&  “ (out_len = (n + best )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < n)) -> ((Znth (t) (l) (0)) <> 0)) ” 
  &&  “ (out <> 0) ”
  &&  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (n + k ) (app (l) ((rev ((sublist (0) (k) (l)))))) )
  **  (CharArray.undef_seg out (n + k ) (out_len + 1 ) )
|--
  “ (((best - 1 ) - k ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((best - 1 ) - k )) ”
.

Definition p010_make_palindrome_safety_wit_26 := 
forall (str_pre: Z) (l: (@list Z)) (out: Z) (out_len: Z) (n: Z) (best: Z) (k: Z) ,
  “ (k < best) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= best) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < INT_MAX) ” 
  &&  “ (out_len = (n + best )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < n)) -> ((Znth (t) (l) (0)) <> 0)) ” 
  &&  “ (out <> 0) ”
  &&  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (n + k ) (app (l) ((rev ((sublist (0) (k) (l)))))) )
  **  (CharArray.undef_seg out (n + k ) (out_len + 1 ) )
|--
  “ ((best - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (best - 1 )) ”
.

Definition p010_make_palindrome_safety_wit_27 := 
forall (str_pre: Z) (l: (@list Z)) (out: Z) (out_len: Z) (n: Z) (best: Z) (k: Z) ,
  “ (k < best) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= best) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < INT_MAX) ” 
  &&  “ (out_len = (n + best )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < n)) -> ((Znth (t) (l) (0)) <> 0)) ” 
  &&  “ (out <> 0) ”
  &&  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (n + k ) (app (l) ((rev ((sublist (0) (k) (l)))))) )
  **  (CharArray.undef_seg out (n + k ) (out_len + 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p010_make_palindrome_safety_wit_28 := 
forall (str_pre: Z) (l: (@list Z)) (out: Z) (out_len: Z) (n: Z) (best: Z) (k: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (0 <= (n + k )) ” 
  &&  “ (k < best) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= best) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < INT_MAX) ” 
  &&  “ (out_len = (n + best )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < n)) -> ((Znth (t) (l) (0)) <> 0)) ” 
  &&  “ (out <> 0) ”
  &&  (CharArray.full out ((n + k ) + 1 ) (app ((app (l) ((rev ((sublist (0) (k) (l))))))) ((cons ((Znth ((best - 1 ) - k ) (app (l) ((cons (0) (nil)))) 0)) (nil)))) )
  **  (CharArray.undef_seg out ((n + k ) + 1 ) (out_len + 1 ) )
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition p010_make_palindrome_safety_wit_29 := 
forall (str_pre: Z) (l: (@list Z)) (out: Z) (out_len: Z) (n: Z) (best: Z) (k: Z) ,
  “ (k >= best) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= best) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < INT_MAX) ” 
  &&  “ (out_len = (n + best )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < n)) -> ((Znth (t) (l) (0)) <> 0)) ” 
  &&  “ (out <> 0) ”
  &&  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (n + k ) (app (l) ((rev ((sublist (0) (k) (l)))))) )
  **  (CharArray.undef_seg out (n + k ) (out_len + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p010_make_palindrome_entail_wit_1 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ (retval = len) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  (“ (0 <= 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = retval) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < retval)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval < 0) ” 
  &&  “ (retval < retval) ” 
  &&  “ (pal_suffix retval l ) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < retval)) -> ~((pal_suffix t l ))) ”
  &&  (CharArray.full str_pre (retval + 1 ) (app (l) ((cons (0) (nil)))) ))
  ||
  (“ (0 <= 0) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = retval) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < retval)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (retval = retval) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < 0)) -> ~((pal_suffix t_2 l ))) ”
  &&  (CharArray.full str_pre (retval + 1 ) (app (l) ((cons (0) (nil)))) ))
.

Definition p010_make_palindrome_entail_wit_2_1 := 
forall (str_pre: Z) (l: (@list Z)) (best: Z) (n: Z) (i: Z) (retval: Z) ,
  “ (retval = 1) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (retval = 1) ” 
  &&  “ (pal_suffix i l ) ” 
  &&  “ (best = n) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (best = n) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < i)) -> ~((pal_suffix t_2 l ))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  (“ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (i + 1 )) ” 
  &&  “ (i < n) ” 
  &&  “ (pal_suffix i l ) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l ))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) ))
  ||
  (“ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (i = n) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < (i + 1 ))) -> ~((pal_suffix t_2 l ))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) ))
.

Definition p010_make_palindrome_entail_wit_2_2 := 
forall (str_pre: Z) (l: (@list Z)) (best: Z) (n: Z) (i: Z) (retval: Z) ,
  “ (retval <> 1) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (retval = 0) ” 
  &&  “ ~((pal_suffix i l )) ” 
  &&  “ (best = n) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (best = n) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < i)) -> ~((pal_suffix t_2 l ))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  (“ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best < (i + 1 )) ” 
  &&  “ (best < n) ” 
  &&  “ (pal_suffix best l ) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < best)) -> ~((pal_suffix t l ))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) ))
  ||
  (“ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (best = n) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < (i + 1 ))) -> ~((pal_suffix t_2 l ))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) ))
.

Definition p010_make_palindrome_entail_wit_2_3 := 
forall (str_pre: Z) (l: (@list Z)) (best: Z) (n: Z) (i: Z) ,
  “ (best <> n) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best < i) ” 
  &&  “ (best < n) ” 
  &&  “ (pal_suffix best l ) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < best)) -> ~((pal_suffix t l ))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  (“ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best < (i + 1 )) ” 
  &&  “ (best < n) ” 
  &&  “ (pal_suffix best l ) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < best)) -> ~((pal_suffix t l ))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) ))
  ||
  (“ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (best = n) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < (i + 1 ))) -> ~((pal_suffix t_2 l ))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) ))
.

Definition p010_make_palindrome_entail_wit_3_1 := 
forall (str_pre: Z) (l: (@list Z)) (best: Z) (n: Z) (i: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (best = n) ” 
  &&  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (best = n) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l ))) ”
  &&  (CharArray.undef_full retval ((n + 0 ) + 1 ) )
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= 0) ” 
  &&  “ (0 <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < (INT_MAX ÷ 2 )) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= n) ” 
  &&  “ (0 <= (n + 0 )) ” 
  &&  “ ((n + 0 ) < INT_MAX) ” 
  &&  “ ((n + 0 ) = (n + 0 )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (retval <> 0) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full retval 0 (sublist (0) (0) (l)) )
  **  (CharArray.undef_seg retval 0 ((n + 0 ) + 1 ) )
.

Definition p010_make_palindrome_entail_wit_3_2 := 
forall (str_pre: Z) (l: (@list Z)) (best: Z) (n: Z) (i: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (best <> n) ” 
  &&  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best < i) ” 
  &&  “ (best < n) ” 
  &&  “ (pal_suffix best l ) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < best)) -> ~((pal_suffix t l ))) ”
  &&  (CharArray.undef_full retval ((n + best ) + 1 ) )
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= 0) ” 
  &&  “ (0 <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < (INT_MAX ÷ 2 )) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= n) ” 
  &&  “ (0 <= (n + best )) ” 
  &&  “ ((n + best ) < INT_MAX) ” 
  &&  “ ((n + best ) = (n + best )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (retval <> 0) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full retval 0 (sublist (0) (0) (l)) )
  **  (CharArray.undef_seg retval 0 ((n + best ) + 1 ) )
.

Definition p010_make_palindrome_entail_wit_4 := 
forall (str_pre: Z) (l: (@list Z)) (out: Z) (out_len: Z) (best: Z) (n: Z) (i: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < (INT_MAX ÷ 2 )) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < INT_MAX) ” 
  &&  “ (out_len = (n + best )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (out <> 0) ”
  &&  (CharArray.full out (i + 1 ) (app ((sublist (0) (i) (l))) ((cons ((Znth i (app (l) ((cons (0) (nil)))) 0)) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (out_len + 1 ) )
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < (INT_MAX ÷ 2 )) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < INT_MAX) ” 
  &&  “ (out_len = (n + best )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (out <> 0) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (i + 1 ) (sublist (0) ((i + 1 )) (l)) )
  **  (CharArray.undef_seg out (i + 1 ) (out_len + 1 ) )
.

Definition p010_make_palindrome_entail_wit_5 := 
forall (str_pre: Z) (l: (@list Z)) (out: Z) (out_len: Z) (best: Z) (n: Z) (i: Z) ,
  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < (INT_MAX ÷ 2 )) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < INT_MAX) ” 
  &&  “ (out_len = (n + best )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (out <> 0) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out i (sublist (0) (i) (l)) )
  **  (CharArray.undef_seg out i (out_len + 1 ) )
|--
  “ (0 <= 0) ” 
  &&  “ (0 <= best) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < INT_MAX) ” 
  &&  “ (out_len = (n + best )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < n)) -> ((Znth (t) (l) (0)) <> 0)) ” 
  &&  “ (out <> 0) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (n + 0 ) (app (l) ((rev ((sublist (0) (0) (l)))))) )
  **  (CharArray.undef_seg out (n + 0 ) (out_len + 1 ) )
.

Definition p010_make_palindrome_entail_wit_6 := 
forall (str_pre: Z) (l: (@list Z)) (out: Z) (out_len: Z) (n: Z) (best: Z) (k: Z) ,
  “ (0 <= (n + 1 )) ” 
  &&  “ (0 <= (n + k )) ” 
  &&  “ (k < best) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= best) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < INT_MAX) ” 
  &&  “ (out_len = (n + best )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < n)) -> ((Znth (t) (l) (0)) <> 0)) ” 
  &&  “ (out <> 0) ”
  &&  (CharArray.full out ((n + k ) + 1 ) (app ((app (l) ((rev ((sublist (0) (k) (l))))))) ((cons ((Znth ((best - 1 ) - k ) (app (l) ((cons (0) (nil)))) 0)) (nil)))) )
  **  (CharArray.undef_seg out ((n + k ) + 1 ) (out_len + 1 ) )
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= best) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < INT_MAX) ” 
  &&  “ (out_len = (n + best )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < n)) -> ((Znth (t) (l) (0)) <> 0)) ” 
  &&  “ (out <> 0) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (n + (k + 1 ) ) (app (l) ((rev ((sublist (0) ((k + 1 )) (l)))))) )
  **  (CharArray.undef_seg out (n + (k + 1 ) ) (out_len + 1 ) )
.

Definition p010_make_palindrome_entail_wit_7 := 
forall (str_pre: Z) (l: (@list Z)) (out: Z) (out_len: Z) (n: Z) (best: Z) (k: Z) ,
  “ (0 <= (n + k )) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (k >= best) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= best) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < INT_MAX) ” 
  &&  “ (out_len = (n + best )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (t_2: Z) , (((0 <= t_2) /\ (t_2 < n)) -> ((Znth (t_2) (l) (0)) <> 0)) ” 
  &&  “ (out <> 0) ”
  &&  (CharArray.full out ((n + k ) + 1 ) (app ((app (l) ((rev ((sublist (0) (k) (l))))))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg out (out_len + 1 ) (out_len + 1 ) )
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  EX (out_len_addr_v: Z)  (i_addr_v: Z)  (best_addr_v: Z)  (out_l: (@list Z)) ,
  “ (out_l = (app (l) ((rev ((sublist (0) (best) (l))))))) ” 
  &&  “ ((Zlength (out_l)) = out_len) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < INT_MAX) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < (Zlength (out_l)))) -> ((Znth (t) (out_l) (0)) <> 0)) ” 
  &&  “ (problem_10_spec l out_l ) ”
  &&  ((( &( "best" ) )) # Int  |-> best_addr_v)
  **  ((( &( "i" ) )) # Int  |-> i_addr_v)
  **  ((( &( "out_len" ) )) # Int  |-> out_len_addr_v)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (out_len_addr_v + 1 ) (app (out_l) ((cons (0) (nil)))) )
.

Definition p010_make_palindrome_return_wit_1 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (best: Z) (out_len: Z) (n_addr_v: Z) (best_addr_v: Z) (out_len_addr_v: Z) (str: Z) (out: Z) ,
  “ (out_l_2 = (app (l) ((rev ((sublist (0) (best) (l))))))) ” 
  &&  “ ((Zlength (out_l_2)) = out_len) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < INT_MAX) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < (Zlength (out_l_2)))) -> ((Znth (t) (out_l_2) (0)) <> 0)) ” 
  &&  “ (problem_10_spec l out_l_2 ) ”
  &&  ((( &( "best" ) )) # Int  |-> best_addr_v)
  **  ((( &( "out_len" ) )) # Int  |-> out_len_addr_v)
  **  (CharArray.full str (n_addr_v + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (out_len_addr_v + 1 ) (app (out_l_2) ((cons (0) (nil)))) )
|--
  EX (out_l: (@list Z)) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (Zlength (out_l)))) -> ((Znth (k_2) (out_l) (0)) <> 0)) ” 
  &&  “ (problem_10_spec l out_l ) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out ((Zlength (out_l)) + 1 ) (app (out_l) ((cons (0) (nil)))) )
.

Definition p010_make_palindrome_partial_solve_wit_1_pure := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) ,
  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "n" ) )) # Int  |->_)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (len < INT_MAX) ”
.

Definition p010_make_palindrome_partial_solve_wit_1_aux := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) ,
  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p010_make_palindrome_partial_solve_wit_1 := p010_make_palindrome_partial_solve_wit_1_pure -> p010_make_palindrome_partial_solve_wit_1_aux.

Definition p010_make_palindrome_partial_solve_wit_2_pure := 
forall (str_pre: Z) (l: (@list Z)) (best: Z) (n: Z) (i: Z) ,
  “ (best = n) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (best = n) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l ))) ”
  &&  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (n < INT_MAX) ”
.

Definition p010_make_palindrome_partial_solve_wit_2_aux := 
forall (str_pre: Z) (l: (@list Z)) (best: Z) (n: Z) (i: Z) ,
  “ (best = n) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (best = n) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l ))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ (best = n) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (best = n) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l ))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p010_make_palindrome_partial_solve_wit_2 := p010_make_palindrome_partial_solve_wit_2_pure -> p010_make_palindrome_partial_solve_wit_2_aux.

Definition p010_make_palindrome_partial_solve_wit_3_pure := 
forall (str_pre: Z) (l: (@list Z)) (best: Z) (n: Z) (i: Z) ,
  “ (best = n) ” 
  &&  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (best = n) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l ))) ”
  &&  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "out_len" ) )) # Int  |-> (n + 0 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "best" ) )) # Int  |-> 0)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (((n + 0 ) + 1 ) > 0) ”
.

Definition p010_make_palindrome_partial_solve_wit_3_aux := 
forall (str_pre: Z) (l: (@list Z)) (best: Z) (n: Z) (i: Z) ,
  “ (best = n) ” 
  &&  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (best = n) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l ))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (((n + 0 ) + 1 ) > 0) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (best = n) ” 
  &&  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (best = n) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l ))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p010_make_palindrome_partial_solve_wit_3 := p010_make_palindrome_partial_solve_wit_3_pure -> p010_make_palindrome_partial_solve_wit_3_aux.

Definition p010_make_palindrome_partial_solve_wit_4_pure := 
forall (str_pre: Z) (l: (@list Z)) (best: Z) (n: Z) (i: Z) ,
  “ (best <> n) ” 
  &&  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best < i) ” 
  &&  “ (best < n) ” 
  &&  “ (pal_suffix best l ) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < best)) -> ~((pal_suffix t l ))) ”
  &&  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "out_len" ) )) # Int  |-> (n + best ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (((n + best ) + 1 ) > 0) ”
.

Definition p010_make_palindrome_partial_solve_wit_4_aux := 
forall (str_pre: Z) (l: (@list Z)) (best: Z) (n: Z) (i: Z) ,
  “ (best <> n) ” 
  &&  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best < i) ” 
  &&  “ (best < n) ” 
  &&  “ (pal_suffix best l ) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < best)) -> ~((pal_suffix t l ))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (((n + best ) + 1 ) > 0) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (best <> n) ” 
  &&  “ (i >= n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best < i) ” 
  &&  “ (best < n) ” 
  &&  “ (pal_suffix best l ) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < best)) -> ~((pal_suffix t l ))) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p010_make_palindrome_partial_solve_wit_4 := p010_make_palindrome_partial_solve_wit_4_pure -> p010_make_palindrome_partial_solve_wit_4_aux.

Definition p010_make_palindrome_partial_solve_wit_5 := 
forall (str_pre: Z) (l: (@list Z)) (out: Z) (out_len: Z) (best: Z) (n: Z) (i: Z) ,
  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < (INT_MAX ÷ 2 )) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < INT_MAX) ” 
  &&  “ (out_len = (n + best )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (out <> 0) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out i (sublist (0) (i) (l)) )
  **  (CharArray.undef_seg out i (out_len + 1 ) )
|--
  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < (INT_MAX ÷ 2 )) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < INT_MAX) ” 
  &&  “ (out_len = (n + best )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (out <> 0) ”
  &&  (((str_pre + (i * sizeof(CHAR) ) )) # Char  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i str_pre i 0 (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out i (sublist (0) (i) (l)) )
  **  (CharArray.undef_seg out i (out_len + 1 ) )
.

Definition p010_make_palindrome_partial_solve_wit_6 := 
forall (str_pre: Z) (l: (@list Z)) (out: Z) (out_len: Z) (best: Z) (n: Z) (i: Z) ,
  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < (INT_MAX ÷ 2 )) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < INT_MAX) ” 
  &&  “ (out_len = (n + best )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (out <> 0) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out i (sublist (0) (i) (l)) )
  **  (CharArray.undef_seg out i (out_len + 1 ) )
|--
  “ (0 <= (n + 1 )) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n) ” 
  &&  “ (0 <= n) ” 
  &&  “ (n < (INT_MAX ÷ 2 )) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < INT_MAX) ” 
  &&  “ (out_len = (n + best )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (out <> 0) ”
  &&  (((out + (i * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out i i (out_len + 1 ) )
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out i (sublist (0) (i) (l)) )
.

Definition p010_make_palindrome_partial_solve_wit_7 := 
forall (str_pre: Z) (l: (@list Z)) (out: Z) (out_len: Z) (n: Z) (best: Z) (k: Z) ,
  “ (k < best) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= best) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < INT_MAX) ” 
  &&  “ (out_len = (n + best )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < n)) -> ((Znth (t) (l) (0)) <> 0)) ” 
  &&  “ (out <> 0) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (n + k ) (app (l) ((rev ((sublist (0) (k) (l)))))) )
  **  (CharArray.undef_seg out (n + k ) (out_len + 1 ) )
|--
  “ (0 <= (n + k )) ” 
  &&  “ (k < best) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= best) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < INT_MAX) ” 
  &&  “ (out_len = (n + best )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < n)) -> ((Znth (t) (l) (0)) <> 0)) ” 
  &&  “ (out <> 0) ”
  &&  (((str_pre + (((best - 1 ) - k ) * sizeof(CHAR) ) )) # Char  |-> (Znth ((best - 1 ) - k ) (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i str_pre ((best - 1 ) - k ) 0 (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (n + k ) (app (l) ((rev ((sublist (0) (k) (l)))))) )
  **  (CharArray.undef_seg out (n + k ) (out_len + 1 ) )
.

Definition p010_make_palindrome_partial_solve_wit_8 := 
forall (str_pre: Z) (l: (@list Z)) (out: Z) (out_len: Z) (n: Z) (best: Z) (k: Z) ,
  “ (0 <= (n + k )) ” 
  &&  “ (k < best) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= best) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < INT_MAX) ” 
  &&  “ (out_len = (n + best )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < n)) -> ((Znth (t) (l) (0)) <> 0)) ” 
  &&  “ (out <> 0) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (n + k ) (app (l) ((rev ((sublist (0) (k) (l)))))) )
  **  (CharArray.undef_seg out (n + k ) (out_len + 1 ) )
|--
  “ (0 <= (n + 1 )) ” 
  &&  “ (0 <= (n + k )) ” 
  &&  “ (k < best) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= best) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < INT_MAX) ” 
  &&  “ (out_len = (n + best )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < n)) -> ((Znth (t) (l) (0)) <> 0)) ” 
  &&  “ (out <> 0) ”
  &&  (((out + ((n + k ) * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out (n + k ) (n + k ) (out_len + 1 ) )
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (n + k ) (app (l) ((rev ((sublist (0) (k) (l)))))) )
.

Definition p010_make_palindrome_partial_solve_wit_9 := 
forall (str_pre: Z) (l: (@list Z)) (out: Z) (out_len: Z) (n: Z) (best: Z) (k: Z) ,
  “ (k >= best) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= best) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < INT_MAX) ” 
  &&  “ (out_len = (n + best )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < n)) -> ((Znth (t) (l) (0)) <> 0)) ” 
  &&  “ (out <> 0) ”
  &&  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (n + k ) (app (l) ((rev ((sublist (0) (k) (l)))))) )
  **  (CharArray.undef_seg out (n + k ) (out_len + 1 ) )
|--
  “ (0 <= (n + k )) ” 
  &&  “ (0 <= (n + 1 )) ” 
  &&  “ (k >= best) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= best) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= n) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len < INT_MAX) ” 
  &&  “ (out_len = (n + best )) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < n)) -> ((Znth (t) (l) (0)) <> 0)) ” 
  &&  “ (out <> 0) ”
  &&  (((out + (out_len * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out out_len (n + k ) (out_len + 1 ) )
  **  (CharArray.full str_pre (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (n + k ) (app (l) ((rev ((sublist (0) (k) (l)))))) )
.

Module Type VC_Correct.

Include char_array_Strategy_Correct.

Axiom proof_of_is_pal_suffix_safety_wit_1 : is_pal_suffix_safety_wit_1.
Axiom proof_of_is_pal_suffix_safety_wit_2 : is_pal_suffix_safety_wit_2.
Axiom proof_of_is_pal_suffix_safety_wit_3 : is_pal_suffix_safety_wit_3.
Axiom proof_of_is_pal_suffix_safety_wit_4 : is_pal_suffix_safety_wit_4.
Axiom proof_of_is_pal_suffix_safety_wit_5 : is_pal_suffix_safety_wit_5.
Axiom proof_of_is_pal_suffix_safety_wit_6 : is_pal_suffix_safety_wit_6.
Axiom proof_of_is_pal_suffix_safety_wit_7 : is_pal_suffix_safety_wit_7.
Axiom proof_of_is_pal_suffix_safety_wit_8 : is_pal_suffix_safety_wit_8.
Axiom proof_of_is_pal_suffix_safety_wit_9 : is_pal_suffix_safety_wit_9.
Axiom proof_of_is_pal_suffix_entail_wit_1 : is_pal_suffix_entail_wit_1.
Axiom proof_of_is_pal_suffix_entail_wit_2 : is_pal_suffix_entail_wit_2.
Axiom proof_of_is_pal_suffix_entail_wit_3 : is_pal_suffix_entail_wit_3.
Axiom proof_of_is_pal_suffix_entail_wit_4 : is_pal_suffix_entail_wit_4.
Axiom proof_of_is_pal_suffix_entail_wit_5 : is_pal_suffix_entail_wit_5.
Axiom proof_of_is_pal_suffix_return_wit_1 : is_pal_suffix_return_wit_1.
Axiom proof_of_is_pal_suffix_return_wit_2 : is_pal_suffix_return_wit_2.
Axiom proof_of_is_pal_suffix_return_wit_3 : is_pal_suffix_return_wit_3.
Axiom proof_of_is_pal_suffix_partial_solve_wit_1 : is_pal_suffix_partial_solve_wit_1.
Axiom proof_of_is_pal_suffix_partial_solve_wit_2 : is_pal_suffix_partial_solve_wit_2.
Axiom proof_of_p010_make_palindrome_safety_wit_1 : p010_make_palindrome_safety_wit_1.
Axiom proof_of_p010_make_palindrome_safety_wit_2 : p010_make_palindrome_safety_wit_2.
Axiom proof_of_p010_make_palindrome_safety_wit_3 : p010_make_palindrome_safety_wit_3.
Axiom proof_of_p010_make_palindrome_safety_wit_4 : p010_make_palindrome_safety_wit_4.
Axiom proof_of_p010_make_palindrome_safety_wit_5 : p010_make_palindrome_safety_wit_5.
Axiom proof_of_p010_make_palindrome_safety_wit_6 : p010_make_palindrome_safety_wit_6.
Axiom proof_of_p010_make_palindrome_safety_wit_7 : p010_make_palindrome_safety_wit_7.
Axiom proof_of_p010_make_palindrome_safety_wit_8 : p010_make_palindrome_safety_wit_8.
Axiom proof_of_p010_make_palindrome_safety_wit_9 : p010_make_palindrome_safety_wit_9.
Axiom proof_of_p010_make_palindrome_safety_wit_10 : p010_make_palindrome_safety_wit_10.
Axiom proof_of_p010_make_palindrome_safety_wit_11 : p010_make_palindrome_safety_wit_11.
Axiom proof_of_p010_make_palindrome_safety_wit_12 : p010_make_palindrome_safety_wit_12.
Axiom proof_of_p010_make_palindrome_safety_wit_13 : p010_make_palindrome_safety_wit_13.
Axiom proof_of_p010_make_palindrome_safety_wit_14 : p010_make_palindrome_safety_wit_14.
Axiom proof_of_p010_make_palindrome_safety_wit_15 : p010_make_palindrome_safety_wit_15.
Axiom proof_of_p010_make_palindrome_safety_wit_16 : p010_make_palindrome_safety_wit_16.
Axiom proof_of_p010_make_palindrome_safety_wit_17 : p010_make_palindrome_safety_wit_17.
Axiom proof_of_p010_make_palindrome_safety_wit_18 : p010_make_palindrome_safety_wit_18.
Axiom proof_of_p010_make_palindrome_safety_wit_19 : p010_make_palindrome_safety_wit_19.
Axiom proof_of_p010_make_palindrome_safety_wit_20 : p010_make_palindrome_safety_wit_20.
Axiom proof_of_p010_make_palindrome_safety_wit_21 : p010_make_palindrome_safety_wit_21.
Axiom proof_of_p010_make_palindrome_safety_wit_22 : p010_make_palindrome_safety_wit_22.
Axiom proof_of_p010_make_palindrome_safety_wit_23 : p010_make_palindrome_safety_wit_23.
Axiom proof_of_p010_make_palindrome_safety_wit_24 : p010_make_palindrome_safety_wit_24.
Axiom proof_of_p010_make_palindrome_safety_wit_25 : p010_make_palindrome_safety_wit_25.
Axiom proof_of_p010_make_palindrome_safety_wit_26 : p010_make_palindrome_safety_wit_26.
Axiom proof_of_p010_make_palindrome_safety_wit_27 : p010_make_palindrome_safety_wit_27.
Axiom proof_of_p010_make_palindrome_safety_wit_28 : p010_make_palindrome_safety_wit_28.
Axiom proof_of_p010_make_palindrome_safety_wit_29 : p010_make_palindrome_safety_wit_29.
Axiom proof_of_p010_make_palindrome_entail_wit_1 : p010_make_palindrome_entail_wit_1.
Axiom proof_of_p010_make_palindrome_entail_wit_2_1 : p010_make_palindrome_entail_wit_2_1.
Axiom proof_of_p010_make_palindrome_entail_wit_2_2 : p010_make_palindrome_entail_wit_2_2.
Axiom proof_of_p010_make_palindrome_entail_wit_2_3 : p010_make_palindrome_entail_wit_2_3.
Axiom proof_of_p010_make_palindrome_entail_wit_3_1 : p010_make_palindrome_entail_wit_3_1.
Axiom proof_of_p010_make_palindrome_entail_wit_3_2 : p010_make_palindrome_entail_wit_3_2.
Axiom proof_of_p010_make_palindrome_entail_wit_4 : p010_make_palindrome_entail_wit_4.
Axiom proof_of_p010_make_palindrome_entail_wit_5 : p010_make_palindrome_entail_wit_5.
Axiom proof_of_p010_make_palindrome_entail_wit_6 : p010_make_palindrome_entail_wit_6.
Axiom proof_of_p010_make_palindrome_entail_wit_7 : p010_make_palindrome_entail_wit_7.
Axiom proof_of_p010_make_palindrome_return_wit_1 : p010_make_palindrome_return_wit_1.
Axiom proof_of_p010_make_palindrome_partial_solve_wit_1_pure : p010_make_palindrome_partial_solve_wit_1_pure.
Axiom proof_of_p010_make_palindrome_partial_solve_wit_1 : p010_make_palindrome_partial_solve_wit_1.
Axiom proof_of_p010_make_palindrome_partial_solve_wit_2_pure : p010_make_palindrome_partial_solve_wit_2_pure.
Axiom proof_of_p010_make_palindrome_partial_solve_wit_2 : p010_make_palindrome_partial_solve_wit_2.
Axiom proof_of_p010_make_palindrome_partial_solve_wit_3_pure : p010_make_palindrome_partial_solve_wit_3_pure.
Axiom proof_of_p010_make_palindrome_partial_solve_wit_3 : p010_make_palindrome_partial_solve_wit_3.
Axiom proof_of_p010_make_palindrome_partial_solve_wit_4_pure : p010_make_palindrome_partial_solve_wit_4_pure.
Axiom proof_of_p010_make_palindrome_partial_solve_wit_4 : p010_make_palindrome_partial_solve_wit_4.
Axiom proof_of_p010_make_palindrome_partial_solve_wit_5 : p010_make_palindrome_partial_solve_wit_5.
Axiom proof_of_p010_make_palindrome_partial_solve_wit_6 : p010_make_palindrome_partial_solve_wit_6.
Axiom proof_of_p010_make_palindrome_partial_solve_wit_7 : p010_make_palindrome_partial_solve_wit_7.
Axiom proof_of_p010_make_palindrome_partial_solve_wit_8 : p010_make_palindrome_partial_solve_wit_8.
Axiom proof_of_p010_make_palindrome_partial_solve_wit_9 : p010_make_palindrome_partial_solve_wit_9.

End VC_Correct.
