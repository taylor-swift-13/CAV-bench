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
Require Import p010_make_palindrome.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.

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
forall (n_pre: Z) (start_pre: Z) (s_pre: Z) (l: (@list Z)) ,
  “ (start_pre = n_pre) ” 
  &&  “ (0 <= start_pre) ” 
  &&  “ (start_pre <= n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n_pre) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "j" ) )) # Int  |-> (n_pre - 1 ))
  **  ((( &( "i" ) )) # Int  |-> start_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "start" ) )) # Int  |-> start_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  (CharArray.full s_pre (n_pre + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition is_pal_suffix_safety_wit_4 := 
forall (l: (@list Z)) (i: Z) (j: Z) (start: Z) (n: Z) (s: Z) (s_addr_v: Z) ,
  “ (i < j) ” 
  &&  “ ((i + j ) = ((start + n ) - 1 )) ” 
  &&  “ ((Znth (i) (l) (0)) <> (Znth (j) (l) (0))) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (CharArray.full s (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "s" ) )) # Ptr  |-> s_addr_v)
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
  &&  “ (start <= i) ” 
  &&  “ (i <= (j + 1 )) ” 
  &&  “ (j < n) ” 
  &&  “ ((i + j ) = ((start + n ) - 1 )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (i - start ))) -> ((Znth ((start + k )) (l) (0)) = (Znth (((n - 1 ) - k )) (l) (0)))) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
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
  &&  “ (start <= i) ” 
  &&  “ (i <= (j + 1 )) ” 
  &&  “ (j < n) ” 
  &&  “ ((i + j ) = ((start + n ) - 1 )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (i - start ))) -> ((Znth ((start + k )) (l) (0)) = (Znth (((n - 1 ) - k )) (l) (0)))) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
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
  &&  “ (start <= i) ” 
  &&  “ (i <= (j + 1 )) ” 
  &&  “ (j < n) ” 
  &&  “ ((i + j ) = ((start + n ) - 1 )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (i - start ))) -> ((Znth ((start + k )) (l) (0)) = (Znth (((n - 1 ) - k )) (l) (0)))) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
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
  &&  “ (start <= i) ” 
  &&  “ (i <= (j + 1 )) ” 
  &&  “ (j < n) ” 
  &&  “ ((i + j ) = ((start + n ) - 1 )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (i - start ))) -> ((Znth ((start + k )) (l) (0)) = (Znth (((n - 1 ) - k )) (l) (0)))) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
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
forall (l: (@list Z)) (s: Z) (j: Z) (i: Z) (n: Z) (start: Z) ,
  “ (i >= j) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= n) ” 
  &&  “ (start <= i) ” 
  &&  “ (i <= (j + 1 )) ” 
  &&  “ (j < n) ” 
  &&  “ ((i + j ) = ((start + n ) - 1 )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (i - start ))) -> ((Znth ((start + k )) (l) (0)) = (Znth (((n - 1 ) - k )) (l) (0)))) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (CharArray.full s (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition is_pal_suffix_entail_wit_1 := 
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
  &&  “ (start_pre <= start_pre) ” 
  &&  “ (start_pre <= ((n_pre - 1 ) + 1 )) ” 
  &&  “ ((n_pre - 1 ) < n_pre) ” 
  &&  “ ((start_pre + (n_pre - 1 ) ) = ((start_pre + n_pre ) - 1 )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (start_pre - start_pre ))) -> ((Znth ((start_pre + k )) (l) (0)) = (Znth (((n_pre - 1 ) - k )) (l) (0)))) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n_pre)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full s_pre (n_pre + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition is_pal_suffix_entail_wit_2 := 
forall (l: (@list Z)) (s: Z) (j: Z) (i: Z) (n: Z) (start: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> (Znth j (app (l) ((cons (0) (nil)))) 0)) ” 
  &&  “ (i < j) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= n) ” 
  &&  “ (start <= i) ” 
  &&  “ (i <= (j + 1 )) ” 
  &&  “ (j < n) ” 
  &&  “ ((i + j ) = ((start + n ) - 1 )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (i - start ))) -> ((Znth ((start + k )) (l) (0)) = (Znth (((n - 1 ) - k )) (l) (0)))) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full s (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  EX (s_addr_v: Z) ,
  “ (i < j) ” 
  &&  “ ((i + j ) = ((start + n ) - 1 )) ” 
  &&  “ ((Znth (i) (l) (0)) <> (Znth (j) (l) (0))) ”
  &&  (CharArray.full s (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "s" ) )) # Ptr  |-> s_addr_v)
.

Definition is_pal_suffix_entail_wit_3 := 
forall (l: (@list Z)) (s: Z) (j: Z) (i: Z) (n: Z) (start: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = (Znth j (app (l) ((cons (0) (nil)))) 0)) ” 
  &&  “ (i < j) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= n) ” 
  &&  “ (start <= i) ” 
  &&  “ (i <= (j + 1 )) ” 
  &&  “ (j < n) ” 
  &&  “ ((i + j ) = ((start + n ) - 1 )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (i - start ))) -> ((Znth ((start + k )) (l) (0)) = (Znth (((n - 1 ) - k )) (l) (0)))) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full s (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= start) ” 
  &&  “ (start <= n) ” 
  &&  “ (start <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= ((j - 1 ) + 1 )) ” 
  &&  “ ((j - 1 ) < n) ” 
  &&  “ (((i + 1 ) + (j - 1 ) ) = ((start + n ) - 1 )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < ((i + 1 ) - start ))) -> ((Znth ((start + k )) (l) (0)) = (Znth (((n - 1 ) - k )) (l) (0)))) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full s (n + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition is_pal_suffix_return_wit_1 := 
forall (n_pre: Z) (start_pre: Z) (s_pre: Z) (l: (@list Z)) (s: Z) (j: Z) (i: Z) (n: Z) (start: Z) ,
  “ (i >= j) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= n) ” 
  &&  “ (start <= i) ” 
  &&  “ (i <= (j + 1 )) ” 
  &&  “ (j < n) ” 
  &&  “ ((i + j ) = ((start + n ) - 1 )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i - start ))) -> ((Znth ((start + k_2 )) (l) (0)) = (Znth (((n - 1 ) - k_2 )) (l) (0)))) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n)) -> ((Znth (k_3) (l) (0)) <> 0)) ”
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
forall (n_pre: Z) (start_pre: Z) (s_pre: Z) (l: (@list Z)) (i: Z) (j: Z) (start: Z) (n: Z) (s: Z) (s_addr_v: Z) ,
  “ (i < j) ” 
  &&  “ ((i + j ) = ((start + n ) - 1 )) ” 
  &&  “ ((Znth (i) (l) (0)) <> (Znth (j) (l) (0))) ”
  &&  (CharArray.full s (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "s" ) )) # Ptr  |-> s_addr_v)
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
forall (n_pre: Z) (start_pre: Z) (s_pre: Z) (l: (@list Z)) ,
  “ (start_pre = n_pre) ” 
  &&  “ (0 <= start_pre) ” 
  &&  “ (start_pre <= n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n_pre) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n_pre)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full s_pre (n_pre + 1 ) (app (l) ((cons (0) (nil)))) )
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
  &&  “ (start <= i) ” 
  &&  “ (i <= (j + 1 )) ” 
  &&  “ (j < n) ” 
  &&  “ ((i + j ) = ((start + n ) - 1 )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (i - start ))) -> ((Znth ((start + k )) (l) (0)) = (Znth (((n - 1 ) - k )) (l) (0)))) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full s (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (i < j) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= n) ” 
  &&  “ (start <= i) ” 
  &&  “ (i <= (j + 1 )) ” 
  &&  “ (j < n) ” 
  &&  “ ((i + j ) = ((start + n ) - 1 )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (i - start ))) -> ((Znth ((start + k )) (l) (0)) = (Znth (((n - 1 ) - k )) (l) (0)))) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (((s + (i * sizeof(CHAR) ) )) # Char  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i s i 0 (n + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition is_pal_suffix_partial_solve_wit_2 := 
forall (l: (@list Z)) (s: Z) (j: Z) (i: Z) (n: Z) (start: Z) ,
  “ (i < j) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= n) ” 
  &&  “ (start <= i) ” 
  &&  “ (i <= (j + 1 )) ” 
  &&  “ (j < n) ” 
  &&  “ ((i + j ) = ((start + n ) - 1 )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (i - start ))) -> ((Znth ((start + k )) (l) (0)) = (Znth (((n - 1 ) - k )) (l) (0)))) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full s (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (i < j) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= n) ” 
  &&  “ (start <= i) ” 
  &&  “ (i <= (j + 1 )) ” 
  &&  “ (j < n) ” 
  &&  “ ((i + j ) = ((start + n ) - 1 )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < (i - start ))) -> ((Znth ((start + k )) (l) (0)) = (Znth (((n - 1 ) - k )) (l) (0)))) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (((s + (j * sizeof(CHAR) ) )) # Char  |-> (Znth j (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i s j 0 (n + 1 ) (app (l) ((cons (0) (nil)))) )
.

(*----- Function p010_make_palindrome -----*)

Definition p010_make_palindrome_safety_wit_1 := 
forall (len: Z) (l: (@list Z)) (str: Z) ,
  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |-> len)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "str" ) )) # Ptr  |-> str)
  **  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p010_make_palindrome_safety_wit_2 := 
forall (len: Z) (l: (@list Z)) (str: Z) (best: Z) (i: Z) (retval: Z) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (retval = 0) ” 
  &&  “ ~((pal_suffix i l )) ” 
  &&  “ (best = len) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (search_inv best i len l ) ”
  &&  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "ok" ) )) # Int  |-> retval)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "str" ) )) # Ptr  |-> str)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p010_make_palindrome_safety_wit_3 := 
forall (len: Z) (l: (@list Z)) (str: Z) (best: Z) (i: Z) (retval: Z) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (retval = 1) ” 
  &&  “ (pal_suffix i l ) ” 
  &&  “ (best = len) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (search_inv best i len l ) ”
  &&  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "ok" ) )) # Int  |-> retval)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "str" ) )) # Ptr  |-> str)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p010_make_palindrome_safety_wit_4 := 
forall (len: Z) (l: (@list Z)) (str: Z) (best: Z) (i: Z) (retval: Z) ,
  “ (retval = 1) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (retval = 0) ” 
  &&  “ ~((pal_suffix i l )) ” 
  &&  “ (best = len) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (search_inv best i len l ) ”
  &&  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "ok" ) )) # Int  |-> retval)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "str" ) )) # Ptr  |-> str)
|--
  “ False ”
.

Definition p010_make_palindrome_safety_wit_5 := 
forall (len: Z) (l: (@list Z)) (str: Z) (best: Z) (i: Z) (retval: Z) ,
  “ (retval <> 1) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (retval = 1) ” 
  &&  “ (pal_suffix i l ) ” 
  &&  “ (best = len) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (search_inv best i len l ) ”
  &&  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "ok" ) )) # Int  |-> retval)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "str" ) )) # Ptr  |-> str)
|--
  “ False ”
.

Definition p010_make_palindrome_safety_wit_6 := 
forall (len: Z) (l: (@list Z)) (str: Z) (best: Z) (i: Z) ,
  “ (best <> len) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (search_inv best i len l ) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "str" ) )) # Ptr  |-> str)
  **  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p010_make_palindrome_safety_wit_7 := 
forall (len: Z) (l: (@list Z)) (str: Z) (best: Z) (i: Z) (retval: Z) ,
  “ (retval <> 1) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (retval = 0) ” 
  &&  “ ~((pal_suffix i l )) ” 
  &&  “ (best = len) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (search_inv best i len l ) ”
  &&  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "str" ) )) # Ptr  |-> str)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p010_make_palindrome_safety_wit_8 := 
forall (len: Z) (l: (@list Z)) (str: Z) (best: Z) (i: Z) (retval: Z) ,
  “ (retval = 1) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (retval = 1) ” 
  &&  “ (pal_suffix i l ) ” 
  &&  “ (best = len) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (search_inv best i len l ) ”
  &&  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "best" ) )) # Int  |-> i)
  **  ((( &( "str" ) )) # Ptr  |-> str)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p010_make_palindrome_safety_wit_9 := 
forall (len: Z) (l: (@list Z)) (str: Z) (best: Z) (i: Z) ,
  “ (best = len) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (search_inv best i len l ) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "str" ) )) # Ptr  |-> str)
  **  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p010_make_palindrome_safety_wit_10 := 
forall (len: Z) (l: (@list Z)) (str: Z) (best: Z) (i: Z) ,
  “ (best <> len) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (search_inv best i len l ) ”
  &&  ((( &( "out_len" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "str" ) )) # Ptr  |-> str)
  **  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ ((len + best ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (len + best )) ”
.

Definition p010_make_palindrome_safety_wit_11 := 
forall (len: Z) (l: (@list Z)) (str: Z) (best: Z) (i: Z) ,
  “ (best = len) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (search_inv best i len l ) ”
  &&  ((( &( "out_len" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "best" ) )) # Int  |-> 0)
  **  ((( &( "str" ) )) # Ptr  |-> str)
  **  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ ((len + 0 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (len + 0 )) ”
.

Definition p010_make_palindrome_safety_wit_12 := 
forall (len: Z) (l: (@list Z)) (str: Z) (best: Z) (i: Z) ,
  “ (best = len) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (search_inv best i len l ) ”
  &&  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "out_len" ) )) # Int  |-> (len + 0 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "best" ) )) # Int  |-> 0)
  **  ((( &( "str" ) )) # Ptr  |-> str)
  **  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (((len + 0 ) + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((len + 0 ) + 1 )) ”
.

Definition p010_make_palindrome_safety_wit_13 := 
forall (len: Z) (l: (@list Z)) (str: Z) (best: Z) (i: Z) ,
  “ (best = len) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (search_inv best i len l ) ”
  &&  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "out_len" ) )) # Int  |-> (len + 0 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "best" ) )) # Int  |-> 0)
  **  ((( &( "str" ) )) # Ptr  |-> str)
  **  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p010_make_palindrome_safety_wit_14 := 
forall (len: Z) (l: (@list Z)) (str: Z) (best: Z) (i: Z) ,
  “ (best <> len) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (search_inv best i len l ) ”
  &&  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "out_len" ) )) # Int  |-> (len + best ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "str" ) )) # Ptr  |-> str)
  **  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (((len + best ) + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((len + best ) + 1 )) ”
.

Definition p010_make_palindrome_safety_wit_15 := 
forall (len: Z) (l: (@list Z)) (str: Z) (best: Z) (i: Z) ,
  “ (best <> len) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (search_inv best i len l ) ”
  &&  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "out_len" ) )) # Int  |-> (len + best ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "str" ) )) # Ptr  |-> str)
  **  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p010_make_palindrome_safety_wit_16 := 
forall (len: Z) (l: (@list Z)) (str: Z) (best: Z) (i: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (best <> len) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (search_inv best i len l ) ”
  &&  (CharArray.undef_full retval ((len + best ) + 1 ) )
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "out_len" ) )) # Int  |-> (len + best ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "str" ) )) # Ptr  |-> str)
  **  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p010_make_palindrome_safety_wit_17 := 
forall (len: Z) (l: (@list Z)) (str: Z) (best: Z) (i: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (best = len) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (search_inv best i len l ) ”
  &&  (CharArray.undef_full retval ((len + 0 ) + 1 ) )
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "out_len" ) )) # Int  |-> (len + 0 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "best" ) )) # Int  |-> 0)
  **  ((( &( "str" ) )) # Ptr  |-> str)
  **  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p010_make_palindrome_safety_wit_18 := 
forall (len: Z) (l: (@list Z)) (out: Z) (str: Z) (out_len: Z) (best: Z) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (out_len = (len + best )) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ ((Zlength ((sublist (0) (i) (l)))) = i) ”
  &&  (CharArray.full out (i + 1 ) (app ((sublist (0) (i) (l))) ((cons ((Znth i (app (l) ((cons (0) (nil)))) 0)) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (out_len + 1 ) )
  **  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "str" ) )) # Ptr  |-> str)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p010_make_palindrome_safety_wit_19 := 
forall (l: (@list Z)) (n: Z) (str: Z) (out: Z) (out_len: Z) ,
  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "str" ) )) # Ptr  |-> str)
  **  (CharArray.full str (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out n l )
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  (CharArray.undef_seg out n (out_len + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p010_make_palindrome_safety_wit_20 := 
forall (len: Z) (l: (@list Z)) (out: Z) (str: Z) (out_len: Z) (best: Z) (k: Z) ,
  “ (k < best) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= best) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (out_len = (len + best )) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (x: Z) , (((0 <= x) /\ (x < len)) -> ((Znth (x) (l) (0)) <> 0)) ” 
  &&  “ ((Zlength ((app (l) ((rev ((sublist ((best - k )) (best) (l)))))))) = (len + k )) ”
  &&  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "str" ) )) # Ptr  |-> str)
  **  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (len + k ) (app (l) ((rev ((sublist ((best - k )) (best) (l)))))) )
  **  (CharArray.undef_seg out (len + k ) (out_len + 1 ) )
|--
  “ ((len + k ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (len + k )) ”
.

Definition p010_make_palindrome_safety_wit_21 := 
forall (len: Z) (l: (@list Z)) (out: Z) (str: Z) (out_len: Z) (best: Z) (k: Z) ,
  “ (k < best) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= best) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (out_len = (len + best )) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (x: Z) , (((0 <= x) /\ (x < len)) -> ((Znth (x) (l) (0)) <> 0)) ” 
  &&  “ ((Zlength ((app (l) ((rev ((sublist ((best - k )) (best) (l)))))))) = (len + k )) ”
  &&  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "str" ) )) # Ptr  |-> str)
  **  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (len + k ) (app (l) ((rev ((sublist ((best - k )) (best) (l)))))) )
  **  (CharArray.undef_seg out (len + k ) (out_len + 1 ) )
|--
  “ (((best - 1 ) - k ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((best - 1 ) - k )) ”
.

Definition p010_make_palindrome_safety_wit_22 := 
forall (len: Z) (l: (@list Z)) (out: Z) (str: Z) (out_len: Z) (best: Z) (k: Z) ,
  “ (k < best) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= best) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (out_len = (len + best )) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (x: Z) , (((0 <= x) /\ (x < len)) -> ((Znth (x) (l) (0)) <> 0)) ” 
  &&  “ ((Zlength ((app (l) ((rev ((sublist ((best - k )) (best) (l)))))))) = (len + k )) ”
  &&  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "str" ) )) # Ptr  |-> str)
  **  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (len + k ) (app (l) ((rev ((sublist ((best - k )) (best) (l)))))) )
  **  (CharArray.undef_seg out (len + k ) (out_len + 1 ) )
|--
  “ ((best - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (best - 1 )) ”
.

Definition p010_make_palindrome_safety_wit_23 := 
forall (len: Z) (l: (@list Z)) (out: Z) (str: Z) (out_len: Z) (best: Z) (k: Z) ,
  “ (k < best) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= best) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (out_len = (len + best )) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (x: Z) , (((0 <= x) /\ (x < len)) -> ((Znth (x) (l) (0)) <> 0)) ” 
  &&  “ ((Zlength ((app (l) ((rev ((sublist ((best - k )) (best) (l)))))))) = (len + k )) ”
  &&  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "str" ) )) # Ptr  |-> str)
  **  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (len + k ) (app (l) ((rev ((sublist ((best - k )) (best) (l)))))) )
  **  (CharArray.undef_seg out (len + k ) (out_len + 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p010_make_palindrome_safety_wit_24 := 
forall (len: Z) (l: (@list Z)) (out: Z) (str: Z) (out_len: Z) (best: Z) (k: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (0 <= (len + k )) ” 
  &&  “ (k < best) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= best) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (out_len = (len + best )) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (x: Z) , (((0 <= x) /\ (x < len)) -> ((Znth (x) (l) (0)) <> 0)) ” 
  &&  “ ((Zlength ((app (l) ((rev ((sublist ((best - k )) (best) (l)))))))) = (len + k )) ”
  &&  (CharArray.full out ((len + k ) + 1 ) (app ((app (l) ((rev ((sublist ((best - k )) (best) (l))))))) ((cons ((Znth ((best - 1 ) - k ) (app (l) ((cons (0) (nil)))) 0)) (nil)))) )
  **  (CharArray.undef_seg out ((len + k ) + 1 ) (out_len + 1 ) )
  **  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "str" ) )) # Ptr  |-> str)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition p010_make_palindrome_entail_wit_1 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) ,
  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
|--
  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ”
  &&  ((( &( "n" ) )) # Int  |-> len)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p010_make_palindrome_entail_wit_2 := 
forall (len: Z) (l: (@list Z)) (str: Z) ,
  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ”
  &&  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (search_inv len 0 len l ) ”
  &&  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p010_make_palindrome_entail_wit_3_1 := 
forall (len: Z) (l: (@list Z)) (str: Z) (best: Z) (i: Z) (retval: Z) ,
  “ (retval = 1) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (retval = 1) ” 
  &&  “ (pal_suffix i l ) ” 
  &&  “ (best = len) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (search_inv best i len l ) ”
  &&  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (search_inv i (i + 1 ) len l ) ”
  &&  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p010_make_palindrome_entail_wit_3_2 := 
forall (len: Z) (l: (@list Z)) (str: Z) (best: Z) (i: Z) (retval: Z) ,
  “ (retval <> 1) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (retval = 0) ” 
  &&  “ ~((pal_suffix i l )) ” 
  &&  “ (best = len) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (search_inv best i len l ) ”
  &&  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (search_inv best (i + 1 ) len l ) ”
  &&  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p010_make_palindrome_entail_wit_3_3 := 
forall (len: Z) (l: (@list Z)) (str: Z) (best: Z) (i: Z) ,
  “ (best <> len) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (search_inv best i len l ) ”
  &&  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (search_inv best (i + 1 ) len l ) ”
  &&  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p010_make_palindrome_entail_wit_4_1 := 
forall (len: Z) (l: (@list Z)) (str: Z) (best: Z) (i: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (best = len) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (search_inv best i len l ) ”
  &&  (CharArray.undef_full retval ((len + 0 ) + 1 ) )
  **  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((len + 0 ) = (len + 0 )) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ ((Zlength ((sublist (0) (0) (l)))) = 0) ”
  &&  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full retval 0 (sublist (0) (0) (l)) )
  **  (CharArray.undef_seg retval 0 ((len + 0 ) + 1 ) )
.

Definition p010_make_palindrome_entail_wit_4_2 := 
forall (len: Z) (l: (@list Z)) (str: Z) (best: Z) (i: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (best <> len) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (search_inv best i len l ) ”
  &&  (CharArray.undef_full retval ((len + best ) + 1 ) )
  **  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ ((len + best ) = (len + best )) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ ((Zlength ((sublist (0) (0) (l)))) = 0) ”
  &&  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full retval 0 (sublist (0) (0) (l)) )
  **  (CharArray.undef_seg retval 0 ((len + best ) + 1 ) )
.

Definition p010_make_palindrome_entail_wit_5 := 
forall (len: Z) (l: (@list Z)) (out: Z) (str: Z) (out_len: Z) (best: Z) (i: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (out_len = (len + best )) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ ((Zlength ((sublist (0) (i) (l)))) = i) ”
  &&  (CharArray.full out (i + 1 ) (app ((sublist (0) (i) (l))) ((cons ((Znth i (app (l) ((cons (0) (nil)))) 0)) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (out_len + 1 ) )
  **  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (out_len = (len + best )) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ ((Zlength ((sublist (0) ((i + 1 )) (l)))) = (i + 1 )) ”
  &&  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (i + 1 ) (sublist (0) ((i + 1 )) (l)) )
  **  (CharArray.undef_seg out (i + 1 ) (out_len + 1 ) )
.

Definition p010_make_palindrome_entail_wit_6 := 
forall (len: Z) (l: (@list Z)) (out: Z) (str: Z) (out_len: Z) (best: Z) (i: Z) ,
  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (out_len = (len + best )) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ ((Zlength ((sublist (0) (i) (l)))) = i) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out i (sublist (0) (i) (l)) )
  **  (CharArray.undef_seg out i (out_len + 1 ) )
|--
  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out len l )
  **  (CharArray.undef_seg out len (out_len + 1 ) )
.

Definition p010_make_palindrome_entail_wit_7 := 
forall (len: Z) (l: (@list Z)) (n: Z) (str: Z) (out: Z) (out_len: Z) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  (CharArray.full str (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out n l )
  **  (CharArray.undef_seg out n (out_len + 1 ) )
|--
  EX (best: Z) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= best) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (out_len = (len + best )) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (x: Z) , (((0 <= x) /\ (x < len)) -> ((Znth (x) (l) (0)) <> 0)) ” 
  &&  “ ((Zlength ((app (l) ((rev ((sublist ((best - 0 )) (best) (l)))))))) = (len + 0 )) ”
  &&  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (len + 0 ) (app (l) ((rev ((sublist ((best - 0 )) (best) (l)))))) )
  **  (CharArray.undef_seg out (len + 0 ) (out_len + 1 ) )
.

Definition p010_make_palindrome_entail_wit_8 := 
forall (len: Z) (l: (@list Z)) (out: Z) (str: Z) (out_len: Z) (best: Z) (k: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (0 <= (len + k )) ” 
  &&  “ (k < best) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= best) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (out_len = (len + best )) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (x: Z) , (((0 <= x) /\ (x < len)) -> ((Znth (x) (l) (0)) <> 0)) ” 
  &&  “ ((Zlength ((app (l) ((rev ((sublist ((best - k )) (best) (l)))))))) = (len + k )) ”
  &&  (CharArray.full out ((len + k ) + 1 ) (app ((app (l) ((rev ((sublist ((best - k )) (best) (l))))))) ((cons ((Znth ((best - 1 ) - k ) (app (l) ((cons (0) (nil)))) 0)) (nil)))) )
  **  (CharArray.undef_seg out ((len + k ) + 1 ) (out_len + 1 ) )
  **  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= best) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (out_len = (len + best )) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (x: Z) , (((0 <= x) /\ (x < len)) -> ((Znth (x) (l) (0)) <> 0)) ” 
  &&  “ ((Zlength ((app (l) ((rev ((sublist ((best - (k + 1 ) )) (best) (l)))))))) = (len + (k + 1 ) )) ”
  &&  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (len + (k + 1 ) ) (app (l) ((rev ((sublist ((best - (k + 1 ) )) (best) (l)))))) )
  **  (CharArray.undef_seg out (len + (k + 1 ) ) (out_len + 1 ) )
.

Definition p010_make_palindrome_entail_wit_9 := 
forall (len: Z) (l: (@list Z)) (out: Z) (str: Z) (out_len: Z) (best: Z) (k: Z) ,
  “ (k >= best) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= best) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (out_len = (len + best )) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (x: Z) , (((0 <= x) /\ (x < len)) -> ((Znth (x) (l) (0)) <> 0)) ” 
  &&  “ ((Zlength ((app (l) ((rev ((sublist ((best - k )) (best) (l)))))))) = (len + k )) ”
  &&  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (len + k ) (app (l) ((rev ((sublist ((best - k )) (best) (l)))))) )
  **  (CharArray.undef_seg out (len + k ) (out_len + 1 ) )
|--
  EX (out_addr_v: Z)  (out_len_addr_v: Z)  (i_addr_v: Z)  (best_addr_v: Z)  (n_addr_v: Z)  (out_l: (@list Z)) ,
  “ (out_l = (make_pal_output (best) (l))) ” 
  &&  “ (first_pal_suffix best l ) ” 
  &&  “ ((Zlength (out_l)) = out_len) ”
  &&  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (out_len + 1 ) (app (out_l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> n_addr_v)
  **  ((( &( "best" ) )) # Int  |-> best_addr_v)
  **  ((( &( "i" ) )) # Int  |-> i_addr_v)
  **  ((( &( "out_len" ) )) # Int  |-> out_len_addr_v)
  **  ((( &( "out" ) )) # Ptr  |-> out_addr_v)
.

Definition p010_make_palindrome_return_wit_1 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (best: Z) (out_len: Z) (n: Z) (str: Z) (out: Z) (n_addr_v: Z) (best_addr_v: Z) (out_len_addr_v: Z) (out_addr_v: Z) ,
  “ (out_l_2 = (make_pal_output (best) (l))) ” 
  &&  “ (first_pal_suffix best l ) ” 
  &&  “ ((Zlength (out_l_2)) = out_len) ”
  &&  (CharArray.full str (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (out_len + 1 ) (app (out_l_2) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> n_addr_v)
  **  ((( &( "best" ) )) # Int  |-> best_addr_v)
  **  ((( &( "out_len" ) )) # Int  |-> out_len_addr_v)
  **  ((( &( "out" ) )) # Ptr  |-> out_addr_v)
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
forall (len: Z) (l: (@list Z)) (str: Z) (best: Z) (i: Z) ,
  “ (best = len) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (search_inv best i len l ) ”
  &&  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "str" ) )) # Ptr  |-> str)
  **  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (len < INT_MAX) ”
.

Definition p010_make_palindrome_partial_solve_wit_2_aux := 
forall (len: Z) (l: (@list Z)) (str: Z) (best: Z) (i: Z) ,
  “ (best = len) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (search_inv best i len l ) ”
  &&  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (best = len) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (search_inv best i len l ) ”
  &&  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p010_make_palindrome_partial_solve_wit_2 := p010_make_palindrome_partial_solve_wit_2_pure -> p010_make_palindrome_partial_solve_wit_2_aux.

Definition p010_make_palindrome_partial_solve_wit_3_pure := 
forall (len: Z) (l: (@list Z)) (str: Z) (best: Z) (i: Z) ,
  “ (best = len) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (search_inv best i len l ) ”
  &&  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "out_len" ) )) # Int  |-> (len + 0 ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "best" ) )) # Int  |-> 0)
  **  ((( &( "str" ) )) # Ptr  |-> str)
  **  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (((len + 0 ) + 1 ) > 0) ”
.

Definition p010_make_palindrome_partial_solve_wit_3_aux := 
forall (len: Z) (l: (@list Z)) (str: Z) (best: Z) (i: Z) ,
  “ (best = len) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (search_inv best i len l ) ”
  &&  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (((len + 0 ) + 1 ) > 0) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (best = len) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (search_inv best i len l ) ”
  &&  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p010_make_palindrome_partial_solve_wit_3 := p010_make_palindrome_partial_solve_wit_3_pure -> p010_make_palindrome_partial_solve_wit_3_aux.

Definition p010_make_palindrome_partial_solve_wit_4_pure := 
forall (len: Z) (l: (@list Z)) (str: Z) (best: Z) (i: Z) ,
  “ (best <> len) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (search_inv best i len l ) ”
  &&  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "out_len" ) )) # Int  |-> (len + best ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "str" ) )) # Ptr  |-> str)
  **  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (((len + best ) + 1 ) > 0) ”
.

Definition p010_make_palindrome_partial_solve_wit_4_aux := 
forall (len: Z) (l: (@list Z)) (str: Z) (best: Z) (i: Z) ,
  “ (best <> len) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (search_inv best i len l ) ”
  &&  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (((len + best ) + 1 ) > 0) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (best <> len) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (search_inv best i len l ) ”
  &&  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p010_make_palindrome_partial_solve_wit_4 := p010_make_palindrome_partial_solve_wit_4_pure -> p010_make_palindrome_partial_solve_wit_4_aux.

Definition p010_make_palindrome_partial_solve_wit_5 := 
forall (len: Z) (l: (@list Z)) (out: Z) (str: Z) (out_len: Z) (best: Z) (i: Z) ,
  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (out_len = (len + best )) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ ((Zlength ((sublist (0) (i) (l)))) = i) ”
  &&  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out i (sublist (0) (i) (l)) )
  **  (CharArray.undef_seg out i (out_len + 1 ) )
|--
  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (out_len = (len + best )) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ ((Zlength ((sublist (0) (i) (l)))) = i) ”
  &&  (((str + (i * sizeof(CHAR) ) )) # Char  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i str i 0 (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out i (sublist (0) (i) (l)) )
  **  (CharArray.undef_seg out i (out_len + 1 ) )
.

Definition p010_make_palindrome_partial_solve_wit_6 := 
forall (len: Z) (l: (@list Z)) (out: Z) (str: Z) (out_len: Z) (best: Z) (i: Z) ,
  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (out_len = (len + best )) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ ((Zlength ((sublist (0) (i) (l)))) = i) ”
  &&  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out i (sublist (0) (i) (l)) )
  **  (CharArray.undef_seg out i (out_len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (out_len = (len + best )) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ ((Zlength ((sublist (0) (i) (l)))) = i) ”
  &&  (((out + (i * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out i i (out_len + 1 ) )
  **  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out i (sublist (0) (i) (l)) )
.

Definition p010_make_palindrome_partial_solve_wit_7 := 
forall (len: Z) (l: (@list Z)) (out: Z) (str: Z) (out_len: Z) (best: Z) (k: Z) ,
  “ (k < best) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= best) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (out_len = (len + best )) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (x: Z) , (((0 <= x) /\ (x < len)) -> ((Znth (x) (l) (0)) <> 0)) ” 
  &&  “ ((Zlength ((app (l) ((rev ((sublist ((best - k )) (best) (l)))))))) = (len + k )) ”
  &&  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (len + k ) (app (l) ((rev ((sublist ((best - k )) (best) (l)))))) )
  **  (CharArray.undef_seg out (len + k ) (out_len + 1 ) )
|--
  “ (0 <= (len + k )) ” 
  &&  “ (k < best) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= best) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (out_len = (len + best )) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (x: Z) , (((0 <= x) /\ (x < len)) -> ((Znth (x) (l) (0)) <> 0)) ” 
  &&  “ ((Zlength ((app (l) ((rev ((sublist ((best - k )) (best) (l)))))))) = (len + k )) ”
  &&  (((str + (((best - 1 ) - k ) * sizeof(CHAR) ) )) # Char  |-> (Znth ((best - 1 ) - k ) (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i str ((best - 1 ) - k ) 0 (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (len + k ) (app (l) ((rev ((sublist ((best - k )) (best) (l)))))) )
  **  (CharArray.undef_seg out (len + k ) (out_len + 1 ) )
.

Definition p010_make_palindrome_partial_solve_wit_8 := 
forall (len: Z) (l: (@list Z)) (out: Z) (str: Z) (out_len: Z) (best: Z) (k: Z) ,
  “ (0 <= (len + k )) ” 
  &&  “ (k < best) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= best) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (out_len = (len + best )) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (x: Z) , (((0 <= x) /\ (x < len)) -> ((Znth (x) (l) (0)) <> 0)) ” 
  &&  “ ((Zlength ((app (l) ((rev ((sublist ((best - k )) (best) (l)))))))) = (len + k )) ”
  &&  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (len + k ) (app (l) ((rev ((sublist ((best - k )) (best) (l)))))) )
  **  (CharArray.undef_seg out (len + k ) (out_len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (0 <= (len + k )) ” 
  &&  “ (k < best) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= best) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (out_len = (len + best )) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (x: Z) , (((0 <= x) /\ (x < len)) -> ((Znth (x) (l) (0)) <> 0)) ” 
  &&  “ ((Zlength ((app (l) ((rev ((sublist ((best - k )) (best) (l)))))))) = (len + k )) ”
  &&  (((out + ((len + k ) * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out (len + k ) (len + k ) (out_len + 1 ) )
  **  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (len + k ) (app (l) ((rev ((sublist ((best - k )) (best) (l)))))) )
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
Axiom proof_of_p010_make_palindrome_entail_wit_1 : p010_make_palindrome_entail_wit_1.
Axiom proof_of_p010_make_palindrome_entail_wit_2 : p010_make_palindrome_entail_wit_2.
Axiom proof_of_p010_make_palindrome_entail_wit_3_1 : p010_make_palindrome_entail_wit_3_1.
Axiom proof_of_p010_make_palindrome_entail_wit_3_2 : p010_make_palindrome_entail_wit_3_2.
Axiom proof_of_p010_make_palindrome_entail_wit_3_3 : p010_make_palindrome_entail_wit_3_3.
Axiom proof_of_p010_make_palindrome_entail_wit_4_1 : p010_make_palindrome_entail_wit_4_1.
Axiom proof_of_p010_make_palindrome_entail_wit_4_2 : p010_make_palindrome_entail_wit_4_2.
Axiom proof_of_p010_make_palindrome_entail_wit_5 : p010_make_palindrome_entail_wit_5.
Axiom proof_of_p010_make_palindrome_entail_wit_6 : p010_make_palindrome_entail_wit_6.
Axiom proof_of_p010_make_palindrome_entail_wit_7 : p010_make_palindrome_entail_wit_7.
Axiom proof_of_p010_make_palindrome_entail_wit_8 : p010_make_palindrome_entail_wit_8.
Axiom proof_of_p010_make_palindrome_entail_wit_9 : p010_make_palindrome_entail_wit_9.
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

End VC_Correct.
