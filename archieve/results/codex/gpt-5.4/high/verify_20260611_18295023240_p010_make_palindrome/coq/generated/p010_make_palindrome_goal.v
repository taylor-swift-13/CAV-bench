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
forall (n_pre: Z) (start_pre: Z) (s_pre: Z) (l: (@list Z)) (s_addr_v: Z) (start_addr_v: Z) (n_addr_v: Z) (i_addr_v: Z) (j_addr_v: Z) ,
  “ (0 <= start_pre) ” 
  &&  “ (start_pre <= n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n_pre) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (pal_suffix start_pre l ) ”
  &&  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "start" ) )) # Int  |-> start_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_addr_v)
  **  ((( &( "start" ) )) # Int  |-> start_addr_v)
  **  ((( &( "n" ) )) # Int  |-> n_addr_v)
  **  ((( &( "i" ) )) # Int  |-> i_addr_v)
  **  ((( &( "j" ) )) # Int  |-> j_addr_v)
  **  (CharArray.full s_addr_v (n_addr_v + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition is_pal_suffix_safety_wit_4 := 
forall (n_pre: Z) (start_pre: Z) (s_pre: Z) (l: (@list Z)) (i: Z) (j: Z) (s_addr_v: Z) (start_addr_v: Z) (n_addr_v: Z) (i_addr_v: Z) (j_addr_v: Z) ,
  “ (0 <= start_pre) ” 
  &&  “ (start_pre < n_pre) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n_pre) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < j) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < n_pre) ” 
  &&  “ (i = (start_pre + ((n_pre - 1 ) - j ) )) ” 
  &&  “ ((Znth (i) (l) (0)) <> (Znth (j) (l) (0))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i - start_pre ))) -> ((Znth ((start_pre + k_2 )) (l) (0)) = (Znth (((n_pre - 1 ) - k_2 )) (l) (0)))) ” 
  &&  “ ~((pal_suffix start_pre l )) ”
  &&  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "start" ) )) # Int  |-> start_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "s" ) )) # Ptr  |-> s_addr_v)
  **  ((( &( "start" ) )) # Int  |-> start_addr_v)
  **  ((( &( "n" ) )) # Int  |-> n_addr_v)
  **  ((( &( "i" ) )) # Int  |-> i_addr_v)
  **  ((( &( "j" ) )) # Int  |-> j_addr_v)
  **  (CharArray.full s_addr_v (n_addr_v + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition is_pal_suffix_safety_wit_5 := 
forall (l: (@list Z)) (s: Z) (j: Z) (i: Z) (n: Z) (start: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = (Znth j (app (l) ((cons (0) (nil)))) 0)) ” 
  &&  “ (i < j) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (0 < n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (j + 1 )) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < n) ” 
  &&  “ (i = (start + ((n - 1 ) - j ) )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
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
  &&  “ (start < n) ” 
  &&  “ (0 < n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (j + 1 )) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < n) ” 
  &&  “ (i = (start + ((n - 1 ) - j ) )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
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
  &&  “ (start < n) ” 
  &&  “ (0 < n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (j + 1 )) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < n) ” 
  &&  “ (i = (start + ((n - 1 ) - j ) )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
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
  &&  “ (start < n) ” 
  &&  “ (0 < n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (j + 1 )) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < n) ” 
  &&  “ (i = (start + ((n - 1 ) - j ) )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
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
forall (n_pre: Z) (start_pre: Z) (s_pre: Z) (l: (@list Z)) (s_addr_v: Z) (start_addr_v: Z) (n_addr_v: Z) (i_addr_v: Z) (j_addr_v: Z) ,
  “ (0 <= start_pre) ” 
  &&  “ (start_pre <= n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n_pre) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (pal_suffix start_pre l ) ”
  &&  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "start" ) )) # Int  |-> start_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_addr_v)
  **  ((( &( "start" ) )) # Int  |-> start_addr_v)
  **  ((( &( "n" ) )) # Int  |-> n_addr_v)
  **  ((( &( "i" ) )) # Int  |-> i_addr_v)
  **  ((( &( "j" ) )) # Int  |-> j_addr_v)
  **  (CharArray.full s_addr_v (n_addr_v + 1 ) (app (l) ((cons (0) (nil)))) )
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
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n_pre)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full s_pre (n_pre + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  EX (n_addr_v: Z)  (start_addr_v: Z)  (s_addr_v: Z) ,
  “ (0 <= start_pre) ” 
  &&  “ (start_pre <= n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n_pre) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (pal_suffix start_pre l ) ”
  &&  ((( &( "s" ) )) # Ptr  |-> s_addr_v)
  **  ((( &( "start" ) )) # Int  |-> start_addr_v)
  **  ((( &( "n" ) )) # Int  |-> n_addr_v)
  **  (CharArray.full s_addr_v (n_addr_v + 1 ) (app (l) ((cons (0) (nil)))) )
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
  &&  “ (start_pre < n_pre) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n_pre) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= start_pre) ” 
  &&  “ (start_pre <= ((n_pre - 1 ) + 1 )) ” 
  &&  “ (0 <= (n_pre - 1 )) ” 
  &&  “ ((n_pre - 1 ) < n_pre) ” 
  &&  “ (start_pre = (start_pre + ((n_pre - 1 ) - (n_pre - 1 ) ) )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (start_pre - start_pre ))) -> ((Znth ((start_pre + k_2 )) (l) (0)) = (Znth (((n_pre - 1 ) - k_2 )) (l) (0)))) ”
  &&  (CharArray.full s_pre (n_pre + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition is_pal_suffix_entail_wit_3 := 
forall (n_pre: Z) (start_pre: Z) (s_pre: Z) (l: (@list Z)) (s: Z) (j: Z) (i: Z) (n: Z) (start: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> (Znth j (app (l) ((cons (0) (nil)))) 0)) ” 
  &&  “ (i < j) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (0 < n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (j + 1 )) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < n) ” 
  &&  “ (i = (start + ((n - 1 ) - j ) )) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n)) -> ((Znth (k_3) (l) (0)) <> 0)) ” 
  &&  “ forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < (i - start ))) -> ((Znth ((start + k_4 )) (l) (0)) = (Znth (((n - 1 ) - k_4 )) (l) (0)))) ”
  &&  (CharArray.full s (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  EX (j_addr_v: Z)  (i_addr_v: Z)  (n_addr_v: Z)  (start_addr_v: Z)  (s_addr_v: Z) ,
  “ (0 <= start_pre) ” 
  &&  “ (start_pre < n_pre) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n_pre) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < j) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < n_pre) ” 
  &&  “ (i = (start_pre + ((n_pre - 1 ) - j ) )) ” 
  &&  “ ((Znth (i) (l) (0)) <> (Znth (j) (l) (0))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i - start_pre ))) -> ((Znth ((start_pre + k_2 )) (l) (0)) = (Znth (((n_pre - 1 ) - k_2 )) (l) (0)))) ” 
  &&  “ ~((pal_suffix start_pre l )) ”
  &&  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "start" ) )) # Int  |-> start_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_addr_v)
  **  ((( &( "start" ) )) # Int  |-> start_addr_v)
  **  ((( &( "n" ) )) # Int  |-> n_addr_v)
  **  ((( &( "i" ) )) # Int  |-> i_addr_v)
  **  ((( &( "j" ) )) # Int  |-> j_addr_v)
  **  (CharArray.full s_addr_v (n_addr_v + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition is_pal_suffix_entail_wit_4 := 
forall (l: (@list Z)) (s: Z) (j: Z) (i: Z) (n: Z) (start: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = (Znth j (app (l) ((cons (0) (nil)))) 0)) ” 
  &&  “ (i < j) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (0 < n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (j + 1 )) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < n) ” 
  &&  “ (i = (start + ((n - 1 ) - j ) )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i - start ))) -> ((Znth ((start + k_2 )) (l) (0)) = (Znth (((n - 1 ) - k_2 )) (l) (0)))) ”
  &&  (CharArray.full s (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (0 < n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= ((j - 1 ) + 1 )) ” 
  &&  “ (0 <= (j - 1 )) ” 
  &&  “ ((j - 1 ) < n) ” 
  &&  “ ((i + 1 ) = (start + ((n - 1 ) - (j - 1 ) ) )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((i + 1 ) - start ))) -> ((Znth ((start + k_2 )) (l) (0)) = (Znth (((n - 1 ) - k_2 )) (l) (0)))) ”
  &&  (CharArray.full s (n + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition is_pal_suffix_entail_wit_5 := 
forall (n_pre: Z) (start_pre: Z) (s_pre: Z) (l: (@list Z)) (s: Z) (j: Z) (i: Z) (n: Z) (start: Z) ,
  “ (i >= j) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (0 < n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (j + 1 )) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < n) ” 
  &&  “ (i = (start + ((n - 1 ) - j ) )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < (i - start ))) -> ((Znth ((start + k_3 )) (l) (0)) = (Znth (((n - 1 ) - k_3 )) (l) (0)))) ”
  &&  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (CharArray.full s (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  EX (n_addr_v: Z)  (start_addr_v: Z)  (s_addr_v: Z) ,
  “ (0 <= start_pre) ” 
  &&  “ (start_pre <= n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n_pre) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (pal_suffix start_pre l ) ”
  &&  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  ((( &( "start" ) )) # Int  |-> start_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_addr_v)
  **  ((( &( "start" ) )) # Int  |-> start_addr_v)
  **  ((( &( "n" ) )) # Int  |-> n_addr_v)
  **  (CharArray.full s_addr_v (n_addr_v + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition is_pal_suffix_return_wit_1 := 
forall (n_pre: Z) (start_pre: Z) (s_pre: Z) (l: (@list Z)) (s_addr_v: Z) (start_addr_v: Z) (n_addr_v: Z) ,
  “ (0 <= start_pre) ” 
  &&  “ (start_pre <= n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n_pre) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n_pre)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (pal_suffix start_pre l ) ”
  &&  ((( &( "s" ) )) # Ptr  |-> s_addr_v)
  **  ((( &( "start" ) )) # Int  |-> start_addr_v)
  **  ((( &( "n" ) )) # Int  |-> n_addr_v)
  **  (CharArray.full s_addr_v (n_addr_v + 1 ) (app (l) ((cons (0) (nil)))) )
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
forall (n_pre: Z) (start_pre: Z) (s_pre: Z) (l: (@list Z)) (i: Z) (j: Z) (s_addr_v: Z) (start_addr_v: Z) (n_addr_v: Z) (i_addr_v: Z) (j_addr_v: Z) ,
  “ (0 <= start_pre) ” 
  &&  “ (start_pre < n_pre) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n_pre) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < j) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < n_pre) ” 
  &&  “ (i = (start_pre + ((n_pre - 1 ) - j ) )) ” 
  &&  “ ((Znth (i) (l) (0)) <> (Znth (j) (l) (0))) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n_pre)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < (i - start_pre ))) -> ((Znth ((start_pre + k_3 )) (l) (0)) = (Znth (((n_pre - 1 ) - k_3 )) (l) (0)))) ” 
  &&  “ ~((pal_suffix start_pre l )) ”
  &&  ((( &( "s" ) )) # Ptr  |-> s_addr_v)
  **  ((( &( "start" ) )) # Int  |-> start_addr_v)
  **  ((( &( "n" ) )) # Int  |-> n_addr_v)
  **  ((( &( "i" ) )) # Int  |-> i_addr_v)
  **  ((( &( "j" ) )) # Int  |-> j_addr_v)
  **  (CharArray.full s_addr_v (n_addr_v + 1 ) (app (l) ((cons (0) (nil)))) )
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
forall (n_pre: Z) (start_pre: Z) (s_pre: Z) (l: (@list Z)) (s_addr_v: Z) (start_addr_v: Z) (n_addr_v: Z) ,
  “ (0 <= start_pre) ” 
  &&  “ (start_pre <= n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n_pre) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n_pre)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (pal_suffix start_pre l ) ”
  &&  ((( &( "s" ) )) # Ptr  |-> s_addr_v)
  **  ((( &( "start" ) )) # Int  |-> start_addr_v)
  **  ((( &( "n" ) )) # Int  |-> n_addr_v)
  **  (CharArray.full s_addr_v (n_addr_v + 1 ) (app (l) ((cons (0) (nil)))) )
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
  &&  “ (start < n) ” 
  &&  “ (0 < n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (j + 1 )) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < n) ” 
  &&  “ (i = (start + ((n - 1 ) - j ) )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i - start ))) -> ((Znth ((start + k_2 )) (l) (0)) = (Znth (((n - 1 ) - k_2 )) (l) (0)))) ”
  &&  (CharArray.full s (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (i < j) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (0 < n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (j + 1 )) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < n) ” 
  &&  “ (i = (start + ((n - 1 ) - j ) )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i - start ))) -> ((Znth ((start + k_2 )) (l) (0)) = (Znth (((n - 1 ) - k_2 )) (l) (0)))) ”
  &&  (((s + (i * sizeof(CHAR) ) )) # Char  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i s i 0 (n + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition is_pal_suffix_partial_solve_wit_2 := 
forall (l: (@list Z)) (s: Z) (j: Z) (i: Z) (n: Z) (start: Z) ,
  “ (i < j) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (0 < n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (j + 1 )) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < n) ” 
  &&  “ (i = (start + ((n - 1 ) - j ) )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i - start ))) -> ((Znth ((start + k_2 )) (l) (0)) = (Znth (((n - 1 ) - k_2 )) (l) (0)))) ”
  &&  (CharArray.full s (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (i < j) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start < n) ” 
  &&  “ (0 < n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (j + 1 )) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < n) ” 
  &&  “ (i = (start + ((n - 1 ) - j ) )) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i - start ))) -> ((Znth ((start + k_2 )) (l) (0)) = (Znth (((n - 1 ) - k_2 )) (l) (0)))) ”
  &&  (((s + (j * sizeof(CHAR) ) )) # Char  |-> (Znth j (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i s j 0 (n + 1 ) (app (l) ((cons (0) (nil)))) )
.

(*----- Function p010_make_palindrome -----*)

Definition p010_make_palindrome_safety_wit_1 := 
forall (len: Z) (l: (@list Z)) (str_addr_v: Z) (retval: Z) ,
  “ (retval = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |-> retval)
  **  (CharArray.full str_addr_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "str" ) )) # Ptr  |-> str_addr_v)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p010_make_palindrome_safety_wit_2 := 
forall (len: Z) (l: (@list Z)) (str: Z) (best: Z) (i: Z) ,
  “ (best <> len) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (best = len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l ))) ”
  &&  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "str" ) )) # Ptr  |-> str)
  **  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ False ”
.

Definition p010_make_palindrome_safety_wit_3 := 
forall (len: Z) (l: (@list Z)) (str: Z) (best: Z) (i: Z) ,
  “ (best = len) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (best < len) ” 
  &&  “ (first_pal_suffix best l ) ”
  &&  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "str" ) )) # Ptr  |-> str)
  **  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ False ”
.

Definition p010_make_palindrome_safety_wit_4 := 
forall (len: Z) (l: (@list Z)) (str: Z) (best: Z) (i: Z) (retval: Z) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (retval = 0) ” 
  &&  “ ~((pal_suffix i l )) ” 
  &&  “ (best = len) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (best = len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l ))) ”
  &&  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "ok" ) )) # Int  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "str" ) )) # Ptr  |-> str)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p010_make_palindrome_safety_wit_5 := 
forall (len: Z) (l: (@list Z)) (str: Z) (best: Z) (i: Z) (retval: Z) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (retval = 1) ” 
  &&  “ (pal_suffix i l ) ” 
  &&  “ (best = len) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (best = len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l ))) ”
  &&  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "ok" ) )) # Int  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "str" ) )) # Ptr  |-> str)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p010_make_palindrome_safety_wit_6 := 
forall (len: Z) (l: (@list Z)) (str: Z) (best: Z) (i: Z) (retval: Z) ,
  “ (retval = 1) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (retval = 0) ” 
  &&  “ ~((pal_suffix i l )) ” 
  &&  “ (best = len) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (best = len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l ))) ”
  &&  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "ok" ) )) # Int  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "str" ) )) # Ptr  |-> str)
|--
  “ False ”
.

Definition p010_make_palindrome_safety_wit_7 := 
forall (len: Z) (l: (@list Z)) (str: Z) (best: Z) (i: Z) (retval: Z) ,
  “ (retval <> 1) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (retval = 1) ” 
  &&  “ (pal_suffix i l ) ” 
  &&  “ (best = len) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (best = len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l ))) ”
  &&  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "ok" ) )) # Int  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "str" ) )) # Ptr  |-> str)
|--
  “ False ”
.

Definition p010_make_palindrome_safety_wit_8 := 
forall (len: Z) (l: (@list Z)) (str: Z) (best: Z) (i: Z) ,
  “ (best <> len) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (best < len) ” 
  &&  “ (first_pal_suffix best l ) ”
  &&  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "str" ) )) # Ptr  |-> str)
  **  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p010_make_palindrome_safety_wit_9 := 
forall (len: Z) (l: (@list Z)) (str: Z) (best: Z) (i: Z) (retval: Z) ,
  “ (retval <> 1) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (retval = 0) ” 
  &&  “ ~((pal_suffix i l )) ” 
  &&  “ (best = len) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (best = len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l ))) ”
  &&  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "str" ) )) # Ptr  |-> str)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p010_make_palindrome_safety_wit_10 := 
forall (len: Z) (l: (@list Z)) (str: Z) (best: Z) (i: Z) (retval: Z) ,
  “ (retval = 1) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (retval = 1) ” 
  &&  “ (pal_suffix i l ) ” 
  &&  “ (best = len) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (best = len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l ))) ”
  &&  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> i)
  **  ((( &( "str" ) )) # Ptr  |-> str)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p010_make_palindrome_safety_wit_11 := 
forall (len: Z) (l: (@list Z)) (str: Z) (best: Z) (i: Z) ,
  “ (best <> len) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (best = len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l ))) ”
  &&  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "str" ) )) # Ptr  |-> str)
  **  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ False ”
.

Definition p010_make_palindrome_safety_wit_12 := 
forall (len: Z) (l: (@list Z)) (str: Z) (best: Z) (i: Z) ,
  “ (best = len) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (best < len) ” 
  &&  “ (first_pal_suffix best l ) ”
  &&  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "str" ) )) # Ptr  |-> str)
  **  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ False ”
.

Definition p010_make_palindrome_safety_wit_13 := 
forall (len: Z) (l: (@list Z)) (str: Z) (best: Z) (i: Z) ,
  “ (best = len) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (best = len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l ))) ”
  &&  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "str" ) )) # Ptr  |-> str)
  **  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p010_make_palindrome_safety_wit_14 := 
forall (len: Z) (l: (@list Z)) (best: Z) (str: Z) ,
  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (first_pal_suffix best l ) ”
  &&  ((( &( "out_len" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "str" ) )) # Ptr  |-> str)
  **  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ ((len + best ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (len + best )) ”
.

Definition p010_make_palindrome_safety_wit_15 := 
forall (len: Z) (l: (@list Z)) (best: Z) (str: Z) ,
  “ (((len + best ) + 1 ) <= INT_MAX) ” 
  &&  “ (0 < ((len + best ) + 1 )) ” 
  &&  “ (best <= INT_MAX) ” 
  &&  “ (len <= INT_MAX) ” 
  &&  “ (best >= INT_MIN) ” 
  &&  “ (len >= INT_MIN) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (first_pal_suffix best l ) ”
  &&  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "out_len" ) )) # Int  |-> (len + best ))
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "str" ) )) # Ptr  |-> str)
  **  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (((len + best ) + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((len + best ) + 1 )) ”
.

Definition p010_make_palindrome_safety_wit_16 := 
forall (len: Z) (l: (@list Z)) (best: Z) (str: Z) ,
  “ (((len + best ) + 1 ) <= INT_MAX) ” 
  &&  “ (0 < ((len + best ) + 1 )) ” 
  &&  “ (best <= INT_MAX) ” 
  &&  “ (len <= INT_MAX) ” 
  &&  “ (best >= INT_MIN) ” 
  &&  “ (len >= INT_MIN) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (first_pal_suffix best l ) ”
  &&  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "out_len" ) )) # Int  |-> (len + best ))
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "str" ) )) # Ptr  |-> str)
  **  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p010_make_palindrome_safety_wit_17 := 
forall (len: Z) (l: (@list Z)) (i: Z) (out_len: Z) (best: Z) (out: Z) (str: Z) ,
  “ (i = len) ” 
  &&  “ (out_len = (len + best )) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (out <> 0) ” 
  &&  “ (first_pal_suffix best l ) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "str" ) )) # Ptr  |-> str)
  **  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.undef_full out (out_len + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p010_make_palindrome_safety_wit_18 := 
forall (len: Z) (l: (@list Z)) (out: Z) (str: Z) (i: Z) (best: Z) (out_len: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (i < len) ” 
  &&  “ (out_len = (len + best )) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (first_pal_suffix best l ) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full out (i + 1 ) (app ((sublist (0) (i) ((make_pal_output (best) (l))))) ((cons ((Znth i (app (l) ((cons (0) (nil)))) 0)) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (out_len + 1 ) )
  **  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "str" ) )) # Ptr  |-> str)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p010_make_palindrome_safety_wit_19 := 
forall (len: Z) (l: (@list Z)) (out: Z) (str: Z) (i: Z) (best: Z) (out_len: Z) ,
  “ (i >= len) ” 
  &&  “ (out_len = (len + best )) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (first_pal_suffix best l ) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "str" ) )) # Ptr  |-> str)
  **  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out i (sublist (0) (i) ((make_pal_output (best) (l)))) )
  **  (CharArray.undef_seg out i (out_len + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p010_make_palindrome_safety_wit_20 := 
forall (len: Z) (l: (@list Z)) (out: Z) (str: Z) (k: Z) (i: Z) (best: Z) (out_len: Z) ,
  “ (k < best) ” 
  &&  “ (out_len = (len + best )) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (first_pal_suffix best l ) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (i = len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= best) ” 
  &&  “ forall (m: Z) , (((0 <= m) /\ (m < len)) -> ((Znth (m) (l) (0)) <> 0)) ”
  &&  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "str" ) )) # Ptr  |-> str)
  **  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (len + k ) (sublist (0) ((len + k )) ((make_pal_output (best) (l)))) )
  **  (CharArray.undef_seg out (len + k ) (out_len + 1 ) )
|--
  “ ((len + k ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (len + k )) ”
.

Definition p010_make_palindrome_safety_wit_21 := 
forall (len: Z) (l: (@list Z)) (out: Z) (str: Z) (k: Z) (i: Z) (best: Z) (out_len: Z) ,
  “ (k < best) ” 
  &&  “ (out_len = (len + best )) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (first_pal_suffix best l ) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (i = len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= best) ” 
  &&  “ forall (m: Z) , (((0 <= m) /\ (m < len)) -> ((Znth (m) (l) (0)) <> 0)) ”
  &&  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "str" ) )) # Ptr  |-> str)
  **  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (len + k ) (sublist (0) ((len + k )) ((make_pal_output (best) (l)))) )
  **  (CharArray.undef_seg out (len + k ) (out_len + 1 ) )
|--
  “ (((best - 1 ) - k ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((best - 1 ) - k )) ”
.

Definition p010_make_palindrome_safety_wit_22 := 
forall (len: Z) (l: (@list Z)) (out: Z) (str: Z) (k: Z) (i: Z) (best: Z) (out_len: Z) ,
  “ (k < best) ” 
  &&  “ (out_len = (len + best )) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (first_pal_suffix best l ) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (i = len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= best) ” 
  &&  “ forall (m: Z) , (((0 <= m) /\ (m < len)) -> ((Znth (m) (l) (0)) <> 0)) ”
  &&  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "str" ) )) # Ptr  |-> str)
  **  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (len + k ) (sublist (0) ((len + k )) ((make_pal_output (best) (l)))) )
  **  (CharArray.undef_seg out (len + k ) (out_len + 1 ) )
|--
  “ ((best - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (best - 1 )) ”
.

Definition p010_make_palindrome_safety_wit_23 := 
forall (len: Z) (l: (@list Z)) (out: Z) (str: Z) (k: Z) (i: Z) (best: Z) (out_len: Z) ,
  “ (k < best) ” 
  &&  “ (out_len = (len + best )) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (first_pal_suffix best l ) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (i = len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= best) ” 
  &&  “ forall (m: Z) , (((0 <= m) /\ (m < len)) -> ((Znth (m) (l) (0)) <> 0)) ”
  &&  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "str" ) )) # Ptr  |-> str)
  **  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (len + k ) (sublist (0) ((len + k )) ((make_pal_output (best) (l)))) )
  **  (CharArray.undef_seg out (len + k ) (out_len + 1 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p010_make_palindrome_safety_wit_24 := 
forall (len: Z) (l: (@list Z)) (out: Z) (str: Z) (k: Z) (i: Z) (best: Z) (out_len: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (0 <= (len + k )) ” 
  &&  “ (k < best) ” 
  &&  “ (out_len = (len + best )) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (first_pal_suffix best l ) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (i = len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= best) ” 
  &&  “ forall (m: Z) , (((0 <= m) /\ (m < len)) -> ((Znth (m) (l) (0)) <> 0)) ”
  &&  (CharArray.full out ((len + k ) + 1 ) (app ((sublist (0) ((len + k )) ((make_pal_output (best) (l))))) ((cons ((Znth ((best - 1 ) - k ) (app (l) ((cons (0) (nil)))) 0)) (nil)))) )
  **  (CharArray.undef_seg out ((len + k ) + 1 ) (out_len + 1 ) )
  **  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "str" ) )) # Ptr  |-> str)
  **  ((( &( "out" ) )) # Ptr  |-> out)
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition p010_make_palindrome_safety_wit_25 := 
forall (len: Z) (l: (@list Z)) (out: Z) (str: Z) (k: Z) (i: Z) (best: Z) (out_len: Z) ,
  “ (k >= best) ” 
  &&  “ (out_len = (len + best )) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (first_pal_suffix best l ) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (i = len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= best) ” 
  &&  “ forall (m: Z) , (((0 <= m) /\ (m < len)) -> ((Znth (m) (l) (0)) <> 0)) ”
  &&  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "str" ) )) # Ptr  |-> str)
  **  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (CharArray.full out (len + k ) (sublist (0) ((len + k )) ((make_pal_output (best) (l)))) )
  **  (CharArray.undef_seg out (len + k ) (out_len + 1 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p010_make_palindrome_entail_wit_1 := 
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
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p010_make_palindrome_entail_wit_2 := 
forall (len: Z) (l: (@list Z)) (str_addr_v: Z) (retval: Z) ,
  “ (retval = len) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_addr_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
|--
  (“ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval <= len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (retval < len) ” 
  &&  “ (first_pal_suffix retval l ) ”
  &&  ((( &( "n" ) )) # Int  |-> len)
  **  (CharArray.full str_addr_v (len + 1 ) (app (l) ((cons (0) (nil)))) ))
  ||
  (“ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval <= len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < 0)) -> ~((pal_suffix t l ))) ”
  &&  ((( &( "n" ) )) # Int  |-> len)
  **  (CharArray.full str_addr_v (len + 1 ) (app (l) ((cons (0) (nil)))) ))
.

Definition p010_make_palindrome_entail_wit_3_1 := 
forall (len: Z) (l: (@list Z)) (str: Z) (best: Z) (i: Z) (retval: Z) ,
  “ (retval = 1) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (retval = 1) ” 
  &&  “ (pal_suffix i l ) ” 
  &&  “ (best = len) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (best = len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l ))) ”
  &&  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  (“ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (i < len) ” 
  &&  “ (first_pal_suffix i l ) ”
  &&  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) ))
  ||
  (“ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (i = len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < (i + 1 ))) -> ~((pal_suffix t l ))) ”
  &&  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) ))
.

Definition p010_make_palindrome_entail_wit_3_2 := 
forall (len: Z) (l: (@list Z)) (str: Z) (best: Z) (i: Z) (retval: Z) ,
  “ (retval <> 1) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (retval = 0) ” 
  &&  “ ~((pal_suffix i l )) ” 
  &&  “ (best = len) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (best = len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l ))) ”
  &&  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  (“ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (best < len) ” 
  &&  “ (first_pal_suffix best l ) ”
  &&  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) ))
  ||
  (“ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (best = len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < (i + 1 ))) -> ~((pal_suffix t l ))) ”
  &&  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) ))
.

Definition p010_make_palindrome_entail_wit_3_3 := 
forall (len: Z) (l: (@list Z)) (str: Z) (best: Z) (i: Z) ,
  “ (best <> len) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (best < len) ” 
  &&  “ (first_pal_suffix best l ) ”
  &&  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  (“ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (best < len) ” 
  &&  “ (first_pal_suffix best l ) ”
  &&  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) ))
  ||
  (“ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (best = len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < (i + 1 ))) -> ~((pal_suffix t l ))) ”
  &&  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) ))
.

Definition p010_make_palindrome_entail_wit_4_1 := 
forall (len: Z) (l: (@list Z)) (str: Z) (best: Z) (i: Z) ,
  “ (best = len) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (best = len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l ))) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (first_pal_suffix 0 l ) ”
  &&  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p010_make_palindrome_entail_wit_4_2 := 
forall (len: Z) (l: (@list Z)) (str: Z) (best: Z) (i: Z) ,
  “ (best <> len) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (best < len) ” 
  &&  “ (first_pal_suffix best l ) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (first_pal_suffix best l ) ”
  &&  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p010_make_palindrome_entail_wit_5 := 
forall (len: Z) (l: (@list Z)) (best: Z) (str: Z) ,
  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (first_pal_suffix best l ) ”
  &&  ((( &( "out_len" ) )) # Int  |-> (len + best ))
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "str" ) )) # Ptr  |-> str)
  **  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 < ((len + best ) + 1 )) ” 
  &&  “ (best <= INT_MAX) ” 
  &&  “ (len <= INT_MAX) ” 
  &&  “ (best >= INT_MIN) ” 
  &&  “ (len >= INT_MIN) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (first_pal_suffix best l ) ”
  &&  ((( &( "out_len" ) )) # Int  |-> (len + best ))
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "str" ) )) # Ptr  |-> str)
  **  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p010_make_palindrome_entail_wit_6 := 
forall (len: Z) (l: (@list Z)) (best: Z) (str: Z) ,
  “ (0 < ((len + best ) + 1 )) ” 
  &&  “ (best <= INT_MAX) ” 
  &&  “ (len <= INT_MAX) ” 
  &&  “ (best >= INT_MIN) ” 
  &&  “ (len >= INT_MIN) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (first_pal_suffix best l ) ”
  &&  ((( &( "out_len" ) )) # Int  |-> (len + best ))
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "str" ) )) # Ptr  |-> str)
  **  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (((len + best ) + 1 ) <= INT_MAX) ” 
  &&  “ (0 < ((len + best ) + 1 )) ” 
  &&  “ (best <= INT_MAX) ” 
  &&  “ (len <= INT_MAX) ” 
  &&  “ (best >= INT_MIN) ” 
  &&  “ (len >= INT_MIN) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (first_pal_suffix best l ) ”
  &&  ((( &( "out_len" ) )) # Int  |-> (len + best ))
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "str" ) )) # Ptr  |-> str)
  **  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p010_make_palindrome_entail_wit_7 := 
forall (len: Z) (l: (@list Z)) (best: Z) (str: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (((len + best ) + 1 ) <= INT_MAX) ” 
  &&  “ (0 < ((len + best ) + 1 )) ” 
  &&  “ (best <= INT_MAX) ” 
  &&  “ (len <= INT_MAX) ” 
  &&  “ (best >= INT_MIN) ” 
  &&  “ (len >= INT_MIN) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (first_pal_suffix best l ) ”
  &&  (CharArray.undef_full retval ((len + best ) + 1 ) )
  **  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  EX (i: Z) ,
  “ (i = len) ” 
  &&  “ ((len + best ) = (len + best )) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (first_pal_suffix best l ) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.undef_full retval ((len + best ) + 1 ) )
.

Definition p010_make_palindrome_entail_wit_8 := 
forall (len: Z) (l: (@list Z)) (i: Z) (out_len: Z) (best: Z) (out: Z) (str: Z) ,
  “ (i = len) ” 
  &&  “ (out_len = (len + best )) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (out <> 0) ” 
  &&  “ (first_pal_suffix best l ) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.undef_full out (out_len + 1 ) )
|--
  “ (out_len = (len + best )) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (first_pal_suffix best l ) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out 0 (sublist (0) (0) ((make_pal_output (best) (l)))) )
  **  (CharArray.undef_seg out 0 (out_len + 1 ) )
.

Definition p010_make_palindrome_entail_wit_9 := 
forall (len: Z) (l: (@list Z)) (out: Z) (str: Z) (i: Z) (best: Z) (out_len: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (i < len) ” 
  &&  “ (out_len = (len + best )) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (first_pal_suffix best l ) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full out (i + 1 ) (app ((sublist (0) (i) ((make_pal_output (best) (l))))) ((cons ((Znth i (app (l) ((cons (0) (nil)))) 0)) (nil)))) )
  **  (CharArray.undef_seg out (i + 1 ) (out_len + 1 ) )
  **  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (out_len = (len + best )) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (first_pal_suffix best l ) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (i + 1 ) (sublist (0) ((i + 1 )) ((make_pal_output (best) (l)))) )
  **  (CharArray.undef_seg out (i + 1 ) (out_len + 1 ) )
.

Definition p010_make_palindrome_entail_wit_10 := 
forall (len: Z) (l: (@list Z)) (out: Z) (str: Z) (i: Z) (best: Z) (out_len: Z) ,
  “ (i >= len) ” 
  &&  “ (out_len = (len + best )) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (first_pal_suffix best l ) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out i (sublist (0) (i) ((make_pal_output (best) (l)))) )
  **  (CharArray.undef_seg out i (out_len + 1 ) )
|--
  “ (out_len = (len + best )) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (first_pal_suffix best l ) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (i = len) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= best) ” 
  &&  “ forall (m: Z) , (((0 <= m) /\ (m < len)) -> ((Znth (m) (l) (0)) <> 0)) ”
  &&  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (len + 0 ) (sublist (0) ((len + 0 )) ((make_pal_output (best) (l)))) )
  **  (CharArray.undef_seg out (len + 0 ) (out_len + 1 ) )
.

Definition p010_make_palindrome_entail_wit_11 := 
forall (len: Z) (l: (@list Z)) (out: Z) (str: Z) (k: Z) (i: Z) (best: Z) (out_len: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (0 <= (len + k )) ” 
  &&  “ (k < best) ” 
  &&  “ (out_len = (len + best )) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (first_pal_suffix best l ) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (i = len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= best) ” 
  &&  “ forall (m: Z) , (((0 <= m) /\ (m < len)) -> ((Znth (m) (l) (0)) <> 0)) ”
  &&  (CharArray.full out ((len + k ) + 1 ) (app ((sublist (0) ((len + k )) ((make_pal_output (best) (l))))) ((cons ((Znth ((best - 1 ) - k ) (app (l) ((cons (0) (nil)))) 0)) (nil)))) )
  **  (CharArray.undef_seg out ((len + k ) + 1 ) (out_len + 1 ) )
  **  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (out_len = (len + best )) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (first_pal_suffix best l ) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (i = len) ” 
  &&  “ (0 <= (k + 1 )) ” 
  &&  “ ((k + 1 ) <= best) ” 
  &&  “ forall (m: Z) , (((0 <= m) /\ (m < len)) -> ((Znth (m) (l) (0)) <> 0)) ”
  &&  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (len + (k + 1 ) ) (sublist (0) ((len + (k + 1 ) )) ((make_pal_output (best) (l)))) )
  **  (CharArray.undef_seg out (len + (k + 1 ) ) (out_len + 1 ) )
.

Definition p010_make_palindrome_entail_wit_12 := 
forall (len: Z) (l: (@list Z)) (out: Z) (str: Z) (k_3: Z) (i: Z) (best: Z) (out_len: Z) ,
  “ (0 <= (len + k_3 )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (k_3 >= best) ” 
  &&  “ (out_len = (len + best )) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (first_pal_suffix best l ) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (i = len) ” 
  &&  “ (0 <= k_3) ” 
  &&  “ (k_3 <= best) ” 
  &&  “ forall (m: Z) , (((0 <= m) /\ (m < len)) -> ((Znth (m) (l) (0)) <> 0)) ”
  &&  (CharArray.full out ((len + k_3 ) + 1 ) (app ((sublist (0) ((len + k_3 )) ((make_pal_output (best) (l))))) ((cons (0) (nil)))) )
  **  (CharArray.undef_seg out (out_len + 1 ) (out_len + 1 ) )
  **  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  EX (best_addr_v: Z)  (out_l: (@list Z)) ,
  “ (out_l = (make_pal_output (best) (l))) ” 
  &&  “ (first_pal_suffix best l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (Zlength (out_l)))) -> ((Znth (k_2) (out_l) (0)) <> 0)) ” 
  &&  “ (problem_10_spec l out_l ) ”
  &&  ((( &( "best" ) )) # Int  |-> best_addr_v)
  **  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out ((Zlength (out_l)) + 1 ) (app (out_l) ((cons (0) (nil)))) )
.

Definition p010_make_palindrome_return_wit_1 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (best: Z) (str_addr_v: Z) (best_addr_v: Z) (out_addr_v: Z) ,
  “ (out_l_2 = (make_pal_output (best) (l))) ” 
  &&  “ (first_pal_suffix best l ) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0)) ” 
  &&  “ forall (k_4: Z) , (((0 <= k_4) /\ (k_4 < (Zlength (out_l_2)))) -> ((Znth (k_4) (out_l_2) (0)) <> 0)) ” 
  &&  “ (problem_10_spec l out_l_2 ) ”
  &&  ((( &( "best" ) )) # Int  |-> best_addr_v)
  **  (CharArray.full str_addr_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out_addr_v ((Zlength (out_l_2)) + 1 ) (app (out_l_2) ((cons (0) (nil)))) )
|--
  EX (out_l: (@list Z)) ,
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (Zlength (out_l)))) -> ((Znth (k_2) (out_l) (0)) <> 0)) ” 
  &&  “ (problem_10_spec l out_l ) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out_addr_v ((Zlength (out_l)) + 1 ) (app (out_l) ((cons (0) (nil)))) )
.

Definition p010_make_palindrome_partial_solve_wit_1_pure := 
forall (len: Z) (l: (@list Z)) (str_addr_v: Z) ,
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  ((( &( "n" ) )) # Int  |->_)
  **  ((( &( "str" ) )) # Ptr  |-> str_addr_v)
  **  (CharArray.full str_addr_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
.

Definition p010_make_palindrome_partial_solve_wit_1_aux := 
forall (len: Z) (l: (@list Z)) (str_addr_v: Z) ,
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_addr_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_addr_v (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p010_make_palindrome_partial_solve_wit_1 := p010_make_palindrome_partial_solve_wit_1_pure -> p010_make_palindrome_partial_solve_wit_1_aux.

Definition p010_make_palindrome_partial_solve_wit_2_pure := 
forall (len: Z) (l: (@list Z)) (str: Z) (best: Z) (i: Z) ,
  “ (best = len) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (best = len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l ))) ”
  &&  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "str" ) )) # Ptr  |-> str)
  **  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (len < INT_MAX) ”
.

Definition p010_make_palindrome_partial_solve_wit_2_aux := 
forall (len: Z) (l: (@list Z)) (str: Z) (best: Z) (i: Z) ,
  “ (best = len) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (best = len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l ))) ”
  &&  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ (best = len) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (best = len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l ))) ”
  &&  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p010_make_palindrome_partial_solve_wit_2 := p010_make_palindrome_partial_solve_wit_2_pure -> p010_make_palindrome_partial_solve_wit_2_aux.

Definition p010_make_palindrome_partial_solve_wit_3_pure := 
forall (len: Z) (l: (@list Z)) (best: Z) (str: Z) ,
  “ (((len + best ) + 1 ) <= INT_MAX) ” 
  &&  “ (0 < ((len + best ) + 1 )) ” 
  &&  “ (best <= INT_MAX) ” 
  &&  “ (len <= INT_MAX) ” 
  &&  “ (best >= INT_MIN) ” 
  &&  “ (len >= INT_MIN) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (first_pal_suffix best l ) ”
  &&  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "out_len" ) )) # Int  |-> (len + best ))
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "str" ) )) # Ptr  |-> str)
  **  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (((len + best ) + 1 ) > 0) ”
.

Definition p010_make_palindrome_partial_solve_wit_3_aux := 
forall (len: Z) (l: (@list Z)) (best: Z) (str: Z) ,
  “ (((len + best ) + 1 ) <= INT_MAX) ” 
  &&  “ (0 < ((len + best ) + 1 )) ” 
  &&  “ (best <= INT_MAX) ” 
  &&  “ (len <= INT_MAX) ” 
  &&  “ (best >= INT_MIN) ” 
  &&  “ (len >= INT_MIN) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (first_pal_suffix best l ) ”
  &&  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (((len + best ) + 1 ) > 0) ” 
  &&  “ (((len + best ) + 1 ) <= INT_MAX) ” 
  &&  “ (0 < ((len + best ) + 1 )) ” 
  &&  “ (best <= INT_MAX) ” 
  &&  “ (len <= INT_MAX) ” 
  &&  “ (best >= INT_MIN) ” 
  &&  “ (len >= INT_MIN) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (first_pal_suffix best l ) ”
  &&  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p010_make_palindrome_partial_solve_wit_3 := p010_make_palindrome_partial_solve_wit_3_pure -> p010_make_palindrome_partial_solve_wit_3_aux.

Definition p010_make_palindrome_partial_solve_wit_4 := 
forall (len: Z) (l: (@list Z)) (out: Z) (str: Z) (i: Z) (best: Z) (out_len: Z) ,
  “ (i < len) ” 
  &&  “ (out_len = (len + best )) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (first_pal_suffix best l ) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out i (sublist (0) (i) ((make_pal_output (best) (l)))) )
  **  (CharArray.undef_seg out i (out_len + 1 ) )
|--
  “ (i < len) ” 
  &&  “ (out_len = (len + best )) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (first_pal_suffix best l ) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (((str + (i * sizeof(CHAR) ) )) # Char  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i str i 0 (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out i (sublist (0) (i) ((make_pal_output (best) (l)))) )
  **  (CharArray.undef_seg out i (out_len + 1 ) )
.

Definition p010_make_palindrome_partial_solve_wit_5 := 
forall (len: Z) (l: (@list Z)) (out: Z) (str: Z) (i: Z) (best: Z) (out_len: Z) ,
  “ (i < len) ” 
  &&  “ (out_len = (len + best )) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (first_pal_suffix best l ) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out i (sublist (0) (i) ((make_pal_output (best) (l)))) )
  **  (CharArray.undef_seg out i (out_len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (i < len) ” 
  &&  “ (out_len = (len + best )) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (first_pal_suffix best l ) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  (((out + (i * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out i i (out_len + 1 ) )
  **  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out i (sublist (0) (i) ((make_pal_output (best) (l)))) )
.

Definition p010_make_palindrome_partial_solve_wit_6 := 
forall (len: Z) (l: (@list Z)) (out: Z) (str: Z) (k: Z) (i: Z) (best: Z) (out_len: Z) ,
  “ (k < best) ” 
  &&  “ (out_len = (len + best )) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (first_pal_suffix best l ) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (i = len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= best) ” 
  &&  “ forall (m: Z) , (((0 <= m) /\ (m < len)) -> ((Znth (m) (l) (0)) <> 0)) ”
  &&  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (len + k ) (sublist (0) ((len + k )) ((make_pal_output (best) (l)))) )
  **  (CharArray.undef_seg out (len + k ) (out_len + 1 ) )
|--
  “ (0 <= (len + k )) ” 
  &&  “ (k < best) ” 
  &&  “ (out_len = (len + best )) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (first_pal_suffix best l ) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (i = len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= best) ” 
  &&  “ forall (m: Z) , (((0 <= m) /\ (m < len)) -> ((Znth (m) (l) (0)) <> 0)) ”
  &&  (((str + (((best - 1 ) - k ) * sizeof(CHAR) ) )) # Char  |-> (Znth ((best - 1 ) - k ) (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i str ((best - 1 ) - k ) 0 (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (len + k ) (sublist (0) ((len + k )) ((make_pal_output (best) (l)))) )
  **  (CharArray.undef_seg out (len + k ) (out_len + 1 ) )
.

Definition p010_make_palindrome_partial_solve_wit_7 := 
forall (len: Z) (l: (@list Z)) (out: Z) (str: Z) (k: Z) (i: Z) (best: Z) (out_len: Z) ,
  “ (0 <= (len + k )) ” 
  &&  “ (k < best) ” 
  &&  “ (out_len = (len + best )) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (first_pal_suffix best l ) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (i = len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= best) ” 
  &&  “ forall (m: Z) , (((0 <= m) /\ (m < len)) -> ((Znth (m) (l) (0)) <> 0)) ”
  &&  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (len + k ) (sublist (0) ((len + k )) ((make_pal_output (best) (l)))) )
  **  (CharArray.undef_seg out (len + k ) (out_len + 1 ) )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (0 <= (len + k )) ” 
  &&  “ (k < best) ” 
  &&  “ (out_len = (len + best )) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (first_pal_suffix best l ) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (i = len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= best) ” 
  &&  “ forall (m: Z) , (((0 <= m) /\ (m < len)) -> ((Znth (m) (l) (0)) <> 0)) ”
  &&  (((out + ((len + k ) * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out (len + k ) (len + k ) (out_len + 1 ) )
  **  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (len + k ) (sublist (0) ((len + k )) ((make_pal_output (best) (l)))) )
.

Definition p010_make_palindrome_partial_solve_wit_8 := 
forall (len: Z) (l: (@list Z)) (out: Z) (str: Z) (k: Z) (i: Z) (best: Z) (out_len: Z) ,
  “ (k >= best) ” 
  &&  “ (out_len = (len + best )) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (first_pal_suffix best l ) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (i = len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= best) ” 
  &&  “ forall (m: Z) , (((0 <= m) /\ (m < len)) -> ((Znth (m) (l) (0)) <> 0)) ”
  &&  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (len + k ) (sublist (0) ((len + k )) ((make_pal_output (best) (l)))) )
  **  (CharArray.undef_seg out (len + k ) (out_len + 1 ) )
|--
  “ (0 <= (len + k )) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (k >= best) ” 
  &&  “ (out_len = (len + best )) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best <= len) ” 
  &&  “ (first_pal_suffix best l ) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (i = len) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k <= best) ” 
  &&  “ forall (m: Z) , (((0 <= m) /\ (m < len)) -> ((Znth (m) (l) (0)) <> 0)) ”
  &&  (((out + (out_len * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.undef_missing_i out out_len (len + k ) (out_len + 1 ) )
  **  (CharArray.full str (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out (len + k ) (sublist (0) ((len + k )) ((make_pal_output (best) (l)))) )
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
Axiom proof_of_p010_make_palindrome_entail_wit_10 : p010_make_palindrome_entail_wit_10.
Axiom proof_of_p010_make_palindrome_entail_wit_11 : p010_make_palindrome_entail_wit_11.
Axiom proof_of_p010_make_palindrome_entail_wit_12 : p010_make_palindrome_entail_wit_12.
Axiom proof_of_p010_make_palindrome_return_wit_1 : p010_make_palindrome_return_wit_1.
Axiom proof_of_p010_make_palindrome_partial_solve_wit_1_pure : p010_make_palindrome_partial_solve_wit_1_pure.
Axiom proof_of_p010_make_palindrome_partial_solve_wit_1 : p010_make_palindrome_partial_solve_wit_1.
Axiom proof_of_p010_make_palindrome_partial_solve_wit_2_pure : p010_make_palindrome_partial_solve_wit_2_pure.
Axiom proof_of_p010_make_palindrome_partial_solve_wit_2 : p010_make_palindrome_partial_solve_wit_2.
Axiom proof_of_p010_make_palindrome_partial_solve_wit_3_pure : p010_make_palindrome_partial_solve_wit_3_pure.
Axiom proof_of_p010_make_palindrome_partial_solve_wit_3 : p010_make_palindrome_partial_solve_wit_3.
Axiom proof_of_p010_make_palindrome_partial_solve_wit_4 : p010_make_palindrome_partial_solve_wit_4.
Axiom proof_of_p010_make_palindrome_partial_solve_wit_5 : p010_make_palindrome_partial_solve_wit_5.
Axiom proof_of_p010_make_palindrome_partial_solve_wit_6 : p010_make_palindrome_partial_solve_wit_6.
Axiom proof_of_p010_make_palindrome_partial_solve_wit_7 : p010_make_palindrome_partial_solve_wit_7.
Axiom proof_of_p010_make_palindrome_partial_solve_wit_8 : p010_make_palindrome_partial_solve_wit_8.

End VC_Correct.
