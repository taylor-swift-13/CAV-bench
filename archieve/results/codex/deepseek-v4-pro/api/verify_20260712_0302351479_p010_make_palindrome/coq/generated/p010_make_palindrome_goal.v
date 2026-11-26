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
forall (n_pre: Z) (start_pre: Z) (s_pre: Z) (l: (@list Z)) ,
  “ (0 <= start_pre) ” 
  &&  “ (start_pre <= n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n_pre) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "result" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |-> (n_pre - 1 ))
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
forall (n_pre: Z) (start_pre: Z) (s_pre: Z) (l: (@list Z)) ,
  “ (start_pre = n_pre) ” 
  &&  “ (0 <= start_pre) ” 
  &&  “ (start_pre <= n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n_pre) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  ((( &( "result" ) )) # Int  |-> 1)
  **  ((( &( "j" ) )) # Int  |-> (n_pre - 1 ))
  **  ((( &( "i" ) )) # Int  |-> start_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "start" ) )) # Int  |-> start_pre)
  **  ((( &( "s" ) )) # Ptr  |-> s_pre)
  **  (CharArray.full s_pre (n_pre + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition is_pal_suffix_safety_wit_5 := 
forall (l: (@list Z)) (s: Z) (result: Z) (j: Z) (i: Z) (n: Z) (start: Z) ,
  “ (i < j) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (start <= i) ” 
  &&  “ (i <= (j + 1 )) ” 
  &&  “ (j < n) ” 
  &&  “ ((i - start ) = ((n - 1 ) - j )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i - start ))) -> ((Znth ((start + k_2 )) (l) (0)) = (Znth (((n - 1 ) - k_2 )) (l) (0)))) ” 
  &&  “ ((result = 0) -> ~((pal_suffix start l ))) ”
  &&  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "result" ) )) # Int  |-> result)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (CharArray.full s (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition is_pal_suffix_safety_wit_6 := 
forall (l: (@list Z)) (s: Z) (result: Z) (j: Z) (i: Z) (n: Z) (start: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> (Znth j (app (l) ((cons (0) (nil)))) 0)) ” 
  &&  “ (result = 1) ” 
  &&  “ (i < j) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (start <= i) ” 
  &&  “ (i <= (j + 1 )) ” 
  &&  “ (j < n) ” 
  &&  “ ((i - start ) = ((n - 1 ) - j )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i - start ))) -> ((Znth ((start + k_2 )) (l) (0)) = (Znth (((n - 1 ) - k_2 )) (l) (0)))) ” 
  &&  “ ((result = 0) -> ~((pal_suffix start l ))) ”
  &&  (CharArray.full s (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "result" ) )) # Int  |-> result)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition is_pal_suffix_safety_wit_7 := 
forall (l: (@list Z)) (s: Z) (result: Z) (j: Z) (i: Z) (n: Z) (start: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = (Znth j (app (l) ((cons (0) (nil)))) 0)) ” 
  &&  “ (result = 1) ” 
  &&  “ (i < j) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (start <= i) ” 
  &&  “ (i <= (j + 1 )) ” 
  &&  “ (j < n) ” 
  &&  “ ((i - start ) = ((n - 1 ) - j )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i - start ))) -> ((Znth ((start + k_2 )) (l) (0)) = (Znth (((n - 1 ) - k_2 )) (l) (0)))) ” 
  &&  “ ((result = 0) -> ~((pal_suffix start l ))) ”
  &&  (CharArray.full s (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "result" ) )) # Int  |-> result)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition is_pal_suffix_safety_wit_8 := 
forall (l: (@list Z)) (s: Z) (result: Z) (j: Z) (i: Z) (n: Z) (start: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = (Znth j (app (l) ((cons (0) (nil)))) 0)) ” 
  &&  “ (result = 1) ” 
  &&  “ (i < j) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (start <= i) ” 
  &&  “ (i <= (j + 1 )) ” 
  &&  “ (j < n) ” 
  &&  “ ((i - start ) = ((n - 1 ) - j )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i - start ))) -> ((Znth ((start + k_2 )) (l) (0)) = (Znth (((n - 1 ) - k_2 )) (l) (0)))) ” 
  &&  “ ((result = 0) -> ~((pal_suffix start l ))) ”
  &&  (CharArray.full s (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "result" ) )) # Int  |-> result)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition is_pal_suffix_safety_wit_9 := 
forall (l: (@list Z)) (s: Z) (result: Z) (j: Z) (i: Z) (n: Z) (start: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = (Znth j (app (l) ((cons (0) (nil)))) 0)) ” 
  &&  “ (result = 1) ” 
  &&  “ (i < j) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (start <= i) ” 
  &&  “ (i <= (j + 1 )) ” 
  &&  “ (j < n) ” 
  &&  “ ((i - start ) = ((n - 1 ) - j )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i - start ))) -> ((Znth ((start + k_2 )) (l) (0)) = (Znth (((n - 1 ) - k_2 )) (l) (0)))) ” 
  &&  “ ((result = 0) -> ~((pal_suffix start l ))) ”
  &&  (CharArray.full s (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> (i + 1 ))
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "result" ) )) # Int  |-> result)
  **  ((( &( "s" ) )) # Ptr  |-> s)
|--
  “ ((j - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition is_pal_suffix_safety_wit_10 := 
forall (l: (@list Z)) (s: Z) (result: Z) (j: Z) (i: Z) (n: Z) (start: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = (Znth j (app (l) ((cons (0) (nil)))) 0)) ” 
  &&  “ (result = 1) ” 
  &&  “ (i < j) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (start <= i) ” 
  &&  “ (i <= (j + 1 )) ” 
  &&  “ (j < n) ” 
  &&  “ ((i - start ) = ((n - 1 ) - j )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i - start ))) -> ((Znth ((start + k_2 )) (l) (0)) = (Znth (((n - 1 ) - k_2 )) (l) (0)))) ” 
  &&  “ ((result = 0) -> ~((pal_suffix start l ))) ”
  &&  (CharArray.full s (n + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> (i + 1 ))
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "result" ) )) # Int  |-> result)
  **  ((( &( "s" ) )) # Ptr  |-> s)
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
  &&  “ (n_pre < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n_pre) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (start_pre <= start_pre) ” 
  &&  “ (start_pre <= ((n_pre - 1 ) + 1 )) ” 
  &&  “ ((n_pre - 1 ) < n_pre) ” 
  &&  “ ((start_pre - start_pre ) = ((n_pre - 1 ) - (n_pre - 1 ) )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (start_pre - start_pre ))) -> ((Znth ((start_pre + k_2 )) (l) (0)) = (Znth (((n_pre - 1 ) - k_2 )) (l) (0)))) ” 
  &&  “ ((1 = 0) -> ~((pal_suffix start_pre l ))) ”
  &&  (CharArray.full s_pre (n_pre + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition is_pal_suffix_entail_wit_2_1 := 
forall (l: (@list Z)) (s: Z) (result: Z) (j: Z) (i: Z) (n: Z) (start: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) = (Znth j (app (l) ((cons (0) (nil)))) 0)) ” 
  &&  “ (result = 1) ” 
  &&  “ (i < j) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (start <= i) ” 
  &&  “ (i <= (j + 1 )) ” 
  &&  “ (j < n) ” 
  &&  “ ((i - start ) = ((n - 1 ) - j )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i - start ))) -> ((Znth ((start + k_2 )) (l) (0)) = (Znth (((n - 1 ) - k_2 )) (l) (0)))) ” 
  &&  “ ((result = 0) -> ~((pal_suffix start l ))) ”
  &&  (CharArray.full s (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= start) ” 
  &&  “ (start <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (start <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= ((j - 1 ) + 1 )) ” 
  &&  “ ((j - 1 ) < n) ” 
  &&  “ (((i + 1 ) - start ) = ((n - 1 ) - (j - 1 ) )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < ((i + 1 ) - start ))) -> ((Znth ((start + k_2 )) (l) (0)) = (Znth (((n - 1 ) - k_2 )) (l) (0)))) ” 
  &&  “ ((result = 0) -> ~((pal_suffix start l ))) ”
  &&  (CharArray.full s (n + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition is_pal_suffix_entail_wit_2_2 := 
forall (l: (@list Z)) (s: Z) (result: Z) (j: Z) (i: Z) (n: Z) (start: Z) ,
  “ ((Znth i (app (l) ((cons (0) (nil)))) 0) <> (Znth j (app (l) ((cons (0) (nil)))) 0)) ” 
  &&  “ (result = 1) ” 
  &&  “ (i < j) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (start <= i) ” 
  &&  “ (i <= (j + 1 )) ” 
  &&  “ (j < n) ” 
  &&  “ ((i - start ) = ((n - 1 ) - j )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i - start ))) -> ((Znth ((start + k_2 )) (l) (0)) = (Znth (((n - 1 ) - k_2 )) (l) (0)))) ” 
  &&  “ ((result = 0) -> ~((pal_suffix start l ))) ”
  &&  (CharArray.full s (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= start) ” 
  &&  “ (start <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (start <= i) ” 
  &&  “ (i <= (j + 1 )) ” 
  &&  “ (j < n) ” 
  &&  “ ((i - start ) = ((n - 1 ) - j )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i - start ))) -> ((Znth ((start + k_2 )) (l) (0)) = (Znth (((n - 1 ) - k_2 )) (l) (0)))) ” 
  &&  “ ((0 = 0) -> ~((pal_suffix start l ))) ”
  &&  (CharArray.full s (n + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition is_pal_suffix_return_wit_1 := 
forall (n_pre: Z) (start_pre: Z) (s_pre: Z) (l: (@list Z)) (s: Z) (result: Z) (j: Z) (i: Z) (n: Z) (start: Z) ,
  “ (i >= j) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (start <= i) ” 
  &&  “ (i <= (j + 1 )) ” 
  &&  “ (j < n) ” 
  &&  “ ((i - start ) = ((n - 1 ) - j )) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < (i - start ))) -> ((Znth ((start + k_3 )) (l) (0)) = (Znth (((n - 1 ) - k_3 )) (l) (0)))) ” 
  &&  “ ((result = 0) -> ~((pal_suffix start l ))) ”
  &&  (CharArray.full s (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  (“ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (result = 1) ” 
  &&  “ (pal_suffix start_pre l ) ”
  &&  (CharArray.full s_pre (n_pre + 1 ) (app (l) ((cons (0) (nil)))) ))
  ||
  (“ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (result = 0) ” 
  &&  “ ~((pal_suffix start_pre l )) ”
  &&  (CharArray.full s_pre (n_pre + 1 ) (app (l) ((cons (0) (nil)))) ))
.

Definition is_pal_suffix_return_wit_2 := 
forall (n_pre: Z) (start_pre: Z) (s_pre: Z) (l: (@list Z)) (s: Z) (result: Z) (j: Z) (i: Z) (n: Z) (start: Z) ,
  “ (result <> 1) ” 
  &&  “ (i < j) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (start <= i) ” 
  &&  “ (i <= (j + 1 )) ” 
  &&  “ (j < n) ” 
  &&  “ ((i - start ) = ((n - 1 ) - j )) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < (i - start ))) -> ((Znth ((start + k_3 )) (l) (0)) = (Znth (((n - 1 ) - k_3 )) (l) (0)))) ” 
  &&  “ ((result = 0) -> ~((pal_suffix start l ))) ”
  &&  (CharArray.full s (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  (“ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (result = 1) ” 
  &&  “ (pal_suffix start_pre l ) ”
  &&  (CharArray.full s_pre (n_pre + 1 ) (app (l) ((cons (0) (nil)))) ))
  ||
  (“ forall (k: Z) , (((0 <= k) /\ (k < n_pre)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (result = 0) ” 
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
forall (l: (@list Z)) (s: Z) (result: Z) (j: Z) (i: Z) (n: Z) (start: Z) ,
  “ (result = 1) ” 
  &&  “ (i < j) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (start <= i) ” 
  &&  “ (i <= (j + 1 )) ” 
  &&  “ (j < n) ” 
  &&  “ ((i - start ) = ((n - 1 ) - j )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i - start ))) -> ((Znth ((start + k_2 )) (l) (0)) = (Znth (((n - 1 ) - k_2 )) (l) (0)))) ” 
  &&  “ ((result = 0) -> ~((pal_suffix start l ))) ”
  &&  (CharArray.full s (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (result = 1) ” 
  &&  “ (i < j) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (start <= i) ” 
  &&  “ (i <= (j + 1 )) ” 
  &&  “ (j < n) ” 
  &&  “ ((i - start ) = ((n - 1 ) - j )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i - start ))) -> ((Znth ((start + k_2 )) (l) (0)) = (Znth (((n - 1 ) - k_2 )) (l) (0)))) ” 
  &&  “ ((result = 0) -> ~((pal_suffix start l ))) ”
  &&  (((s + (i * sizeof(CHAR) ) )) # Char  |-> (Znth i (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i s i 0 (n + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition is_pal_suffix_partial_solve_wit_2 := 
forall (l: (@list Z)) (s: Z) (result: Z) (j: Z) (i: Z) (n: Z) (start: Z) ,
  “ (result = 1) ” 
  &&  “ (i < j) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (start <= i) ” 
  &&  “ (i <= (j + 1 )) ” 
  &&  “ (j < n) ” 
  &&  “ ((i - start ) = ((n - 1 ) - j )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i - start ))) -> ((Znth ((start + k_2 )) (l) (0)) = (Znth (((n - 1 ) - k_2 )) (l) (0)))) ” 
  &&  “ ((result = 0) -> ~((pal_suffix start l ))) ”
  &&  (CharArray.full s (n + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (result = 1) ” 
  &&  “ (i < j) ” 
  &&  “ (0 <= start) ” 
  &&  “ (start <= n) ” 
  &&  “ (n < INT_MAX) ” 
  &&  “ ((Zlength (l)) = n) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (start <= i) ” 
  &&  “ (i <= (j + 1 )) ” 
  &&  “ (j < n) ” 
  &&  “ ((i - start ) = ((n - 1 ) - j )) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < (i - start ))) -> ((Znth ((start + k_2 )) (l) (0)) = (Znth (((n - 1 ) - k_2 )) (l) (0)))) ” 
  &&  “ ((result = 0) -> ~((pal_suffix start l ))) ”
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
forall (str_pre: Z) (len: Z) (l: (@list Z)) (best: Z) (i: Z) ,
  “ (best <> len) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (best = len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l ))) ”
  &&  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ False ”
.

Definition p010_make_palindrome_safety_wit_3 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (best: Z) (i: Z) ,
  “ (best = len) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best < i) ” 
  &&  “ (first_pal_suffix best l ) ”
  &&  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ False ”
.

Definition p010_make_palindrome_safety_wit_4 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (best: Z) (i: Z) (retval: Z) ,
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
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (best = len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l ))) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "ok" ) )) # Int  |-> retval)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p010_make_palindrome_safety_wit_5 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (best: Z) (i: Z) (retval: Z) ,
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
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (best = len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l ))) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "ok" ) )) # Int  |-> retval)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p010_make_palindrome_safety_wit_6 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (best: Z) (i: Z) (retval: Z) ,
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
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (best = len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l ))) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "ok" ) )) # Int  |-> retval)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ False ”
.

Definition p010_make_palindrome_safety_wit_7 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (best: Z) (i: Z) (retval: Z) ,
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
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (best = len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l ))) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "ok" ) )) # Int  |-> retval)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ False ”
.

Definition p010_make_palindrome_safety_wit_8 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (best: Z) (i: Z) ,
  “ (best <> len) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best < i) ” 
  &&  “ (first_pal_suffix best l ) ”
  &&  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p010_make_palindrome_safety_wit_9 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (best: Z) (i: Z) (retval: Z) ,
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
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (best = len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l ))) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p010_make_palindrome_safety_wit_10 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (best: Z) (i: Z) (retval: Z) ,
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
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (best = len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l ))) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p010_make_palindrome_safety_wit_11 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (best: Z) (i: Z) ,
  “ (best <> len) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (best = len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l ))) ”
  &&  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ False ”
.

Definition p010_make_palindrome_safety_wit_12 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (best: Z) (i: Z) ,
  “ (best = len) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best < i) ” 
  &&  “ (first_pal_suffix best l ) ”
  &&  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ False ”
.

Definition p010_make_palindrome_safety_wit_13 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (best: Z) (i: Z) ,
  “ (best = len) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (best = len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l ))) ”
  &&  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p010_make_palindrome_safety_wit_14 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (best: Z) ,
  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (first_pal_suffix best l ) ”
  &&  ((( &( "out_len" ) )) # Int  |->_)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ ((len + best ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (len + best )) ”
.

Definition p010_make_palindrome_safety_wit_15 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (best: Z) ,
  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (first_pal_suffix best l ) ”
  &&  ((( &( "arr_size" ) )) # Int  |->_)
  **  ((( &( "out_len" ) )) # Int  |-> (len + best ))
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (((len + best ) + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((len + best ) + 1 )) ”
.

Definition p010_make_palindrome_safety_wit_16 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (best: Z) ,
  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (first_pal_suffix best l ) ”
  &&  ((( &( "arr_size" ) )) # Int  |->_)
  **  ((( &( "out_len" ) )) # Int  |-> (len + best ))
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p010_make_palindrome_safety_wit_17 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (best: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (first_pal_suffix best l ) ”
  &&  ((( &( "ii" ) )) # Int  |->_)
  **  (CharArray.undef_full retval ((len + best ) + 1 ) )
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "arr_size" ) )) # Int  |-> ((len + best ) + 1 ))
  **  ((( &( "out_len" ) )) # Int  |-> (len + best ))
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p010_make_palindrome_safety_wit_18 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (out_l: (@list Z)) (ii: Z) (best: Z) (arr_size: Z) (out: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (0 <= arr_size) ” 
  &&  “ (ii < len) ” 
  &&  “ (out <> 0) ” 
  &&  “ (arr_size = ((len + best ) + 1 )) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= ii) ” 
  &&  “ (ii <= len) ” 
  &&  “ (ii < arr_size) ” 
  &&  “ (first_pal_suffix best l ) ”
  &&  (CharArray.full out arr_size (replace_Znth (ii) ((Znth ii (app (l) ((cons (0) (nil)))) 0)) (out_l)) )
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "ii" ) )) # Int  |-> ii)
|--
  “ ((ii + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (ii + 1 )) ”
.

Definition p010_make_palindrome_safety_wit_19 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (out_l: (@list Z)) (ii: Z) (best: Z) (arr_size: Z) (out: Z) ,
  “ (ii >= len) ” 
  &&  “ (out <> 0) ” 
  &&  “ (arr_size = ((len + best ) + 1 )) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= ii) ” 
  &&  “ (ii <= len) ” 
  &&  “ (ii < arr_size) ” 
  &&  “ (first_pal_suffix best l ) ”
  &&  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "ii" ) )) # Int  |-> ii)
  **  (CharArray.full out arr_size out_l )
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p010_make_palindrome_safety_wit_20 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (out_l: (@list Z)) (k_2: Z) (best: Z) (arr_size: Z) (out: Z) ,
  “ (k_2 >= best) ” 
  &&  “ (out <> 0) ” 
  &&  “ (arr_size = ((len + best ) + 1 )) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= k_2) ” 
  &&  “ (k_2 < best) ” 
  &&  “ (0 <= ((best - 1 ) - k_2 )) ” 
  &&  “ (((best - 1 ) - k_2 ) < (len + 1 )) ” 
  &&  “ ((len + k_2 ) < arr_size) ” 
  &&  “ (k_2 <= best) ” 
  &&  “ (first_pal_suffix best l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (out_l) (0)) = (Znth (j) (l) (0)))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_2)) -> ((Znth ((len + j_2 )) (out_l) (0)) = (Znth (((best - 1 ) - j_2 )) (l) (0)))) ”
  &&  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  (CharArray.full out arr_size out_l )
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ False ”
.

Definition p010_make_palindrome_safety_wit_21 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (out_l: (@list Z)) (k: Z) (best: Z) (arr_size: Z) (out: Z) ,
  “ (k < best) ” 
  &&  “ (out <> 0) ” 
  &&  “ (arr_size = ((len + best ) + 1 )) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < best) ” 
  &&  “ (0 <= ((best - 1 ) - k )) ” 
  &&  “ (((best - 1 ) - k ) < (len + 1 )) ” 
  &&  “ ((len + k ) < arr_size) ” 
  &&  “ (k <= best) ” 
  &&  “ (first_pal_suffix best l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (out_l) (0)) = (Znth (j) (l) (0)))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth ((len + j_2 )) (out_l) (0)) = (Znth (((best - 1 ) - j_2 )) (l) (0)))) ”
  &&  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full out arr_size out_l )
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ ((len + k ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (len + k )) ”
.

Definition p010_make_palindrome_safety_wit_22 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (out_l: (@list Z)) (k: Z) (best: Z) (arr_size: Z) (out: Z) ,
  “ (k < best) ” 
  &&  “ (out <> 0) ” 
  &&  “ (arr_size = ((len + best ) + 1 )) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < best) ” 
  &&  “ (0 <= ((best - 1 ) - k )) ” 
  &&  “ (((best - 1 ) - k ) < (len + 1 )) ” 
  &&  “ ((len + k ) < arr_size) ” 
  &&  “ (k <= best) ” 
  &&  “ (first_pal_suffix best l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (out_l) (0)) = (Znth (j) (l) (0)))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth ((len + j_2 )) (out_l) (0)) = (Znth (((best - 1 ) - j_2 )) (l) (0)))) ”
  &&  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (CharArray.full out arr_size out_l )
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (((best - 1 ) - k ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((best - 1 ) - k )) ”
.

Definition p010_make_palindrome_safety_wit_23 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (out_l: (@list Z)) (k_2: Z) (best: Z) (arr_size: Z) (out: Z) ,
  “ (k_2 < best) ” 
  &&  “ (out <> 0) ” 
  &&  “ (arr_size = ((len + best ) + 1 )) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= k_2) ” 
  &&  “ (k_2 < best) ” 
  &&  “ (0 <= ((best - 1 ) - k_2 )) ” 
  &&  “ (((best - 1 ) - k_2 ) < (len + 1 )) ” 
  &&  “ ((len + k_2 ) < arr_size) ” 
  &&  “ (k_2 <= best) ” 
  &&  “ (first_pal_suffix best l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (out_l) (0)) = (Znth (j) (l) (0)))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_2)) -> ((Znth ((len + j_2 )) (out_l) (0)) = (Znth (((best - 1 ) - j_2 )) (l) (0)))) ”
  &&  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  (CharArray.full out arr_size out_l )
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ ((best - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (best - 1 )) ”
.

Definition p010_make_palindrome_safety_wit_24 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (out_l: (@list Z)) (k_2: Z) (best: Z) (arr_size: Z) (out: Z) ,
  “ (k_2 < best) ” 
  &&  “ (out <> 0) ” 
  &&  “ (arr_size = ((len + best ) + 1 )) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= k_2) ” 
  &&  “ (k_2 < best) ” 
  &&  “ (0 <= ((best - 1 ) - k_2 )) ” 
  &&  “ (((best - 1 ) - k_2 ) < (len + 1 )) ” 
  &&  “ ((len + k_2 ) < arr_size) ” 
  &&  “ (k_2 <= best) ” 
  &&  “ (first_pal_suffix best l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (out_l) (0)) = (Znth (j) (l) (0)))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_2)) -> ((Znth ((len + j_2 )) (out_l) (0)) = (Znth (((best - 1 ) - j_2 )) (l) (0)))) ”
  &&  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "k" ) )) # Int  |-> k_2)
  **  (CharArray.full out arr_size out_l )
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p010_make_palindrome_safety_wit_25 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (out_l: (@list Z)) (k: Z) (best: Z) (arr_size: Z) (out: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (0 <= arr_size) ” 
  &&  “ (k < best) ” 
  &&  “ (out <> 0) ” 
  &&  “ (arr_size = ((len + best ) + 1 )) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (0 <= k) ” 
  &&  “ (k < best) ” 
  &&  “ (0 <= ((best - 1 ) - k )) ” 
  &&  “ (((best - 1 ) - k ) < (len + 1 )) ” 
  &&  “ ((len + k ) < arr_size) ” 
  &&  “ (k <= best) ” 
  &&  “ (first_pal_suffix best l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (out_l) (0)) = (Znth (j) (l) (0)))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k)) -> ((Znth ((len + j_2 )) (out_l) (0)) = (Znth (((best - 1 ) - j_2 )) (l) (0)))) ”
  &&  (CharArray.full out arr_size (replace_Znth ((len + k )) ((Znth ((best - 1 ) - k ) (app (l) ((cons (0) (nil)))) 0)) (out_l)) )
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "arr_size" ) )) # Int  |-> arr_size)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "k" ) )) # Int  |-> k)
|--
  “ ((k + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (k + 1 )) ”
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
  **  ((( &( "n" ) )) # Int  |-> retval)
|--
  (“ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (0 <= retval) ” 
  &&  “ (retval < 0) ” 
  &&  “ (first_pal_suffix retval l ) ”
  &&  ((( &( "n" ) )) # Int  |-> len)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) ))
  ||
  (“ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (retval = len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < 0)) -> ~((pal_suffix t l ))) ”
  &&  ((( &( "n" ) )) # Int  |-> len)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) ))
.

Definition p010_make_palindrome_entail_wit_2_1 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (best: Z) (i: Z) (retval: Z) ,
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
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (best = len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l ))) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  (“ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < (i + 1 )) ” 
  &&  “ (first_pal_suffix i l ) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) ))
  ||
  (“ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (i = len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < (i + 1 ))) -> ~((pal_suffix t l ))) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) ))
.

Definition p010_make_palindrome_entail_wit_2_2 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (best: Z) (i: Z) (retval: Z) ,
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
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (best = len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l ))) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  (“ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best < (i + 1 )) ” 
  &&  “ (first_pal_suffix best l ) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) ))
  ||
  (“ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (best = len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < (i + 1 ))) -> ~((pal_suffix t l ))) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) ))
.

Definition p010_make_palindrome_entail_wit_2_3 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (best: Z) (i: Z) ,
  “ (best <> len) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best < i) ” 
  &&  “ (first_pal_suffix best l ) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  (“ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best < (i + 1 )) ” 
  &&  “ (first_pal_suffix best l ) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) ))
  ||
  (“ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (best = len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < (i + 1 ))) -> ~((pal_suffix t l ))) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) ))
.

Definition p010_make_palindrome_entail_wit_3_1 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (best: Z) (i: Z) ,
  “ (best = len) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (best = len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l ))) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (first_pal_suffix 0 l ) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p010_make_palindrome_entail_wit_3_2 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (best: Z) (i: Z) ,
  “ (best <> len) ” 
  &&  “ (i >= len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= best) ” 
  &&  “ (best < i) ” 
  &&  “ (first_pal_suffix best l ) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (first_pal_suffix best l ) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p010_make_palindrome_entail_wit_4 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (best: Z) (retval: Z) ,
  “ (retval <> 0) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (first_pal_suffix best l ) ”
  &&  (CharArray.undef_full retval ((len + best ) + 1 ) )
  **  ((( &( "out_len" ) )) # Int  |-> (len + best ))
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  EX (out_l: (@list Z)) ,
  “ (retval <> 0) ” 
  &&  “ (((len + best ) + 1 ) = ((len + best ) + 1 )) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (0 < ((len + best ) + 1 )) ” 
  &&  “ (first_pal_suffix best l ) ”
  &&  (CharArray.full retval ((len + best ) + 1 ) out_l )
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p010_make_palindrome_entail_wit_5 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (ii: Z) (best: Z) (arr_size: Z) (out: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (0 <= arr_size) ” 
  &&  “ (ii < len) ” 
  &&  “ (out <> 0) ” 
  &&  “ (arr_size = ((len + best ) + 1 )) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= ii) ” 
  &&  “ (ii <= len) ” 
  &&  “ (ii < arr_size) ” 
  &&  “ (first_pal_suffix best l ) ”
  &&  (CharArray.full out arr_size (replace_Znth (ii) ((Znth ii (app (l) ((cons (0) (nil)))) 0)) (out_l_2)) )
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  EX (out_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (arr_size = ((len + best ) + 1 )) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (ii + 1 )) ” 
  &&  “ ((ii + 1 ) <= len) ” 
  &&  “ ((ii + 1 ) < arr_size) ” 
  &&  “ (first_pal_suffix best l ) ”
  &&  (CharArray.full out arr_size out_l )
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p010_make_palindrome_entail_wit_6 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (ii: Z) (best: Z) (arr_size: Z) (out: Z) ,
  “ (ii >= len) ” 
  &&  “ (out <> 0) ” 
  &&  “ (arr_size = ((len + best ) + 1 )) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (0 <= ii) ” 
  &&  “ (ii <= len) ” 
  &&  “ (ii < arr_size) ” 
  &&  “ (first_pal_suffix best l ) ”
  &&  ((( &( "ii" ) )) # Int  |-> ii)
  **  (CharArray.full out arr_size out_l_2 )
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  EX (out_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (arr_size = ((len + best ) + 1 )) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 < best) ” 
  &&  “ (0 <= ((best - 1 ) - 0 )) ” 
  &&  “ (((best - 1 ) - 0 ) < (len + 1 )) ” 
  &&  “ ((len + 0 ) < arr_size) ” 
  &&  “ (0 <= best) ” 
  &&  “ (first_pal_suffix best l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (out_l) (0)) = (Znth (j) (l) (0)))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < 0)) -> ((Znth ((len + j_2 )) (out_l) (0)) = (Znth (((best - 1 ) - j_2 )) (l) (0)))) ”
  &&  (CharArray.full out arr_size out_l )
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p010_make_palindrome_entail_wit_7 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (out_l_2: (@list Z)) (k_2: Z) (best: Z) (arr_size: Z) (out: Z) ,
  “ (0 <= (len + 1 )) ” 
  &&  “ (0 <= arr_size) ” 
  &&  “ (k_2 < best) ” 
  &&  “ (out <> 0) ” 
  &&  “ (arr_size = ((len + best ) + 1 )) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= k_2) ” 
  &&  “ (k_2 < best) ” 
  &&  “ (0 <= ((best - 1 ) - k_2 )) ” 
  &&  “ (((best - 1 ) - k_2 ) < (len + 1 )) ” 
  &&  “ ((len + k_2 ) < arr_size) ” 
  &&  “ (k_2 <= best) ” 
  &&  “ (first_pal_suffix best l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (out_l_2) (0)) = (Znth (j) (l) (0)))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_2)) -> ((Znth ((len + j_2 )) (out_l_2) (0)) = (Znth (((best - 1 ) - j_2 )) (l) (0)))) ”
  &&  (CharArray.full out arr_size (replace_Znth ((len + k_2 )) ((Znth ((best - 1 ) - k_2 ) (app (l) ((cons (0) (nil)))) 0)) (out_l_2)) )
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  EX (out_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (arr_size = ((len + best ) + 1 )) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (k_2 + 1 )) ” 
  &&  “ ((k_2 + 1 ) < best) ” 
  &&  “ (0 <= ((best - 1 ) - (k_2 + 1 ) )) ” 
  &&  “ (((best - 1 ) - (k_2 + 1 ) ) < (len + 1 )) ” 
  &&  “ ((len + (k_2 + 1 ) ) < arr_size) ” 
  &&  “ ((k_2 + 1 ) <= best) ” 
  &&  “ (first_pal_suffix best l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (out_l) (0)) = (Znth (j) (l) (0)))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < (k_2 + 1 ))) -> ((Znth ((len + j_2 )) (out_l) (0)) = (Znth (((best - 1 ) - j_2 )) (l) (0)))) ”
  &&  (CharArray.full out arr_size out_l )
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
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
forall (str_pre: Z) (len: Z) (l: (@list Z)) (best: Z) (i: Z) ,
  “ (best = len) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (best = len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l ))) ”
  &&  ((( &( "ok" ) )) # Int  |->_)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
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
forall (str_pre: Z) (len: Z) (l: (@list Z)) (best: Z) (i: Z) ,
  “ (best = len) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (best = len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l ))) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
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
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (best = len) ” 
  &&  “ forall (t: Z) , (((0 <= t) /\ (t < i)) -> ~((pal_suffix t l ))) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p010_make_palindrome_partial_solve_wit_2 := p010_make_palindrome_partial_solve_wit_2_pure -> p010_make_palindrome_partial_solve_wit_2_aux.

Definition p010_make_palindrome_partial_solve_wit_3_pure := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (best: Z) ,
  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (first_pal_suffix best l ) ”
  &&  ((( &( "out" ) )) # Ptr  |->_)
  **  ((( &( "arr_size" ) )) # Int  |-> ((len + best ) + 1 ))
  **  ((( &( "out_len" ) )) # Int  |-> (len + best ))
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (((len + best ) + 1 ) > 0) ”
.

Definition p010_make_palindrome_partial_solve_wit_3_aux := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (best: Z) ,
  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (first_pal_suffix best l ) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (((len + best ) + 1 ) > 0) ” 
  &&  “ (0 <= (len + 1 )) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (first_pal_suffix best l ) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p010_make_palindrome_partial_solve_wit_3 := p010_make_palindrome_partial_solve_wit_3_pure -> p010_make_palindrome_partial_solve_wit_3_aux.

Definition p010_make_palindrome_partial_solve_wit_4 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (out_l: (@list Z)) (ii: Z) (best: Z) (arr_size: Z) (out: Z) ,
  “ (ii < len) ” 
  &&  “ (out <> 0) ” 
  &&  “ (arr_size = ((len + best ) + 1 )) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= ii) ” 
  &&  “ (ii <= len) ” 
  &&  “ (ii < arr_size) ” 
  &&  “ (first_pal_suffix best l ) ”
  &&  (CharArray.full out arr_size out_l )
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= arr_size) ” 
  &&  “ (ii < len) ” 
  &&  “ (out <> 0) ” 
  &&  “ (arr_size = ((len + best ) + 1 )) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= ii) ” 
  &&  “ (ii <= len) ” 
  &&  “ (ii < arr_size) ” 
  &&  “ (first_pal_suffix best l ) ”
  &&  (((str_pre + (ii * sizeof(CHAR) ) )) # Char  |-> (Znth ii (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i str_pre ii 0 (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out arr_size out_l )
.

Definition p010_make_palindrome_partial_solve_wit_5 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (out_l: (@list Z)) (ii: Z) (best: Z) (arr_size: Z) (out: Z) ,
  “ (0 <= arr_size) ” 
  &&  “ (ii < len) ” 
  &&  “ (out <> 0) ” 
  &&  “ (arr_size = ((len + best ) + 1 )) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= ii) ” 
  &&  “ (ii <= len) ” 
  &&  “ (ii < arr_size) ” 
  &&  “ (first_pal_suffix best l ) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out arr_size out_l )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (0 <= arr_size) ” 
  &&  “ (ii < len) ” 
  &&  “ (out <> 0) ” 
  &&  “ (arr_size = ((len + best ) + 1 )) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= ii) ” 
  &&  “ (ii <= len) ” 
  &&  “ (ii < arr_size) ” 
  &&  “ (first_pal_suffix best l ) ”
  &&  (((out + (ii * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.missing_i out ii 0 arr_size out_l )
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
.

Definition p010_make_palindrome_partial_solve_wit_6 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (out_l: (@list Z)) (k_2: Z) (best: Z) (arr_size: Z) (out: Z) ,
  “ (k_2 < best) ” 
  &&  “ (out <> 0) ” 
  &&  “ (arr_size = ((len + best ) + 1 )) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= k_2) ” 
  &&  “ (k_2 < best) ” 
  &&  “ (0 <= ((best - 1 ) - k_2 )) ” 
  &&  “ (((best - 1 ) - k_2 ) < (len + 1 )) ” 
  &&  “ ((len + k_2 ) < arr_size) ” 
  &&  “ (k_2 <= best) ” 
  &&  “ (first_pal_suffix best l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (out_l) (0)) = (Znth (j) (l) (0)))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_2)) -> ((Znth ((len + j_2 )) (out_l) (0)) = (Znth (((best - 1 ) - j_2 )) (l) (0)))) ”
  &&  (CharArray.full out arr_size out_l )
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
|--
  “ (0 <= arr_size) ” 
  &&  “ (k_2 < best) ” 
  &&  “ (out <> 0) ” 
  &&  “ (arr_size = ((len + best ) + 1 )) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= k_2) ” 
  &&  “ (k_2 < best) ” 
  &&  “ (0 <= ((best - 1 ) - k_2 )) ” 
  &&  “ (((best - 1 ) - k_2 ) < (len + 1 )) ” 
  &&  “ ((len + k_2 ) < arr_size) ” 
  &&  “ (k_2 <= best) ” 
  &&  “ (first_pal_suffix best l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (out_l) (0)) = (Znth (j) (l) (0)))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_2)) -> ((Znth ((len + j_2 )) (out_l) (0)) = (Znth (((best - 1 ) - j_2 )) (l) (0)))) ”
  &&  (((str_pre + (((best - 1 ) - k_2 ) * sizeof(CHAR) ) )) # Char  |-> (Znth ((best - 1 ) - k_2 ) (app (l) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i str_pre ((best - 1 ) - k_2 ) 0 (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out arr_size out_l )
.

Definition p010_make_palindrome_partial_solve_wit_7 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (out_l: (@list Z)) (k_2: Z) (best: Z) (arr_size: Z) (out: Z) ,
  “ (0 <= arr_size) ” 
  &&  “ (k_2 < best) ” 
  &&  “ (out <> 0) ” 
  &&  “ (arr_size = ((len + best ) + 1 )) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= k_2) ” 
  &&  “ (k_2 < best) ” 
  &&  “ (0 <= ((best - 1 ) - k_2 )) ” 
  &&  “ (((best - 1 ) - k_2 ) < (len + 1 )) ” 
  &&  “ ((len + k_2 ) < arr_size) ” 
  &&  “ (k_2 <= best) ” 
  &&  “ (first_pal_suffix best l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (out_l) (0)) = (Znth (j) (l) (0)))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_2)) -> ((Znth ((len + j_2 )) (out_l) (0)) = (Znth (((best - 1 ) - j_2 )) (l) (0)))) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full out arr_size out_l )
|--
  “ (0 <= (len + 1 )) ” 
  &&  “ (0 <= arr_size) ” 
  &&  “ (k_2 < best) ” 
  &&  “ (out <> 0) ” 
  &&  “ (arr_size = ((len + best ) + 1 )) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < (INT_MAX ÷ 2 )) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_10_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= k_2) ” 
  &&  “ (k_2 < best) ” 
  &&  “ (0 <= ((best - 1 ) - k_2 )) ” 
  &&  “ (((best - 1 ) - k_2 ) < (len + 1 )) ” 
  &&  “ ((len + k_2 ) < arr_size) ” 
  &&  “ (k_2 <= best) ” 
  &&  “ (first_pal_suffix best l ) ” 
  &&  “ forall (j: Z) , (((0 <= j) /\ (j < len)) -> ((Znth (j) (out_l) (0)) = (Znth (j) (l) (0)))) ” 
  &&  “ forall (j_2: Z) , (((0 <= j_2) /\ (j_2 < k_2)) -> ((Znth ((len + j_2 )) (out_l) (0)) = (Znth (((best - 1 ) - j_2 )) (l) (0)))) ”
  &&  (((out + ((len + k_2 ) * sizeof(CHAR) ) )) # Char  |->_)
  **  (CharArray.missing_i out (len + k_2 ) 0 arr_size out_l )
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) (nil)))) )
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
Axiom proof_of_is_pal_suffix_safety_wit_10 : is_pal_suffix_safety_wit_10.
Axiom proof_of_is_pal_suffix_entail_wit_1 : is_pal_suffix_entail_wit_1.
Axiom proof_of_is_pal_suffix_entail_wit_2_1 : is_pal_suffix_entail_wit_2_1.
Axiom proof_of_is_pal_suffix_entail_wit_2_2 : is_pal_suffix_entail_wit_2_2.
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
Axiom proof_of_p010_make_palindrome_entail_wit_2_1 : p010_make_palindrome_entail_wit_2_1.
Axiom proof_of_p010_make_palindrome_entail_wit_2_2 : p010_make_palindrome_entail_wit_2_2.
Axiom proof_of_p010_make_palindrome_entail_wit_2_3 : p010_make_palindrome_entail_wit_2_3.
Axiom proof_of_p010_make_palindrome_entail_wit_3_1 : p010_make_palindrome_entail_wit_3_1.
Axiom proof_of_p010_make_palindrome_entail_wit_3_2 : p010_make_palindrome_entail_wit_3_2.
Axiom proof_of_p010_make_palindrome_entail_wit_4 : p010_make_palindrome_entail_wit_4.
Axiom proof_of_p010_make_palindrome_entail_wit_5 : p010_make_palindrome_entail_wit_5.
Axiom proof_of_p010_make_palindrome_entail_wit_6 : p010_make_palindrome_entail_wit_6.
Axiom proof_of_p010_make_palindrome_entail_wit_7 : p010_make_palindrome_entail_wit_7.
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

End VC_Correct.
