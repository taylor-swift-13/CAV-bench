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
Require Import p082_prime_length.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.

(*----- Function p082_prime_length -----*)

Definition p082_prime_length_safety_wit_1 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval = len)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH3 : (0 <= len)) (PreH4 : (len <= 2147302921)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_82_pre l )) (PreH7 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p082_prime_length_safety_wit_2 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval < 2)) (PreH2 : (retval = len)) (PreH3 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH4 : (0 <= len)) (PreH5 : (len <= 2147302921)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_82_pre l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p082_prime_length_safety_wit_3 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval >= 2)) (PreH2 : (retval = len)) (PreH3 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH4 : (0 <= len)) (PreH5 : (len <= 2147302921)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_82_pre l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p082_prime_length_safety_wit_4 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (PreH1 : ((Zlength (l)) = len)) (PreH2 : (problem_82_pre l )) (PreH3 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH4 : (2 <= len)) (PreH5 : (len <= 2147302921)) (PreH6 : (2 <= i)) (PreH7 : (i <= 46340)) (PreH8 : (prime_prefix i len )) ,
  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ ((i * i ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i * i )) ”
.

Definition p082_prime_length_safety_wit_5 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (PreH1 : ((i * i ) <= len)) (PreH2 : ((Zlength (l)) = len)) (PreH3 : (problem_82_pre l )) (PreH4 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH5 : (2 <= len)) (PreH6 : (len <= 2147302921)) (PreH7 : (2 <= i)) (PreH8 : (i <= 46340)) (PreH9 : (prime_prefix i len )) ,
  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ ((len <> (INT_MIN)) \/ (i <> (-1))) ” 
  &&  “ (i <> 0) ”
.

Definition p082_prime_length_safety_wit_6 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (PreH1 : ((i * i ) <= len)) (PreH2 : ((Zlength (l)) = len)) (PreH3 : (problem_82_pre l )) (PreH4 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH5 : (2 <= len)) (PreH6 : (len <= 2147302921)) (PreH7 : (2 <= i)) (PreH8 : (i <= 46340)) (PreH9 : (prime_prefix i len )) ,
  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p082_prime_length_safety_wit_7 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (PreH1 : ((len % ( i ) ) = 0)) (PreH2 : ((i * i ) <= len)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_82_pre l )) (PreH5 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH6 : (2 <= len)) (PreH7 : (len <= 2147302921)) (PreH8 : (2 <= i)) (PreH9 : (i <= 46340)) (PreH10 : (prime_prefix i len )) ,
  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p082_prime_length_safety_wit_8 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (PreH1 : ((len % ( i ) ) <> 0)) (PreH2 : ((i * i ) <= len)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_82_pre l )) (PreH5 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH6 : (2 <= len)) (PreH7 : (len <= 2147302921)) (PreH8 : (2 <= i)) (PreH9 : (i <= 46340)) (PreH10 : (prime_prefix i len )) ,
  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p082_prime_length_safety_wit_9 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (PreH1 : ((i * i ) > len)) (PreH2 : ((Zlength (l)) = len)) (PreH3 : (problem_82_pre l )) (PreH4 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH5 : (2 <= len)) (PreH6 : (len <= 2147302921)) (PreH7 : (2 <= i)) (PreH8 : (i <= 46340)) (PreH9 : (prime_prefix i len )) ,
  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p082_prime_length_entail_wit_1 := 
(
forall (str_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval >= 2)) (PreH2 : (retval = len)) (PreH3 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH4 : (0 <= len)) (PreH5 : (len <= 2147302921)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_82_pre l )) (PreH8 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
|--
  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_82_pre l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (2 <= len) ” 
  &&  “ (len <= 2147302921) ” 
  &&  “ (2 <= 2) ” 
  &&  “ (2 <= 46340) ” 
  &&  “ (prime_prefix 2 len ) ”
  &&  ((( &( "n" ) )) # Int  |-> len)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval >= 2)) (PreH2 : (retval = len)) (PreH3 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH4 : (0 <= len)) (PreH5 : (len <= 2147302921)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_82_pre l )) (PreH8 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  TT && emp 
|--
  “ (prime_prefix 2 len ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  emp
).

Definition p082_prime_length_entail_wit_1_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval >= 2)) (PreH2 : (retval = len)) (PreH3 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH4 : (0 <= len)) (PreH5 : (len <= 2147302921)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_82_pre l )) (PreH8 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  (prime_prefix 2 len )
.

Definition p082_prime_length_entail_wit_1_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval >= 2)) (PreH2 : (retval = len)) (PreH3 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH4 : (0 <= len)) (PreH5 : (len <= 2147302921)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_82_pre l )) (PreH8 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))
.

Definition p082_prime_length_entail_wit_2 := 
(
forall (str_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (PreH1 : ((len % ( i ) ) <> 0)) (PreH2 : ((i * i ) <= len)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_82_pre l )) (PreH5 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH6 : (2 <= len)) (PreH7 : (len <= 2147302921)) (PreH8 : (2 <= i)) (PreH9 : (i <= 46340)) (PreH10 : (prime_prefix i len )) ,
  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_82_pre l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (2 <= len) ” 
  &&  “ (len <= 2147302921) ” 
  &&  “ (2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= 46340) ” 
  &&  “ (prime_prefix (i + 1 ) len ) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (i: Z) (PreH1 : ((len % ( i ) ) <> 0)) (PreH2 : ((i * i ) <= len)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_82_pre l )) (PreH5 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH6 : (2 <= len)) (PreH7 : (len <= 2147302921)) (PreH8 : (2 <= i)) (PreH9 : (i <= 46340)) (PreH10 : (prime_prefix i len )) ,
  TT && emp 
|--
  “ (prime_prefix (i + 1 ) len ) ”
  &&  emp
).

Definition p082_prime_length_entail_wit_2_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (i: Z) (PreH1 : ((len % ( i ) ) <> 0)) (PreH2 : ((i * i ) <= len)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_82_pre l )) (PreH5 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH6 : (2 <= len)) (PreH7 : (len <= 2147302921)) (PreH8 : (2 <= i)) (PreH9 : (i <= 46340)) (PreH10 : (prime_prefix i len )) ,
  (prime_prefix (i + 1 ) len )
.

Definition p082_prime_length_return_wit_1 := 
(
forall (str_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (PreH1 : ((i * i ) > len)) (PreH2 : ((Zlength (l)) = len)) (PreH3 : (problem_82_pre l )) (PreH4 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH5 : (2 <= len)) (PreH6 : (len <= 2147302921)) (PreH7 : (2 <= i)) (PreH8 : (i <= 46340)) (PreH9 : (prime_prefix i len )) ,
  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (1 = 1) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (problem_82_spec l 1 ) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (i: Z) (PreH1 : ((i * i ) > len)) (PreH2 : ((Zlength (l)) = len)) (PreH3 : (problem_82_pre l )) (PreH4 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH5 : (2 <= len)) (PreH6 : (len <= 2147302921)) (PreH7 : (2 <= i)) (PreH8 : (i <= 46340)) (PreH9 : (prime_prefix i len )) ,
  TT && emp 
|--
  “ (problem_82_spec l 1 ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  emp
).

Definition p082_prime_length_return_wit_1_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (i: Z) (PreH1 : ((i * i ) > len)) (PreH2 : ((Zlength (l)) = len)) (PreH3 : (problem_82_pre l )) (PreH4 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH5 : (2 <= len)) (PreH6 : (len <= 2147302921)) (PreH7 : (2 <= i)) (PreH8 : (i <= 46340)) (PreH9 : (prime_prefix i len )) ,
  (problem_82_spec l 1 )
.

Definition p082_prime_length_return_wit_1_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (i: Z) (PreH1 : ((i * i ) > len)) (PreH2 : ((Zlength (l)) = len)) (PreH3 : (problem_82_pre l )) (PreH4 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH5 : (2 <= len)) (PreH6 : (len <= 2147302921)) (PreH7 : (2 <= i)) (PreH8 : (i <= 46340)) (PreH9 : (prime_prefix i len )) ,
  forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))
.

Definition p082_prime_length_return_wit_2 := 
(
forall (str_pre: Z) (len: Z) (l: (@list Z)) (i: Z) (PreH1 : ((len % ( i ) ) = 0)) (PreH2 : ((i * i ) <= len)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_82_pre l )) (PreH5 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH6 : (2 <= len)) (PreH7 : (len <= 2147302921)) (PreH8 : (2 <= i)) (PreH9 : (i <= 46340)) (PreH10 : (prime_prefix i len )) ,
  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 = 0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (problem_82_spec l 0 ) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (i: Z) (PreH1 : ((len % ( i ) ) = 0)) (PreH2 : ((i * i ) <= len)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_82_pre l )) (PreH5 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH6 : (2 <= len)) (PreH7 : (len <= 2147302921)) (PreH8 : (2 <= i)) (PreH9 : (i <= 46340)) (PreH10 : (prime_prefix i len )) ,
  TT && emp 
|--
  “ (problem_82_spec l 0 ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  emp
).

Definition p082_prime_length_return_wit_2_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (i: Z) (PreH1 : ((len % ( i ) ) = 0)) (PreH2 : ((i * i ) <= len)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_82_pre l )) (PreH5 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH6 : (2 <= len)) (PreH7 : (len <= 2147302921)) (PreH8 : (2 <= i)) (PreH9 : (i <= 46340)) (PreH10 : (prime_prefix i len )) ,
  (problem_82_spec l 0 )
.

Definition p082_prime_length_return_wit_2_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (i: Z) (PreH1 : ((len % ( i ) ) = 0)) (PreH2 : ((i * i ) <= len)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_82_pre l )) (PreH5 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH6 : (2 <= len)) (PreH7 : (len <= 2147302921)) (PreH8 : (2 <= i)) (PreH9 : (i <= 46340)) (PreH10 : (prime_prefix i len )) ,
  forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))
.

Definition p082_prime_length_return_wit_3 := 
(
forall (str_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval < 2)) (PreH2 : (retval = len)) (PreH3 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH4 : (0 <= len)) (PreH5 : (len <= 2147302921)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_82_pre l )) (PreH8 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 = 0) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (problem_82_spec l 0 ) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval < 2)) (PreH2 : (retval = len)) (PreH3 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH4 : (0 <= len)) (PreH5 : (len <= 2147302921)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_82_pre l )) (PreH8 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  TT && emp 
|--
  “ (problem_82_spec l 0 ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  emp
).

Definition p082_prime_length_return_wit_3_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval < 2)) (PreH2 : (retval = len)) (PreH3 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH4 : (0 <= len)) (PreH5 : (len <= 2147302921)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_82_pre l )) (PreH8 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  (problem_82_spec l 0 )
.

Definition p082_prime_length_return_wit_3_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval < 2)) (PreH2 : (retval = len)) (PreH3 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH4 : (0 <= len)) (PreH5 : (len <= 2147302921)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_82_pre l )) (PreH8 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))
.

Definition p082_prime_length_partial_solve_wit_1_pure := 
(
forall (str_pre: Z) (len: Z) (l: (@list Z)) (PreH1 : (0 <= len)) (PreH2 : (len <= 2147302921)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_82_pre l )) (PreH5 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "n" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
) \/
(
forall (str_pre: Z) (len: Z) (l: (@list Z)) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (0 <= len)) (PreH3 : (len <= 2147302921)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_82_pre l )) (PreH6 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "n" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
).

Definition p082_prime_length_partial_solve_wit_1_pure_split_goal_1 := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (PreH1 : (0 <= (len + 1 ))) (PreH2 : (0 <= len)) (PreH3 : (len <= 2147302921)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_82_pre l )) (PreH6 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "n" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
.

Definition p082_prime_length_partial_solve_wit_1_aux := 
forall (str_pre: Z) (len: Z) (l: (@list Z)) (PreH1 : (0 <= len)) (PreH2 : (len <= 2147302921)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_82_pre l )) (PreH5 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len <= 2147302921) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_82_pre l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full str_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Definition p082_prime_length_partial_solve_wit_1 := p082_prime_length_partial_solve_wit_1_pure -> p082_prime_length_partial_solve_wit_1_aux.

Module Type VC_Correct.

Include char_array_Strategy_Correct.

Axiom proof_of_p082_prime_length_safety_wit_1 : p082_prime_length_safety_wit_1.
Axiom proof_of_p082_prime_length_safety_wit_2 : p082_prime_length_safety_wit_2.
Axiom proof_of_p082_prime_length_safety_wit_3 : p082_prime_length_safety_wit_3.
Axiom proof_of_p082_prime_length_safety_wit_4 : p082_prime_length_safety_wit_4.
Axiom proof_of_p082_prime_length_safety_wit_5 : p082_prime_length_safety_wit_5.
Axiom proof_of_p082_prime_length_safety_wit_6 : p082_prime_length_safety_wit_6.
Axiom proof_of_p082_prime_length_safety_wit_7 : p082_prime_length_safety_wit_7.
Axiom proof_of_p082_prime_length_safety_wit_8 : p082_prime_length_safety_wit_8.
Axiom proof_of_p082_prime_length_safety_wit_9 : p082_prime_length_safety_wit_9.
Axiom proof_of_p082_prime_length_entail_wit_1 : p082_prime_length_entail_wit_1.
Axiom proof_of_p082_prime_length_entail_wit_2 : p082_prime_length_entail_wit_2.
Axiom proof_of_p082_prime_length_return_wit_1 : p082_prime_length_return_wit_1.
Axiom proof_of_p082_prime_length_return_wit_2 : p082_prime_length_return_wit_2.
Axiom proof_of_p082_prime_length_return_wit_3 : p082_prime_length_return_wit_3.
Axiom proof_of_p082_prime_length_partial_solve_wit_1_pure : p082_prime_length_partial_solve_wit_1_pure.
Axiom proof_of_p082_prime_length_partial_solve_wit_1 : p082_prime_length_partial_solve_wit_1.

End VC_Correct.
