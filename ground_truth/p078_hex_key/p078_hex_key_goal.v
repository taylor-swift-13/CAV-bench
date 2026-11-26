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
Require Import p078_hex_key.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.

(*----- Function p078_hex_key -----*)

Definition p078_hex_key_safety_wit_1 := 
forall (num_pre: Z) (len: Z) (l: (@list Z)) (PreH1 : (0 <= len)) (PreH2 : (len < INT_MAX)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_78_pre l )) (PreH5 : (ascii_range l )) (PreH6 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) ,
  ((( &( "out" ) )) # Int  |->_)
  **  ((( &( "num" ) )) # Ptr  |-> num_pre)
  **  (CharArray.full num_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p078_hex_key_safety_wit_2 := 
forall (num_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval = len)) (PreH2 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_78_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "i" ) )) # Int  |->_)
  **  (CharArray.full num_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
  **  ((( &( "out" ) )) # Int  |-> 0)
  **  ((( &( "num" ) )) # Ptr  |-> num_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p078_hex_key_safety_wit_3 := 
forall (num_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (i: Z) (PreH1 : (i < len)) (PreH2 : (0 <= len)) (PreH3 : (len < INT_MAX)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_78_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : (0 <= out)) (PreH11 : (out <= i)) (PreH12 : (out = (count_prime_hex_upto (i) (l)))) ,
  (CharArray.full num_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "num" ) )) # Ptr  |-> num_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Int  |-> out)
|--
  “ (50 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 50) ”
.

Definition p078_hex_key_safety_wit_4 := 
forall (num_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 50)) (PreH2 : (i < len)) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_78_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= out)) (PreH12 : (out <= i)) (PreH13 : (out = (count_prime_hex_upto (i) (l)))) ,
  (CharArray.full num_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "num" ) )) # Ptr  |-> num_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Int  |-> out)
|--
  “ (51 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 51) ”
.

Definition p078_hex_key_safety_wit_5 := 
forall (num_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 51)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 50)) (PreH3 : (i < len)) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_78_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= out)) (PreH13 : (out <= i)) (PreH14 : (out = (count_prime_hex_upto (i) (l)))) ,
  (CharArray.full num_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "num" ) )) # Ptr  |-> num_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Int  |-> out)
|--
  “ (53 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 53) ”
.

Definition p078_hex_key_safety_wit_6 := 
forall (num_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 53)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 51)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 50)) (PreH4 : (i < len)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_78_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= out)) (PreH14 : (out <= i)) (PreH15 : (out = (count_prime_hex_upto (i) (l)))) ,
  (CharArray.full num_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "num" ) )) # Ptr  |-> num_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Int  |-> out)
|--
  “ (55 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 55) ”
.

Definition p078_hex_key_safety_wit_7 := 
forall (num_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 55)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 53)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 51)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 50)) (PreH5 : (i < len)) (PreH6 : (0 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_78_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= out)) (PreH15 : (out <= i)) (PreH16 : (out = (count_prime_hex_upto (i) (l)))) ,
  (CharArray.full num_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "num" ) )) # Ptr  |-> num_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Int  |-> out)
|--
  “ (66 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 66) ”
.

Definition p078_hex_key_safety_wit_8 := 
forall (num_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 66)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 55)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 53)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 51)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 50)) (PreH6 : (i < len)) (PreH7 : (0 <= len)) (PreH8 : (len < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_78_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= out)) (PreH16 : (out <= i)) (PreH17 : (out = (count_prime_hex_upto (i) (l)))) ,
  (CharArray.full num_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "num" ) )) # Ptr  |-> num_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Int  |-> out)
|--
  “ (68 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 68) ”
.

Definition p078_hex_key_safety_wit_9 := 
forall (num_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 66)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 55)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 53)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 51)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 50)) (PreH6 : (i < len)) (PreH7 : (0 <= len)) (PreH8 : (len < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_78_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= out)) (PreH16 : (out <= i)) (PreH17 : (out = (count_prime_hex_upto (i) (l)))) ,
  (CharArray.full num_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "num" ) )) # Ptr  |-> num_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Int  |-> out)
|--
  “ ((out + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out + 1 )) ”
.

Definition p078_hex_key_safety_wit_10 := 
forall (num_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 66)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 55)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 53)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 51)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 50)) (PreH6 : (i < len)) (PreH7 : (0 <= len)) (PreH8 : (len < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_78_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= out)) (PreH16 : (out <= i)) (PreH17 : (out = (count_prime_hex_upto (i) (l)))) ,
  (CharArray.full num_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "num" ) )) # Ptr  |-> num_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Int  |-> out)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p078_hex_key_safety_wit_11 := 
forall (num_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 53)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 51)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 50)) (PreH4 : (i < len)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_78_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= out)) (PreH14 : (out <= i)) (PreH15 : (out = (count_prime_hex_upto (i) (l)))) ,
  (CharArray.full num_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "num" ) )) # Ptr  |-> num_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Int  |-> out)
|--
  “ ((out + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out + 1 )) ”
.

Definition p078_hex_key_safety_wit_12 := 
forall (num_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 53)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 51)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 50)) (PreH4 : (i < len)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_78_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= out)) (PreH14 : (out <= i)) (PreH15 : (out = (count_prime_hex_upto (i) (l)))) ,
  (CharArray.full num_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "num" ) )) # Ptr  |-> num_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Int  |-> out)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p078_hex_key_safety_wit_13 := 
forall (num_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 50)) (PreH2 : (i < len)) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_78_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= out)) (PreH12 : (out <= i)) (PreH13 : (out = (count_prime_hex_upto (i) (l)))) ,
  (CharArray.full num_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "num" ) )) # Ptr  |-> num_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Int  |-> out)
|--
  “ ((out + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out + 1 )) ”
.

Definition p078_hex_key_safety_wit_14 := 
forall (num_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 50)) (PreH2 : (i < len)) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_78_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= out)) (PreH12 : (out <= i)) (PreH13 : (out = (count_prime_hex_upto (i) (l)))) ,
  (CharArray.full num_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "num" ) )) # Ptr  |-> num_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Int  |-> out)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p078_hex_key_safety_wit_15 := 
forall (num_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 51)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 50)) (PreH3 : (i < len)) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_78_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= out)) (PreH13 : (out <= i)) (PreH14 : (out = (count_prime_hex_upto (i) (l)))) ,
  (CharArray.full num_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "num" ) )) # Ptr  |-> num_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Int  |-> out)
|--
  “ ((out + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out + 1 )) ”
.

Definition p078_hex_key_safety_wit_16 := 
forall (num_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 51)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 50)) (PreH3 : (i < len)) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_78_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= out)) (PreH13 : (out <= i)) (PreH14 : (out = (count_prime_hex_upto (i) (l)))) ,
  (CharArray.full num_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "num" ) )) # Ptr  |-> num_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Int  |-> out)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p078_hex_key_safety_wit_17 := 
forall (num_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 55)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 53)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 51)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 50)) (PreH5 : (i < len)) (PreH6 : (0 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_78_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= out)) (PreH15 : (out <= i)) (PreH16 : (out = (count_prime_hex_upto (i) (l)))) ,
  (CharArray.full num_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "num" ) )) # Ptr  |-> num_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Int  |-> out)
|--
  “ ((out + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out + 1 )) ”
.

Definition p078_hex_key_safety_wit_18 := 
forall (num_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 55)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 53)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 51)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 50)) (PreH5 : (i < len)) (PreH6 : (0 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_78_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= out)) (PreH15 : (out <= i)) (PreH16 : (out = (count_prime_hex_upto (i) (l)))) ,
  (CharArray.full num_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "num" ) )) # Ptr  |-> num_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Int  |-> out)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p078_hex_key_safety_wit_19 := 
forall (num_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 68)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 66)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 55)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 53)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 51)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 50)) (PreH7 : (i < len)) (PreH8 : (0 <= len)) (PreH9 : (len < INT_MAX)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_78_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : (0 <= out)) (PreH17 : (out <= i)) (PreH18 : (out = (count_prime_hex_upto (i) (l)))) ,
  (CharArray.full num_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "num" ) )) # Ptr  |-> num_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Int  |-> out)
|--
  “ ((out + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out + 1 )) ”
.

Definition p078_hex_key_safety_wit_20 := 
forall (num_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 68)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 66)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 55)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 53)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 51)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 50)) (PreH7 : (i < len)) (PreH8 : (0 <= len)) (PreH9 : (len < INT_MAX)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_78_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : (0 <= out)) (PreH17 : (out <= i)) (PreH18 : (out = (count_prime_hex_upto (i) (l)))) ,
  (CharArray.full num_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "num" ) )) # Ptr  |-> num_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Int  |-> out)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p078_hex_key_safety_wit_21 := 
forall (num_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 66)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 55)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 53)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 51)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 50)) (PreH6 : (i < len)) (PreH7 : (0 <= len)) (PreH8 : (len < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_78_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= out)) (PreH16 : (out <= i)) (PreH17 : (out = (count_prime_hex_upto (i) (l)))) ,
  (CharArray.full num_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "num" ) )) # Ptr  |-> num_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Int  |-> (out + 1 ))
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p078_hex_key_safety_wit_22 := 
forall (num_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 53)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 51)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 50)) (PreH4 : (i < len)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_78_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= out)) (PreH14 : (out <= i)) (PreH15 : (out = (count_prime_hex_upto (i) (l)))) ,
  (CharArray.full num_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "num" ) )) # Ptr  |-> num_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Int  |-> (out + 1 ))
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p078_hex_key_safety_wit_23 := 
forall (num_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 50)) (PreH2 : (i < len)) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_78_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= out)) (PreH12 : (out <= i)) (PreH13 : (out = (count_prime_hex_upto (i) (l)))) ,
  (CharArray.full num_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "num" ) )) # Ptr  |-> num_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Int  |-> (out + 1 ))
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p078_hex_key_safety_wit_24 := 
forall (num_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 51)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 50)) (PreH3 : (i < len)) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_78_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= out)) (PreH13 : (out <= i)) (PreH14 : (out = (count_prime_hex_upto (i) (l)))) ,
  (CharArray.full num_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "num" ) )) # Ptr  |-> num_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Int  |-> (out + 1 ))
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p078_hex_key_safety_wit_25 := 
forall (num_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 55)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 53)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 51)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 50)) (PreH5 : (i < len)) (PreH6 : (0 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_78_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= out)) (PreH15 : (out <= i)) (PreH16 : (out = (count_prime_hex_upto (i) (l)))) ,
  (CharArray.full num_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "num" ) )) # Ptr  |-> num_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Int  |-> (out + 1 ))
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p078_hex_key_safety_wit_26 := 
forall (num_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 68)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 66)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 55)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 53)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 51)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 50)) (PreH7 : (i < len)) (PreH8 : (0 <= len)) (PreH9 : (len < INT_MAX)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_78_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : (0 <= out)) (PreH17 : (out <= i)) (PreH18 : (out = (count_prime_hex_upto (i) (l)))) ,
  (CharArray.full num_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "num" ) )) # Ptr  |-> num_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Int  |-> (out + 1 ))
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p078_hex_key_safety_wit_27 := 
forall (num_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 68)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 66)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 55)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 53)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 51)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 50)) (PreH7 : (i < len)) (PreH8 : (0 <= len)) (PreH9 : (len < INT_MAX)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_78_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : (0 <= out)) (PreH17 : (out <= i)) (PreH18 : (out = (count_prime_hex_upto (i) (l)))) ,
  (CharArray.full num_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "num" ) )) # Ptr  |-> num_pre)
  **  ((( &( "n" ) )) # Int  |-> len)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Int  |-> out)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p078_hex_key_entail_wit_1 := 
(
forall (num_pre: Z) (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval = len)) (PreH2 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_78_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  (CharArray.full num_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
  **  ((( &( "n" ) )) # Int  |-> retval)
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_78_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= len) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 = (count_prime_hex_upto (0) (l))) ”
  &&  ((( &( "n" ) )) # Int  |-> len)
  **  (CharArray.full num_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval = len)) (PreH2 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_78_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  TT && emp 
|--
  “ (0 = (count_prime_hex_upto (0) (l))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  emp
).

Definition p078_hex_key_entail_wit_1_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval = len)) (PreH2 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_78_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  (0 = (count_prime_hex_upto (0) (l)))
.

Definition p078_hex_key_entail_wit_1_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (retval: Z) (PreH1 : (retval = len)) (PreH2 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_78_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < len)) -> ((Znth (k_3) (l) (0)) <> 0))) ,
  forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))
.

Definition p078_hex_key_entail_wit_2_1 := 
(
forall (num_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 66)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 55)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 53)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 51)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 50)) (PreH6 : (i < len)) (PreH7 : (0 <= len)) (PreH8 : (len < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_78_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= out)) (PreH16 : (out <= i)) (PreH17 : (out = (count_prime_hex_upto (i) (l)))) ,
  (CharArray.full num_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_78_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= (out + 1 )) ” 
  &&  “ ((out + 1 ) <= (i + 1 )) ” 
  &&  “ ((out + 1 ) = (count_prime_hex_upto ((i + 1 )) (l))) ”
  &&  (CharArray.full num_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (out: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 66)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 55)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 53)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 51)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 50)) (PreH6 : (i < len)) (PreH7 : (0 <= len)) (PreH8 : (len < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_78_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= out)) (PreH16 : (out <= i)) (PreH17 : (out = (count_prime_hex_upto (i) (l)))) ,
  TT && emp 
|--
  “ ((out + 1 ) = (count_prime_hex_upto ((i + 1 )) (l))) ”
  &&  emp
).

Definition p078_hex_key_entail_wit_2_1_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (out: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 66)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 55)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 53)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 51)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 50)) (PreH6 : (i < len)) (PreH7 : (0 <= len)) (PreH8 : (len < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_78_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= out)) (PreH16 : (out <= i)) (PreH17 : (out = (count_prime_hex_upto (i) (l)))) ,
  ((out + 1 ) = (count_prime_hex_upto ((i + 1 )) (l)))
.

Definition p078_hex_key_entail_wit_2_2 := 
(
forall (num_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 53)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 51)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 50)) (PreH4 : (i < len)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_78_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= out)) (PreH14 : (out <= i)) (PreH15 : (out = (count_prime_hex_upto (i) (l)))) ,
  (CharArray.full num_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_78_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= (out + 1 )) ” 
  &&  “ ((out + 1 ) <= (i + 1 )) ” 
  &&  “ ((out + 1 ) = (count_prime_hex_upto ((i + 1 )) (l))) ”
  &&  (CharArray.full num_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (out: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 53)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 51)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 50)) (PreH4 : (i < len)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_78_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= out)) (PreH14 : (out <= i)) (PreH15 : (out = (count_prime_hex_upto (i) (l)))) ,
  TT && emp 
|--
  “ ((out + 1 ) = (count_prime_hex_upto ((i + 1 )) (l))) ”
  &&  emp
).

Definition p078_hex_key_entail_wit_2_2_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (out: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 53)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 51)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 50)) (PreH4 : (i < len)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_78_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= out)) (PreH14 : (out <= i)) (PreH15 : (out = (count_prime_hex_upto (i) (l)))) ,
  ((out + 1 ) = (count_prime_hex_upto ((i + 1 )) (l)))
.

Definition p078_hex_key_entail_wit_2_3 := 
(
forall (num_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 50)) (PreH2 : (i < len)) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_78_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= out)) (PreH12 : (out <= i)) (PreH13 : (out = (count_prime_hex_upto (i) (l)))) ,
  (CharArray.full num_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_78_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= (out + 1 )) ” 
  &&  “ ((out + 1 ) <= (i + 1 )) ” 
  &&  “ ((out + 1 ) = (count_prime_hex_upto ((i + 1 )) (l))) ”
  &&  (CharArray.full num_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (out: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 50)) (PreH2 : (i < len)) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_78_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= out)) (PreH12 : (out <= i)) (PreH13 : (out = (count_prime_hex_upto (i) (l)))) ,
  TT && emp 
|--
  “ ((out + 1 ) = (count_prime_hex_upto ((i + 1 )) (l))) ”
  &&  emp
).

Definition p078_hex_key_entail_wit_2_3_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (out: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 50)) (PreH2 : (i < len)) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_78_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= out)) (PreH12 : (out <= i)) (PreH13 : (out = (count_prime_hex_upto (i) (l)))) ,
  ((out + 1 ) = (count_prime_hex_upto ((i + 1 )) (l)))
.

Definition p078_hex_key_entail_wit_2_4 := 
(
forall (num_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 51)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 50)) (PreH3 : (i < len)) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_78_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= out)) (PreH13 : (out <= i)) (PreH14 : (out = (count_prime_hex_upto (i) (l)))) ,
  (CharArray.full num_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_78_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= (out + 1 )) ” 
  &&  “ ((out + 1 ) <= (i + 1 )) ” 
  &&  “ ((out + 1 ) = (count_prime_hex_upto ((i + 1 )) (l))) ”
  &&  (CharArray.full num_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (out: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 51)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 50)) (PreH3 : (i < len)) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_78_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= out)) (PreH13 : (out <= i)) (PreH14 : (out = (count_prime_hex_upto (i) (l)))) ,
  TT && emp 
|--
  “ ((out + 1 ) = (count_prime_hex_upto ((i + 1 )) (l))) ”
  &&  emp
).

Definition p078_hex_key_entail_wit_2_4_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (out: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 51)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 50)) (PreH3 : (i < len)) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_78_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= out)) (PreH13 : (out <= i)) (PreH14 : (out = (count_prime_hex_upto (i) (l)))) ,
  ((out + 1 ) = (count_prime_hex_upto ((i + 1 )) (l)))
.

Definition p078_hex_key_entail_wit_2_5 := 
(
forall (num_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 55)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 53)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 51)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 50)) (PreH5 : (i < len)) (PreH6 : (0 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_78_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= out)) (PreH15 : (out <= i)) (PreH16 : (out = (count_prime_hex_upto (i) (l)))) ,
  (CharArray.full num_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_78_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= (out + 1 )) ” 
  &&  “ ((out + 1 ) <= (i + 1 )) ” 
  &&  “ ((out + 1 ) = (count_prime_hex_upto ((i + 1 )) (l))) ”
  &&  (CharArray.full num_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (out: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 55)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 53)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 51)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 50)) (PreH5 : (i < len)) (PreH6 : (0 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_78_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= out)) (PreH15 : (out <= i)) (PreH16 : (out = (count_prime_hex_upto (i) (l)))) ,
  TT && emp 
|--
  “ ((out + 1 ) = (count_prime_hex_upto ((i + 1 )) (l))) ”
  &&  emp
).

Definition p078_hex_key_entail_wit_2_5_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (out: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 55)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 53)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 51)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 50)) (PreH5 : (i < len)) (PreH6 : (0 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_78_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= out)) (PreH15 : (out <= i)) (PreH16 : (out = (count_prime_hex_upto (i) (l)))) ,
  ((out + 1 ) = (count_prime_hex_upto ((i + 1 )) (l)))
.

Definition p078_hex_key_entail_wit_2_6 := 
(
forall (num_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 68)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 66)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 55)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 53)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 51)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 50)) (PreH7 : (i < len)) (PreH8 : (0 <= len)) (PreH9 : (len < INT_MAX)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_78_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : (0 <= out)) (PreH17 : (out <= i)) (PreH18 : (out = (count_prime_hex_upto (i) (l)))) ,
  (CharArray.full num_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_78_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= (out + 1 )) ” 
  &&  “ ((out + 1 ) <= (i + 1 )) ” 
  &&  “ ((out + 1 ) = (count_prime_hex_upto ((i + 1 )) (l))) ”
  &&  (CharArray.full num_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (out: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 68)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 66)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 55)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 53)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 51)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 50)) (PreH7 : (i < len)) (PreH8 : (0 <= len)) (PreH9 : (len < INT_MAX)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_78_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : (0 <= out)) (PreH17 : (out <= i)) (PreH18 : (out = (count_prime_hex_upto (i) (l)))) ,
  TT && emp 
|--
  “ ((out + 1 ) = (count_prime_hex_upto ((i + 1 )) (l))) ”
  &&  emp
).

Definition p078_hex_key_entail_wit_2_6_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (out: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) = 68)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 66)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 55)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 53)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 51)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 50)) (PreH7 : (i < len)) (PreH8 : (0 <= len)) (PreH9 : (len < INT_MAX)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_78_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : (0 <= out)) (PreH17 : (out <= i)) (PreH18 : (out = (count_prime_hex_upto (i) (l)))) ,
  ((out + 1 ) = (count_prime_hex_upto ((i + 1 )) (l)))
.

Definition p078_hex_key_entail_wit_2_7 := 
(
forall (num_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 68)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 66)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 55)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 53)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 51)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 50)) (PreH7 : (i < len)) (PreH8 : (0 <= len)) (PreH9 : (len < INT_MAX)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_78_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : (0 <= out)) (PreH17 : (out <= i)) (PreH18 : (out = (count_prime_hex_upto (i) (l)))) ,
  (CharArray.full num_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_78_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= len) ” 
  &&  “ (0 <= out) ” 
  &&  “ (out <= (i + 1 )) ” 
  &&  “ (out = (count_prime_hex_upto ((i + 1 )) (l))) ”
  &&  (CharArray.full num_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (out: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 68)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 66)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 55)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 53)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 51)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 50)) (PreH7 : (i < len)) (PreH8 : (0 <= len)) (PreH9 : (len < INT_MAX)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_78_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : (0 <= out)) (PreH17 : (out <= i)) (PreH18 : (out = (count_prime_hex_upto (i) (l)))) ,
  TT && emp 
|--
  “ (out = (count_prime_hex_upto ((i + 1 )) (l))) ”
  &&  emp
).

Definition p078_hex_key_entail_wit_2_7_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (out: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 68)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 66)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 55)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 53)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 51)) (PreH6 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 50)) (PreH7 : (i < len)) (PreH8 : (0 <= len)) (PreH9 : (len < INT_MAX)) (PreH10 : ((Zlength (l)) = len)) (PreH11 : (problem_78_pre l )) (PreH12 : (ascii_range l )) (PreH13 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH14 : (0 <= i)) (PreH15 : (i <= len)) (PreH16 : (0 <= out)) (PreH17 : (out <= i)) (PreH18 : (out = (count_prime_hex_upto (i) (l)))) ,
  (out = (count_prime_hex_upto ((i + 1 )) (l)))
.

Definition p078_hex_key_return_wit_1 := 
(
forall (num_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (i: Z) (PreH1 : (i >= len)) (PreH2 : (0 <= len)) (PreH3 : (len < INT_MAX)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_78_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : (0 <= out)) (PreH11 : (out <= i)) (PreH12 : (out = (count_prime_hex_upto (i) (l)))) ,
  (CharArray.full num_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (problem_78_spec l out ) ”
  &&  (CharArray.full num_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
) \/
(
forall (len: Z) (l: (@list Z)) (out: Z) (i: Z) (PreH1 : (i >= len)) (PreH2 : (0 <= len)) (PreH3 : (len < INT_MAX)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_78_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : (0 <= out)) (PreH11 : (out <= i)) (PreH12 : (out = (count_prime_hex_upto (i) (l)))) ,
  TT && emp 
|--
  “ (problem_78_spec l out ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
  &&  emp
).

Definition p078_hex_key_return_wit_1_split_goal_1 := 
forall (len: Z) (l: (@list Z)) (out: Z) (i: Z) (PreH1 : (i >= len)) (PreH2 : (0 <= len)) (PreH3 : (len < INT_MAX)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_78_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : (0 <= out)) (PreH11 : (out <= i)) (PreH12 : (out = (count_prime_hex_upto (i) (l)))) ,
  (problem_78_spec l out )
.

Definition p078_hex_key_return_wit_1_split_goal_2 := 
forall (len: Z) (l: (@list Z)) (out: Z) (i: Z) (PreH1 : (i >= len)) (PreH2 : (0 <= len)) (PreH3 : (len < INT_MAX)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_78_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : (0 <= out)) (PreH11 : (out <= i)) (PreH12 : (out = (count_prime_hex_upto (i) (l)))) ,
  forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))
.

Definition p078_hex_key_partial_solve_wit_1_pure := 
(
forall (num_pre: Z) (len: Z) (l: (@list Z)) (PreH1 : (0 <= len)) (PreH2 : (len < INT_MAX)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_78_pre l )) (PreH5 : (ascii_range l )) (PreH6 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "n" ) )) # Int  |->_)
  **  ((( &( "out" ) )) # Int  |-> 0)
  **  ((( &( "num" ) )) # Ptr  |-> num_pre)
  **  (CharArray.full num_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
) \/
(
forall (num_pre: Z) (len: Z) (l: (@list Z)) (PreH1 : (0 <= INT_MAX)) (PreH2 : (0 >= INT_MIN)) (PreH3 : (0 <= (len + 1 ))) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_78_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "n" ) )) # Int  |->_)
  **  ((( &( "out" ) )) # Int  |-> 0)
  **  ((( &( "num" ) )) # Ptr  |-> num_pre)
  **  (CharArray.full num_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
).

Definition p078_hex_key_partial_solve_wit_1_pure_split_goal_1 := 
forall (num_pre: Z) (len: Z) (l: (@list Z)) (PreH1 : (0 <= INT_MAX)) (PreH2 : (0 >= INT_MIN)) (PreH3 : (0 <= (len + 1 ))) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_78_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  ((( &( "n" ) )) # Int  |->_)
  **  ((( &( "out" ) )) # Int  |-> 0)
  **  ((( &( "num" ) )) # Ptr  |-> num_pre)
  **  (CharArray.full num_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ”
.

Definition p078_hex_key_partial_solve_wit_1_aux := 
forall (num_pre: Z) (len: Z) (l: (@list Z)) (PreH1 : (0 <= len)) (PreH2 : (len < INT_MAX)) (PreH3 : ((Zlength (l)) = len)) (PreH4 : (problem_78_pre l )) (PreH5 : (ascii_range l )) (PreH6 : forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0))) ,
  (CharArray.full num_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_78_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < len)) -> ((Znth (k_2) (l) (0)) <> 0)) ”
  &&  (CharArray.full num_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Definition p078_hex_key_partial_solve_wit_1 := p078_hex_key_partial_solve_wit_1_pure -> p078_hex_key_partial_solve_wit_1_aux.

Definition p078_hex_key_partial_solve_wit_2 := 
forall (num_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (i: Z) (PreH1 : (i < len)) (PreH2 : (0 <= len)) (PreH3 : (len < INT_MAX)) (PreH4 : ((Zlength (l)) = len)) (PreH5 : (problem_78_pre l )) (PreH6 : (ascii_range l )) (PreH7 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH8 : (0 <= i)) (PreH9 : (i <= len)) (PreH10 : (0 <= out)) (PreH11 : (out <= i)) (PreH12 : (out = (count_prime_hex_upto (i) (l)))) ,
  (CharArray.full num_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ (i < len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_78_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= out) ” 
  &&  “ (out <= i) ” 
  &&  “ (out = (count_prime_hex_upto (i) (l))) ”
  &&  (((num_pre + (i * sizeof(CHAR)))) # Char  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i num_pre i 0 (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Definition p078_hex_key_partial_solve_wit_3 := 
forall (num_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 50)) (PreH2 : (i < len)) (PreH3 : (0 <= len)) (PreH4 : (len < INT_MAX)) (PreH5 : ((Zlength (l)) = len)) (PreH6 : (problem_78_pre l )) (PreH7 : (ascii_range l )) (PreH8 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH9 : (0 <= i)) (PreH10 : (i <= len)) (PreH11 : (0 <= out)) (PreH12 : (out <= i)) (PreH13 : (out = (count_prime_hex_upto (i) (l)))) ,
  (CharArray.full num_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 50) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_78_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= out) ” 
  &&  “ (out <= i) ” 
  &&  “ (out = (count_prime_hex_upto (i) (l))) ”
  &&  (((num_pre + (i * sizeof(CHAR)))) # Char  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i num_pre i 0 (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Definition p078_hex_key_partial_solve_wit_4 := 
forall (num_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 51)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 50)) (PreH3 : (i < len)) (PreH4 : (0 <= len)) (PreH5 : (len < INT_MAX)) (PreH6 : ((Zlength (l)) = len)) (PreH7 : (problem_78_pre l )) (PreH8 : (ascii_range l )) (PreH9 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH10 : (0 <= i)) (PreH11 : (i <= len)) (PreH12 : (0 <= out)) (PreH13 : (out <= i)) (PreH14 : (out = (count_prime_hex_upto (i) (l)))) ,
  (CharArray.full num_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 51) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 50) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_78_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= out) ” 
  &&  “ (out <= i) ” 
  &&  “ (out = (count_prime_hex_upto (i) (l))) ”
  &&  (((num_pre + (i * sizeof(CHAR)))) # Char  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i num_pre i 0 (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Definition p078_hex_key_partial_solve_wit_5 := 
forall (num_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 53)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 51)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 50)) (PreH4 : (i < len)) (PreH5 : (0 <= len)) (PreH6 : (len < INT_MAX)) (PreH7 : ((Zlength (l)) = len)) (PreH8 : (problem_78_pre l )) (PreH9 : (ascii_range l )) (PreH10 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH11 : (0 <= i)) (PreH12 : (i <= len)) (PreH13 : (0 <= out)) (PreH14 : (out <= i)) (PreH15 : (out = (count_prime_hex_upto (i) (l)))) ,
  (CharArray.full num_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 53) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 51) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 50) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_78_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= out) ” 
  &&  “ (out <= i) ” 
  &&  “ (out = (count_prime_hex_upto (i) (l))) ”
  &&  (((num_pre + (i * sizeof(CHAR)))) # Char  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i num_pre i 0 (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Definition p078_hex_key_partial_solve_wit_6 := 
forall (num_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 55)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 53)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 51)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 50)) (PreH5 : (i < len)) (PreH6 : (0 <= len)) (PreH7 : (len < INT_MAX)) (PreH8 : ((Zlength (l)) = len)) (PreH9 : (problem_78_pre l )) (PreH10 : (ascii_range l )) (PreH11 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH12 : (0 <= i)) (PreH13 : (i <= len)) (PreH14 : (0 <= out)) (PreH15 : (out <= i)) (PreH16 : (out = (count_prime_hex_upto (i) (l)))) ,
  (CharArray.full num_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 55) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 53) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 51) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 50) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_78_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= out) ” 
  &&  “ (out <= i) ” 
  &&  “ (out = (count_prime_hex_upto (i) (l))) ”
  &&  (((num_pre + (i * sizeof(CHAR)))) # Char  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i num_pre i 0 (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Definition p078_hex_key_partial_solve_wit_7 := 
forall (num_pre: Z) (len: Z) (l: (@list Z)) (out: Z) (i: Z) (PreH1 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 66)) (PreH2 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 55)) (PreH3 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 53)) (PreH4 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 51)) (PreH5 : ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 50)) (PreH6 : (i < len)) (PreH7 : (0 <= len)) (PreH8 : (len < INT_MAX)) (PreH9 : ((Zlength (l)) = len)) (PreH10 : (problem_78_pre l )) (PreH11 : (ascii_range l )) (PreH12 : forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0))) (PreH13 : (0 <= i)) (PreH14 : (i <= len)) (PreH15 : (0 <= out)) (PreH16 : (out <= i)) (PreH17 : (out = (count_prime_hex_upto (i) (l)))) ,
  (CharArray.full num_pre (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
|--
  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 66) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 55) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 53) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 51) ” 
  &&  “ ((Znth i (app (l) ((cons (0) ((@nil Z))))) 0) <> 50) ” 
  &&  “ (i < len) ” 
  &&  “ (0 <= len) ” 
  &&  “ (len < INT_MAX) ” 
  &&  “ ((Zlength (l)) = len) ” 
  &&  “ (problem_78_pre l ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < len)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= len) ” 
  &&  “ (0 <= out) ” 
  &&  “ (out <= i) ” 
  &&  “ (out = (count_prime_hex_upto (i) (l))) ”
  &&  (((num_pre + (i * sizeof(CHAR)))) # Char  |-> (Znth i (app (l) ((cons (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i num_pre i 0 (len + 1 ) (app (l) ((cons (0) ((@nil Z))))) )
.

Module Type VC_Correct.

Include char_array_Strategy_Correct.

Axiom proof_of_p078_hex_key_safety_wit_1 : p078_hex_key_safety_wit_1.
Axiom proof_of_p078_hex_key_safety_wit_2 : p078_hex_key_safety_wit_2.
Axiom proof_of_p078_hex_key_safety_wit_3 : p078_hex_key_safety_wit_3.
Axiom proof_of_p078_hex_key_safety_wit_4 : p078_hex_key_safety_wit_4.
Axiom proof_of_p078_hex_key_safety_wit_5 : p078_hex_key_safety_wit_5.
Axiom proof_of_p078_hex_key_safety_wit_6 : p078_hex_key_safety_wit_6.
Axiom proof_of_p078_hex_key_safety_wit_7 : p078_hex_key_safety_wit_7.
Axiom proof_of_p078_hex_key_safety_wit_8 : p078_hex_key_safety_wit_8.
Axiom proof_of_p078_hex_key_safety_wit_9 : p078_hex_key_safety_wit_9.
Axiom proof_of_p078_hex_key_safety_wit_10 : p078_hex_key_safety_wit_10.
Axiom proof_of_p078_hex_key_safety_wit_11 : p078_hex_key_safety_wit_11.
Axiom proof_of_p078_hex_key_safety_wit_12 : p078_hex_key_safety_wit_12.
Axiom proof_of_p078_hex_key_safety_wit_13 : p078_hex_key_safety_wit_13.
Axiom proof_of_p078_hex_key_safety_wit_14 : p078_hex_key_safety_wit_14.
Axiom proof_of_p078_hex_key_safety_wit_15 : p078_hex_key_safety_wit_15.
Axiom proof_of_p078_hex_key_safety_wit_16 : p078_hex_key_safety_wit_16.
Axiom proof_of_p078_hex_key_safety_wit_17 : p078_hex_key_safety_wit_17.
Axiom proof_of_p078_hex_key_safety_wit_18 : p078_hex_key_safety_wit_18.
Axiom proof_of_p078_hex_key_safety_wit_19 : p078_hex_key_safety_wit_19.
Axiom proof_of_p078_hex_key_safety_wit_20 : p078_hex_key_safety_wit_20.
Axiom proof_of_p078_hex_key_safety_wit_21 : p078_hex_key_safety_wit_21.
Axiom proof_of_p078_hex_key_safety_wit_22 : p078_hex_key_safety_wit_22.
Axiom proof_of_p078_hex_key_safety_wit_23 : p078_hex_key_safety_wit_23.
Axiom proof_of_p078_hex_key_safety_wit_24 : p078_hex_key_safety_wit_24.
Axiom proof_of_p078_hex_key_safety_wit_25 : p078_hex_key_safety_wit_25.
Axiom proof_of_p078_hex_key_safety_wit_26 : p078_hex_key_safety_wit_26.
Axiom proof_of_p078_hex_key_safety_wit_27 : p078_hex_key_safety_wit_27.
Axiom proof_of_p078_hex_key_entail_wit_1 : p078_hex_key_entail_wit_1.
Axiom proof_of_p078_hex_key_entail_wit_2_1 : p078_hex_key_entail_wit_2_1.
Axiom proof_of_p078_hex_key_entail_wit_2_2 : p078_hex_key_entail_wit_2_2.
Axiom proof_of_p078_hex_key_entail_wit_2_3 : p078_hex_key_entail_wit_2_3.
Axiom proof_of_p078_hex_key_entail_wit_2_4 : p078_hex_key_entail_wit_2_4.
Axiom proof_of_p078_hex_key_entail_wit_2_5 : p078_hex_key_entail_wit_2_5.
Axiom proof_of_p078_hex_key_entail_wit_2_6 : p078_hex_key_entail_wit_2_6.
Axiom proof_of_p078_hex_key_entail_wit_2_7 : p078_hex_key_entail_wit_2_7.
Axiom proof_of_p078_hex_key_return_wit_1 : p078_hex_key_return_wit_1.
Axiom proof_of_p078_hex_key_partial_solve_wit_1_pure : p078_hex_key_partial_solve_wit_1_pure.
Axiom proof_of_p078_hex_key_partial_solve_wit_1 : p078_hex_key_partial_solve_wit_1.
Axiom proof_of_p078_hex_key_partial_solve_wit_2 : p078_hex_key_partial_solve_wit_2.
Axiom proof_of_p078_hex_key_partial_solve_wit_3 : p078_hex_key_partial_solve_wit_3.
Axiom proof_of_p078_hex_key_partial_solve_wit_4 : p078_hex_key_partial_solve_wit_4.
Axiom proof_of_p078_hex_key_partial_solve_wit_5 : p078_hex_key_partial_solve_wit_5.
Axiom proof_of_p078_hex_key_partial_solve_wit_6 : p078_hex_key_partial_solve_wit_6.
Axiom proof_of_p078_hex_key_partial_solve_wit_7 : p078_hex_key_partial_solve_wit_7.

End VC_Correct.
