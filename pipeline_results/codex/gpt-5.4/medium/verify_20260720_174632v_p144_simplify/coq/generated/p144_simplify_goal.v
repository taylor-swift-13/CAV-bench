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
Require Import p144_simplify.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.

(*----- Function p144_simplify -----*)

Definition p144_simplify_safety_wit_1 := 
forall (n_pre: Z) (x_pre: Z) (n_den: Z) (n_num: Z) (x_den: Z) (x_num: Z) (n_len: Z) (x_len: Z) (n_chars: (@list Z)) (x_chars: (@list Z)) ,
  “ (0 <= x_len) ” 
  &&  “ (x_len < INT_MAX) ” 
  &&  “ (0 <= n_len) ” 
  &&  “ (n_len < INT_MAX) ” 
  &&  “ ((Zlength (x_chars)) = x_len) ” 
  &&  “ ((Zlength (n_chars)) = n_len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < x_len)) -> ((Znth (k) (x_chars) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n_len)) -> ((Znth (k_2) (n_chars) (0)) <> 0)) ” 
  &&  “ (FractionString x_chars x_num x_den ) ” 
  &&  “ (FractionString n_chars n_num n_den ) ” 
  &&  “ (x_num <= INT_MAX) ” 
  &&  “ (x_den <= INT_MAX) ” 
  &&  “ (n_num <= INT_MAX) ” 
  &&  “ (n_den <= INT_MAX) ” 
  &&  “ ((x_num * n_num ) <= INT_MAX) ” 
  &&  “ ((x_den * n_den ) <= INT_MAX) ”
  &&  ((( &( "a" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  (CharArray.full x_pre (x_len + 1 ) (app (x_chars) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (n_len + 1 ) (app (n_chars) ((cons (0) (nil)))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p144_simplify_safety_wit_2 := 
forall (n_pre: Z) (x_pre: Z) (n_den: Z) (n_num: Z) (x_den: Z) (x_num: Z) (n_len: Z) (x_len: Z) (n_chars: (@list Z)) (x_chars: (@list Z)) ,
  “ (0 <= x_len) ” 
  &&  “ (x_len < INT_MAX) ” 
  &&  “ (0 <= n_len) ” 
  &&  “ (n_len < INT_MAX) ” 
  &&  “ ((Zlength (x_chars)) = x_len) ” 
  &&  “ ((Zlength (n_chars)) = n_len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < x_len)) -> ((Znth (k) (x_chars) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n_len)) -> ((Znth (k_2) (n_chars) (0)) <> 0)) ” 
  &&  “ (FractionString x_chars x_num x_den ) ” 
  &&  “ (FractionString n_chars n_num n_den ) ” 
  &&  “ (x_num <= INT_MAX) ” 
  &&  “ (x_den <= INT_MAX) ” 
  &&  “ (n_num <= INT_MAX) ” 
  &&  “ (n_den <= INT_MAX) ” 
  &&  “ ((x_num * n_num ) <= INT_MAX) ” 
  &&  “ ((x_den * n_den ) <= INT_MAX) ”
  &&  ((( &( "b" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  (CharArray.full x_pre (x_len + 1 ) (app (x_chars) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (n_len + 1 ) (app (n_chars) ((cons (0) (nil)))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p144_simplify_safety_wit_3 := 
forall (n_pre: Z) (x_pre: Z) (n_den: Z) (n_num: Z) (x_den: Z) (x_num: Z) (n_len: Z) (x_len: Z) (n_chars: (@list Z)) (x_chars: (@list Z)) ,
  “ (0 <= x_len) ” 
  &&  “ (x_len < INT_MAX) ” 
  &&  “ (0 <= n_len) ” 
  &&  “ (n_len < INT_MAX) ” 
  &&  “ ((Zlength (x_chars)) = x_len) ” 
  &&  “ ((Zlength (n_chars)) = n_len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < x_len)) -> ((Znth (k) (x_chars) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n_len)) -> ((Znth (k_2) (n_chars) (0)) <> 0)) ” 
  &&  “ (FractionString x_chars x_num x_den ) ” 
  &&  “ (FractionString n_chars n_num n_den ) ” 
  &&  “ (x_num <= INT_MAX) ” 
  &&  “ (x_den <= INT_MAX) ” 
  &&  “ (n_num <= INT_MAX) ” 
  &&  “ (n_den <= INT_MAX) ” 
  &&  “ ((x_num * n_num ) <= INT_MAX) ” 
  &&  “ ((x_den * n_den ) <= INT_MAX) ”
  &&  ((( &( "c" ) )) # Int  |->_)
  **  ((( &( "b" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  (CharArray.full x_pre (x_len + 1 ) (app (x_chars) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (n_len + 1 ) (app (n_chars) ((cons (0) (nil)))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p144_simplify_safety_wit_4 := 
forall (n_pre: Z) (x_pre: Z) (n_den: Z) (n_num: Z) (x_den: Z) (x_num: Z) (n_len: Z) (x_len: Z) (n_chars: (@list Z)) (x_chars: (@list Z)) ,
  “ (0 <= x_len) ” 
  &&  “ (x_len < INT_MAX) ” 
  &&  “ (0 <= n_len) ” 
  &&  “ (n_len < INT_MAX) ” 
  &&  “ ((Zlength (x_chars)) = x_len) ” 
  &&  “ ((Zlength (n_chars)) = n_len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < x_len)) -> ((Znth (k) (x_chars) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n_len)) -> ((Znth (k_2) (n_chars) (0)) <> 0)) ” 
  &&  “ (FractionString x_chars x_num x_den ) ” 
  &&  “ (FractionString n_chars n_num n_den ) ” 
  &&  “ (x_num <= INT_MAX) ” 
  &&  “ (x_den <= INT_MAX) ” 
  &&  “ (n_num <= INT_MAX) ” 
  &&  “ (n_den <= INT_MAX) ” 
  &&  “ ((x_num * n_num ) <= INT_MAX) ” 
  &&  “ ((x_den * n_den ) <= INT_MAX) ”
  &&  ((( &( "d" ) )) # Int  |->_)
  **  ((( &( "c" ) )) # Int  |-> 0)
  **  ((( &( "b" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  (CharArray.full x_pre (x_len + 1 ) (app (x_chars) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (n_len + 1 ) (app (n_chars) ((cons (0) (nil)))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p144_simplify_safety_wit_5 := 
forall (n_pre: Z) (x_pre: Z) (n_den: Z) (n_num: Z) (x_den: Z) (x_num: Z) (n_len: Z) (x_len: Z) (n_chars: (@list Z)) (x_chars: (@list Z)) (retval: Z) ,
  “ (retval = x_len) ” 
  &&  “ (0 <= (n_len + 1 )) ” 
  &&  “ (0 <= x_len) ” 
  &&  “ (x_len < INT_MAX) ” 
  &&  “ (0 <= n_len) ” 
  &&  “ (n_len < INT_MAX) ” 
  &&  “ ((Zlength (x_chars)) = x_len) ” 
  &&  “ ((Zlength (n_chars)) = n_len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < x_len)) -> ((Znth (k) (x_chars) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n_len)) -> ((Znth (k_2) (n_chars) (0)) <> 0)) ” 
  &&  “ (FractionString x_chars x_num x_den ) ” 
  &&  “ (FractionString n_chars n_num n_den ) ” 
  &&  “ (x_num <= INT_MAX) ” 
  &&  “ (x_den <= INT_MAX) ” 
  &&  “ (n_num <= INT_MAX) ” 
  &&  “ (n_den <= INT_MAX) ” 
  &&  “ ((x_num * n_num ) <= INT_MAX) ” 
  &&  “ ((x_den * n_den ) <= INT_MAX) ”
  &&  (CharArray.full x_pre (x_len + 1 ) (app (x_chars) ((cons (0) (nil)))) )
  **  ((( &( "x_len_local" ) )) # Int  |-> retval)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "d" ) )) # Int  |-> 0)
  **  ((( &( "c" ) )) # Int  |-> 0)
  **  ((( &( "b" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  (CharArray.full n_pre (n_len + 1 ) (app (n_chars) ((cons (0) (nil)))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p144_simplify_safety_wit_6 := 
forall (n_pre: Z) (x_pre: Z) (n_den: Z) (n_num: Z) (x_den: Z) (x_num: Z) (n_len: Z) (x_len: Z) (n_chars: (@list Z)) (x_chars: (@list Z)) (i: Z) (a: Z) (num_prefix: (@list Z)) (num_suffix: (@list Z)) (den_digits: (@list Z)) ,
  “ (0 <= (n_len + 1 )) ” 
  &&  “ (x_chars = (app (num_prefix) ((app (num_suffix) ((cons (47) (den_digits))))))) ” 
  &&  “ (a = (decimal_value (num_prefix))) ” 
  &&  “ (i = (Zlength (num_prefix))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= x_len) ” 
  &&  “ (FractionString x_chars x_num x_den ) ” 
  &&  “ (FractionString n_chars n_num n_den ) ” 
  &&  “ (x_num <= INT_MAX) ” 
  &&  “ (x_den <= INT_MAX) ” 
  &&  “ (n_num <= INT_MAX) ” 
  &&  “ (n_den <= INT_MAX) ” 
  &&  “ ((x_num * n_num ) <= INT_MAX) ” 
  &&  “ ((x_den * n_den ) <= INT_MAX) ”
  &&  (CharArray.full x_pre (x_len + 1 ) (app (x_chars) ((cons (0) (nil)))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full n_pre (n_len + 1 ) (app (n_chars) ((cons (0) (nil)))) )
|--
  “ (47 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 47) ”
.

Definition p144_simplify_safety_wit_7 := 
forall (n_pre: Z) (x_pre: Z) (n_den: Z) (n_num: Z) (x_den: Z) (x_num: Z) (n_len: Z) (x_len: Z) (n_chars: (@list Z)) (x_chars: (@list Z)) (i: Z) (a: Z) (num_prefix: (@list Z)) (num_suffix: (@list Z)) (den_digits: (@list Z)) ,
  “ ((Znth i (app (x_chars) ((cons (0) (nil)))) 0) <> 47) ” 
  &&  “ (0 <= (n_len + 1 )) ” 
  &&  “ (x_chars = (app (num_prefix) ((app (num_suffix) ((cons (47) (den_digits))))))) ” 
  &&  “ (a = (decimal_value (num_prefix))) ” 
  &&  “ (i = (Zlength (num_prefix))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= x_len) ” 
  &&  “ (FractionString x_chars x_num x_den ) ” 
  &&  “ (FractionString n_chars n_num n_den ) ” 
  &&  “ (x_num <= INT_MAX) ” 
  &&  “ (x_den <= INT_MAX) ” 
  &&  “ (n_num <= INT_MAX) ” 
  &&  “ (n_den <= INT_MAX) ” 
  &&  “ ((x_num * n_num ) <= INT_MAX) ” 
  &&  “ ((x_den * n_den ) <= INT_MAX) ”
  &&  (CharArray.full x_pre (x_len + 1 ) (app (x_chars) ((cons (0) (nil)))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full n_pre (n_len + 1 ) (app (n_chars) ((cons (0) (nil)))) )
|--
  “ (((a * 10 ) + ((Znth i (app (x_chars) ((cons (0) (nil)))) 0) - 48 ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((a * 10 ) + ((Znth i (app (x_chars) ((cons (0) (nil)))) 0) - 48 ) )) ”
.

Definition p144_simplify_safety_wit_8 := 
forall (n_pre: Z) (x_pre: Z) (n_den: Z) (n_num: Z) (x_den: Z) (x_num: Z) (n_len: Z) (x_len: Z) (n_chars: (@list Z)) (x_chars: (@list Z)) (i: Z) (a: Z) (num_prefix: (@list Z)) (num_suffix: (@list Z)) (den_digits: (@list Z)) ,
  “ ((Znth i (app (x_chars) ((cons (0) (nil)))) 0) <> 47) ” 
  &&  “ (0 <= (n_len + 1 )) ” 
  &&  “ (x_chars = (app (num_prefix) ((app (num_suffix) ((cons (47) (den_digits))))))) ” 
  &&  “ (a = (decimal_value (num_prefix))) ” 
  &&  “ (i = (Zlength (num_prefix))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= x_len) ” 
  &&  “ (FractionString x_chars x_num x_den ) ” 
  &&  “ (FractionString n_chars n_num n_den ) ” 
  &&  “ (x_num <= INT_MAX) ” 
  &&  “ (x_den <= INT_MAX) ” 
  &&  “ (n_num <= INT_MAX) ” 
  &&  “ (n_den <= INT_MAX) ” 
  &&  “ ((x_num * n_num ) <= INT_MAX) ” 
  &&  “ ((x_den * n_den ) <= INT_MAX) ”
  &&  (CharArray.full x_pre (x_len + 1 ) (app (x_chars) ((cons (0) (nil)))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full n_pre (n_len + 1 ) (app (n_chars) ((cons (0) (nil)))) )
|--
  “ (((Znth i (app (x_chars) ((cons (0) (nil)))) 0) - 48 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth i (app (x_chars) ((cons (0) (nil)))) 0) - 48 )) ”
.

Definition p144_simplify_safety_wit_9 := 
forall (n_pre: Z) (x_pre: Z) (n_den: Z) (n_num: Z) (x_den: Z) (x_num: Z) (n_len: Z) (x_len: Z) (n_chars: (@list Z)) (x_chars: (@list Z)) (i: Z) (a: Z) (num_prefix: (@list Z)) (num_suffix: (@list Z)) (den_digits: (@list Z)) ,
  “ ((Znth i (app (x_chars) ((cons (0) (nil)))) 0) <> 47) ” 
  &&  “ (0 <= (n_len + 1 )) ” 
  &&  “ (x_chars = (app (num_prefix) ((app (num_suffix) ((cons (47) (den_digits))))))) ” 
  &&  “ (a = (decimal_value (num_prefix))) ” 
  &&  “ (i = (Zlength (num_prefix))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= x_len) ” 
  &&  “ (FractionString x_chars x_num x_den ) ” 
  &&  “ (FractionString n_chars n_num n_den ) ” 
  &&  “ (x_num <= INT_MAX) ” 
  &&  “ (x_den <= INT_MAX) ” 
  &&  “ (n_num <= INT_MAX) ” 
  &&  “ (n_den <= INT_MAX) ” 
  &&  “ ((x_num * n_num ) <= INT_MAX) ” 
  &&  “ ((x_den * n_den ) <= INT_MAX) ”
  &&  (CharArray.full x_pre (x_len + 1 ) (app (x_chars) ((cons (0) (nil)))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full n_pre (n_len + 1 ) (app (n_chars) ((cons (0) (nil)))) )
|--
  “ ((a * 10 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (a * 10 )) ”
.

Definition p144_simplify_safety_wit_10 := 
forall (n_pre: Z) (x_pre: Z) (n_den: Z) (n_num: Z) (x_den: Z) (x_num: Z) (n_len: Z) (x_len: Z) (n_chars: (@list Z)) (x_chars: (@list Z)) (i: Z) (a: Z) (num_prefix: (@list Z)) (num_suffix: (@list Z)) (den_digits: (@list Z)) ,
  “ ((Znth i (app (x_chars) ((cons (0) (nil)))) 0) <> 47) ” 
  &&  “ (0 <= (n_len + 1 )) ” 
  &&  “ (x_chars = (app (num_prefix) ((app (num_suffix) ((cons (47) (den_digits))))))) ” 
  &&  “ (a = (decimal_value (num_prefix))) ” 
  &&  “ (i = (Zlength (num_prefix))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= x_len) ” 
  &&  “ (FractionString x_chars x_num x_den ) ” 
  &&  “ (FractionString n_chars n_num n_den ) ” 
  &&  “ (x_num <= INT_MAX) ” 
  &&  “ (x_den <= INT_MAX) ” 
  &&  “ (n_num <= INT_MAX) ” 
  &&  “ (n_den <= INT_MAX) ” 
  &&  “ ((x_num * n_num ) <= INT_MAX) ” 
  &&  “ ((x_den * n_den ) <= INT_MAX) ”
  &&  (CharArray.full x_pre (x_len + 1 ) (app (x_chars) ((cons (0) (nil)))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full n_pre (n_len + 1 ) (app (n_chars) ((cons (0) (nil)))) )
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p144_simplify_safety_wit_11 := 
forall (n_pre: Z) (x_pre: Z) (n_den: Z) (n_num: Z) (x_den: Z) (x_num: Z) (n_len: Z) (x_len: Z) (n_chars: (@list Z)) (x_chars: (@list Z)) (i: Z) (a: Z) (num_prefix: (@list Z)) (num_suffix: (@list Z)) (den_digits: (@list Z)) ,
  “ ((Znth i (app (x_chars) ((cons (0) (nil)))) 0) <> 47) ” 
  &&  “ (0 <= (n_len + 1 )) ” 
  &&  “ (x_chars = (app (num_prefix) ((app (num_suffix) ((cons (47) (den_digits))))))) ” 
  &&  “ (a = (decimal_value (num_prefix))) ” 
  &&  “ (i = (Zlength (num_prefix))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= x_len) ” 
  &&  “ (FractionString x_chars x_num x_den ) ” 
  &&  “ (FractionString n_chars n_num n_den ) ” 
  &&  “ (x_num <= INT_MAX) ” 
  &&  “ (x_den <= INT_MAX) ” 
  &&  “ (n_num <= INT_MAX) ” 
  &&  “ (n_den <= INT_MAX) ” 
  &&  “ ((x_num * n_num ) <= INT_MAX) ” 
  &&  “ ((x_den * n_den ) <= INT_MAX) ”
  &&  (CharArray.full x_pre (x_len + 1 ) (app (x_chars) ((cons (0) (nil)))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full n_pre (n_len + 1 ) (app (n_chars) ((cons (0) (nil)))) )
|--
  “ (48 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 48) ”
.

Definition p144_simplify_safety_wit_12 := 
forall (n_pre: Z) (x_pre: Z) (n_den: Z) (n_num: Z) (x_den: Z) (x_num: Z) (n_len: Z) (x_len: Z) (n_chars: (@list Z)) (x_chars: (@list Z)) (i: Z) (a: Z) (num_prefix: (@list Z)) (num_suffix: (@list Z)) (den_digits: (@list Z)) ,
  “ ((Znth i (app (x_chars) ((cons (0) (nil)))) 0) <> 47) ” 
  &&  “ (0 <= (n_len + 1 )) ” 
  &&  “ (x_chars = (app (num_prefix) ((app (num_suffix) ((cons (47) (den_digits))))))) ” 
  &&  “ (a = (decimal_value (num_prefix))) ” 
  &&  “ (i = (Zlength (num_prefix))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= x_len) ” 
  &&  “ (FractionString x_chars x_num x_den ) ” 
  &&  “ (FractionString n_chars n_num n_den ) ” 
  &&  “ (x_num <= INT_MAX) ” 
  &&  “ (x_den <= INT_MAX) ” 
  &&  “ (n_num <= INT_MAX) ” 
  &&  “ (n_den <= INT_MAX) ” 
  &&  “ ((x_num * n_num ) <= INT_MAX) ” 
  &&  “ ((x_den * n_den ) <= INT_MAX) ”
  &&  (CharArray.full x_pre (x_len + 1 ) (app (x_chars) ((cons (0) (nil)))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "a" ) )) # Int  |-> ((a * 10 ) + ((Znth i (app (x_chars) ((cons (0) (nil)))) 0) - 48 ) ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full n_pre (n_len + 1 ) (app (n_chars) ((cons (0) (nil)))) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p144_simplify_safety_wit_13 := 
forall (n_pre: Z) (x_pre: Z) (n_den: Z) (n_num: Z) (x_den: Z) (x_num: Z) (n_len: Z) (x_len: Z) (n_chars: (@list Z)) (x_chars: (@list Z)) (i: Z) (a: Z) (num_prefix: (@list Z)) (num_suffix: (@list Z)) (den_digits: (@list Z)) ,
  “ ((Znth i (app (x_chars) ((cons (0) (nil)))) 0) = 47) ” 
  &&  “ (0 <= (n_len + 1 )) ” 
  &&  “ (x_chars = (app (num_prefix) ((app (num_suffix) ((cons (47) (den_digits))))))) ” 
  &&  “ (a = (decimal_value (num_prefix))) ” 
  &&  “ (i = (Zlength (num_prefix))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= x_len) ” 
  &&  “ (FractionString x_chars x_num x_den ) ” 
  &&  “ (FractionString n_chars n_num n_den ) ” 
  &&  “ (x_num <= INT_MAX) ” 
  &&  “ (x_den <= INT_MAX) ” 
  &&  “ (n_num <= INT_MAX) ” 
  &&  “ (n_den <= INT_MAX) ” 
  &&  “ ((x_num * n_num ) <= INT_MAX) ” 
  &&  “ ((x_den * n_den ) <= INT_MAX) ”
  &&  (CharArray.full x_pre (x_len + 1 ) (app (x_chars) ((cons (0) (nil)))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full n_pre (n_len + 1 ) (app (n_chars) ((cons (0) (nil)))) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p144_simplify_safety_wit_14 := 
forall (n_pre: Z) (x_pre: Z) (n_den: Z) (n_num: Z) (x_den: Z) (x_num: Z) (n_len: Z) (x_len: Z) (n_chars: (@list Z)) (x_chars: (@list Z)) (i: Z) (a: Z) (num_prefix: (@list Z)) (num_suffix: (@list Z)) (den_digits: (@list Z)) ,
  “ ((Znth i (app (x_chars) ((cons (0) (nil)))) 0) = 47) ” 
  &&  “ (0 <= (n_len + 1 )) ” 
  &&  “ (x_chars = (app (num_prefix) ((app (num_suffix) ((cons (47) (den_digits))))))) ” 
  &&  “ (a = (decimal_value (num_prefix))) ” 
  &&  “ (i = (Zlength (num_prefix))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= x_len) ” 
  &&  “ (FractionString x_chars x_num x_den ) ” 
  &&  “ (FractionString n_chars n_num n_den ) ” 
  &&  “ (x_num <= INT_MAX) ” 
  &&  “ (x_den <= INT_MAX) ” 
  &&  “ (n_num <= INT_MAX) ” 
  &&  “ (n_den <= INT_MAX) ” 
  &&  “ ((x_num * n_num ) <= INT_MAX) ” 
  &&  “ ((x_den * n_den ) <= INT_MAX) ”
  &&  (CharArray.full x_pre (x_len + 1 ) (app (x_chars) ((cons (0) (nil)))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full n_pre (n_len + 1 ) (app (n_chars) ((cons (0) (nil)))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p144_simplify_safety_wit_15 := 
forall (n_pre: Z) (x_pre: Z) (n_den: Z) (n_num: Z) (x_den: Z) (x_num: Z) (n_len: Z) (x_len: Z) (n_chars: (@list Z)) (x_chars: (@list Z)) (i: Z) (b: Z) (num_digits: (@list Z)) (den_prefix: (@list Z)) (den_suffix: (@list Z)) ,
  “ (0 <= (n_len + 1 )) ” 
  &&  “ (i < x_len) ” 
  &&  “ (x_chars = (app (num_digits) ((cons (47) ((app (den_prefix) (den_suffix))))))) ” 
  &&  “ (b = (decimal_value (den_prefix))) ” 
  &&  “ (i = (((Zlength (num_digits)) + 1 ) + (Zlength (den_prefix)) )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= x_len) ” 
  &&  “ (FractionString x_chars x_num x_den ) ” 
  &&  “ (FractionString n_chars n_num n_den ) ” 
  &&  “ (x_num <= INT_MAX) ” 
  &&  “ (x_den <= INT_MAX) ” 
  &&  “ (n_num <= INT_MAX) ” 
  &&  “ (n_den <= INT_MAX) ” 
  &&  “ ((x_num * n_num ) <= INT_MAX) ” 
  &&  “ ((x_den * n_den ) <= INT_MAX) ”
  &&  (CharArray.full x_pre (x_len + 1 ) (app (x_chars) ((cons (0) (nil)))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len_local" ) )) # Int  |-> x_len)
  **  ((( &( "a" ) )) # Int  |-> x_num)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full n_pre (n_len + 1 ) (app (n_chars) ((cons (0) (nil)))) )
|--
  “ (((b * 10 ) + ((Znth i (app (x_chars) ((cons (0) (nil)))) 0) - 48 ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((b * 10 ) + ((Znth i (app (x_chars) ((cons (0) (nil)))) 0) - 48 ) )) ”
.

Definition p144_simplify_safety_wit_16 := 
forall (n_pre: Z) (x_pre: Z) (n_den: Z) (n_num: Z) (x_den: Z) (x_num: Z) (n_len: Z) (x_len: Z) (n_chars: (@list Z)) (x_chars: (@list Z)) (i: Z) (b: Z) (num_digits: (@list Z)) (den_prefix: (@list Z)) (den_suffix: (@list Z)) ,
  “ (0 <= (n_len + 1 )) ” 
  &&  “ (i < x_len) ” 
  &&  “ (x_chars = (app (num_digits) ((cons (47) ((app (den_prefix) (den_suffix))))))) ” 
  &&  “ (b = (decimal_value (den_prefix))) ” 
  &&  “ (i = (((Zlength (num_digits)) + 1 ) + (Zlength (den_prefix)) )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= x_len) ” 
  &&  “ (FractionString x_chars x_num x_den ) ” 
  &&  “ (FractionString n_chars n_num n_den ) ” 
  &&  “ (x_num <= INT_MAX) ” 
  &&  “ (x_den <= INT_MAX) ” 
  &&  “ (n_num <= INT_MAX) ” 
  &&  “ (n_den <= INT_MAX) ” 
  &&  “ ((x_num * n_num ) <= INT_MAX) ” 
  &&  “ ((x_den * n_den ) <= INT_MAX) ”
  &&  (CharArray.full x_pre (x_len + 1 ) (app (x_chars) ((cons (0) (nil)))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len_local" ) )) # Int  |-> x_len)
  **  ((( &( "a" ) )) # Int  |-> x_num)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full n_pre (n_len + 1 ) (app (n_chars) ((cons (0) (nil)))) )
|--
  “ (((Znth i (app (x_chars) ((cons (0) (nil)))) 0) - 48 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth i (app (x_chars) ((cons (0) (nil)))) 0) - 48 )) ”
.

Definition p144_simplify_safety_wit_17 := 
forall (n_pre: Z) (x_pre: Z) (n_den: Z) (n_num: Z) (x_den: Z) (x_num: Z) (n_len: Z) (x_len: Z) (n_chars: (@list Z)) (x_chars: (@list Z)) (i: Z) (b: Z) (num_digits: (@list Z)) (den_prefix: (@list Z)) (den_suffix: (@list Z)) ,
  “ (i < x_len) ” 
  &&  “ (x_chars = (app (num_digits) ((cons (47) ((app (den_prefix) (den_suffix))))))) ” 
  &&  “ (b = (decimal_value (den_prefix))) ” 
  &&  “ (i = (((Zlength (num_digits)) + 1 ) + (Zlength (den_prefix)) )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= x_len) ” 
  &&  “ (FractionString x_chars x_num x_den ) ” 
  &&  “ (FractionString n_chars n_num n_den ) ” 
  &&  “ (x_num <= INT_MAX) ” 
  &&  “ (x_den <= INT_MAX) ” 
  &&  “ (n_num <= INT_MAX) ” 
  &&  “ (n_den <= INT_MAX) ” 
  &&  “ ((x_num * n_num ) <= INT_MAX) ” 
  &&  “ ((x_den * n_den ) <= INT_MAX) ”
  &&  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len_local" ) )) # Int  |-> x_len)
  **  ((( &( "a" ) )) # Int  |-> x_num)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full x_pre (x_len + 1 ) (app (x_chars) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (n_len + 1 ) (app (n_chars) ((cons (0) (nil)))) )
|--
  “ ((b * 10 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (b * 10 )) ”
.

Definition p144_simplify_safety_wit_18 := 
forall (n_pre: Z) (x_pre: Z) (n_den: Z) (n_num: Z) (x_den: Z) (x_num: Z) (n_len: Z) (x_len: Z) (n_chars: (@list Z)) (x_chars: (@list Z)) (i: Z) (b: Z) (num_digits: (@list Z)) (den_prefix: (@list Z)) (den_suffix: (@list Z)) ,
  “ (i < x_len) ” 
  &&  “ (x_chars = (app (num_digits) ((cons (47) ((app (den_prefix) (den_suffix))))))) ” 
  &&  “ (b = (decimal_value (den_prefix))) ” 
  &&  “ (i = (((Zlength (num_digits)) + 1 ) + (Zlength (den_prefix)) )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= x_len) ” 
  &&  “ (FractionString x_chars x_num x_den ) ” 
  &&  “ (FractionString n_chars n_num n_den ) ” 
  &&  “ (x_num <= INT_MAX) ” 
  &&  “ (x_den <= INT_MAX) ” 
  &&  “ (n_num <= INT_MAX) ” 
  &&  “ (n_den <= INT_MAX) ” 
  &&  “ ((x_num * n_num ) <= INT_MAX) ” 
  &&  “ ((x_den * n_den ) <= INT_MAX) ”
  &&  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len_local" ) )) # Int  |-> x_len)
  **  ((( &( "a" ) )) # Int  |-> x_num)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full x_pre (x_len + 1 ) (app (x_chars) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (n_len + 1 ) (app (n_chars) ((cons (0) (nil)))) )
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p144_simplify_safety_wit_19 := 
forall (n_pre: Z) (x_pre: Z) (n_den: Z) (n_num: Z) (x_den: Z) (x_num: Z) (n_len: Z) (x_len: Z) (n_chars: (@list Z)) (x_chars: (@list Z)) (i: Z) (b: Z) (num_digits: (@list Z)) (den_prefix: (@list Z)) (den_suffix: (@list Z)) ,
  “ (0 <= (n_len + 1 )) ” 
  &&  “ (i < x_len) ” 
  &&  “ (x_chars = (app (num_digits) ((cons (47) ((app (den_prefix) (den_suffix))))))) ” 
  &&  “ (b = (decimal_value (den_prefix))) ” 
  &&  “ (i = (((Zlength (num_digits)) + 1 ) + (Zlength (den_prefix)) )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= x_len) ” 
  &&  “ (FractionString x_chars x_num x_den ) ” 
  &&  “ (FractionString n_chars n_num n_den ) ” 
  &&  “ (x_num <= INT_MAX) ” 
  &&  “ (x_den <= INT_MAX) ” 
  &&  “ (n_num <= INT_MAX) ” 
  &&  “ (n_den <= INT_MAX) ” 
  &&  “ ((x_num * n_num ) <= INT_MAX) ” 
  &&  “ ((x_den * n_den ) <= INT_MAX) ”
  &&  (CharArray.full x_pre (x_len + 1 ) (app (x_chars) ((cons (0) (nil)))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len_local" ) )) # Int  |-> x_len)
  **  ((( &( "a" ) )) # Int  |-> x_num)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full n_pre (n_len + 1 ) (app (n_chars) ((cons (0) (nil)))) )
|--
  “ (48 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 48) ”
.

Definition p144_simplify_safety_wit_20 := 
forall (n_pre: Z) (x_pre: Z) (n_den: Z) (n_num: Z) (x_den: Z) (x_num: Z) (n_len: Z) (x_len: Z) (n_chars: (@list Z)) (x_chars: (@list Z)) (i: Z) (b: Z) (num_digits: (@list Z)) (den_prefix: (@list Z)) (den_suffix: (@list Z)) ,
  “ (0 <= (n_len + 1 )) ” 
  &&  “ (i < x_len) ” 
  &&  “ (x_chars = (app (num_digits) ((cons (47) ((app (den_prefix) (den_suffix))))))) ” 
  &&  “ (b = (decimal_value (den_prefix))) ” 
  &&  “ (i = (((Zlength (num_digits)) + 1 ) + (Zlength (den_prefix)) )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= x_len) ” 
  &&  “ (FractionString x_chars x_num x_den ) ” 
  &&  “ (FractionString n_chars n_num n_den ) ” 
  &&  “ (x_num <= INT_MAX) ” 
  &&  “ (x_den <= INT_MAX) ” 
  &&  “ (n_num <= INT_MAX) ” 
  &&  “ (n_den <= INT_MAX) ” 
  &&  “ ((x_num * n_num ) <= INT_MAX) ” 
  &&  “ ((x_den * n_den ) <= INT_MAX) ”
  &&  (CharArray.full x_pre (x_len + 1 ) (app (x_chars) ((cons (0) (nil)))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len_local" ) )) # Int  |-> x_len)
  **  ((( &( "a" ) )) # Int  |-> x_num)
  **  ((( &( "b" ) )) # Int  |-> ((b * 10 ) + ((Znth i (app (x_chars) ((cons (0) (nil)))) 0) - 48 ) ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full n_pre (n_len + 1 ) (app (n_chars) ((cons (0) (nil)))) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p144_simplify_safety_wit_21 := 
forall (n_pre: Z) (x_pre: Z) (n_den: Z) (n_num: Z) (x_den: Z) (x_num: Z) (n_len: Z) (x_len: Z) (n_chars: (@list Z)) (x_chars: (@list Z)) (i: Z) (b: Z) (num_digits: (@list Z)) (den_prefix: (@list Z)) (den_suffix: (@list Z)) (retval: Z) ,
  “ (retval = n_len) ” 
  &&  “ (0 <= (x_len + 1 )) ” 
  &&  “ (i >= x_len) ” 
  &&  “ (x_chars = (app (num_digits) ((cons (47) ((app (den_prefix) (den_suffix))))))) ” 
  &&  “ (b = (decimal_value (den_prefix))) ” 
  &&  “ (i = (((Zlength (num_digits)) + 1 ) + (Zlength (den_prefix)) )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= x_len) ” 
  &&  “ (FractionString x_chars x_num x_den ) ” 
  &&  “ (FractionString n_chars n_num n_den ) ” 
  &&  “ (x_num <= INT_MAX) ” 
  &&  “ (x_den <= INT_MAX) ” 
  &&  “ (n_num <= INT_MAX) ” 
  &&  “ (n_den <= INT_MAX) ” 
  &&  “ ((x_num * n_num ) <= INT_MAX) ” 
  &&  “ ((x_den * n_den ) <= INT_MAX) ”
  &&  (CharArray.full n_pre (n_len + 1 ) (app (n_chars) ((cons (0) (nil)))) )
  **  ((( &( "n_len_local" ) )) # Int  |-> retval)
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len_local" ) )) # Int  |-> x_len)
  **  ((( &( "a" ) )) # Int  |-> x_num)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full x_pre (x_len + 1 ) (app (x_chars) ((cons (0) (nil)))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p144_simplify_safety_wit_22 := 
forall (n_pre: Z) (x_pre: Z) (n_den: Z) (n_num: Z) (x_den: Z) (x_num: Z) (n_len: Z) (x_len: Z) (n_chars: (@list Z)) (x_chars: (@list Z)) (i: Z) (c: Z) (num_prefix: (@list Z)) (num_suffix: (@list Z)) (den_digits: (@list Z)) ,
  “ (0 <= (x_len + 1 )) ” 
  &&  “ (n_chars = (app (num_prefix) ((app (num_suffix) ((cons (47) (den_digits))))))) ” 
  &&  “ (c = (decimal_value (num_prefix))) ” 
  &&  “ (i = (Zlength (num_prefix))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_len) ” 
  &&  “ (FractionString x_chars x_num x_den ) ” 
  &&  “ (FractionString n_chars n_num n_den ) ” 
  &&  “ (x_num <= INT_MAX) ” 
  &&  “ (x_den <= INT_MAX) ” 
  &&  “ (n_num <= INT_MAX) ” 
  &&  “ (n_den <= INT_MAX) ” 
  &&  “ ((x_num * n_num ) <= INT_MAX) ” 
  &&  “ ((x_den * n_den ) <= INT_MAX) ”
  &&  (CharArray.full n_pre (n_len + 1 ) (app (n_chars) ((cons (0) (nil)))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len_local" ) )) # Int  |-> x_len)
  **  ((( &( "n_len_local" ) )) # Int  |-> n_len)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> x_num)
  **  ((( &( "b" ) )) # Int  |-> x_den)
  **  (CharArray.full x_pre (x_len + 1 ) (app (x_chars) ((cons (0) (nil)))) )
|--
  “ (47 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 47) ”
.

Definition p144_simplify_safety_wit_23 := 
forall (n_pre: Z) (x_pre: Z) (n_den: Z) (n_num: Z) (x_den: Z) (x_num: Z) (n_len: Z) (x_len: Z) (n_chars: (@list Z)) (x_chars: (@list Z)) (i: Z) (c: Z) (num_prefix: (@list Z)) (num_suffix: (@list Z)) (den_digits: (@list Z)) ,
  “ ((Znth i (app (n_chars) ((cons (0) (nil)))) 0) <> 47) ” 
  &&  “ (0 <= (x_len + 1 )) ” 
  &&  “ (n_chars = (app (num_prefix) ((app (num_suffix) ((cons (47) (den_digits))))))) ” 
  &&  “ (c = (decimal_value (num_prefix))) ” 
  &&  “ (i = (Zlength (num_prefix))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_len) ” 
  &&  “ (FractionString x_chars x_num x_den ) ” 
  &&  “ (FractionString n_chars n_num n_den ) ” 
  &&  “ (x_num <= INT_MAX) ” 
  &&  “ (x_den <= INT_MAX) ” 
  &&  “ (n_num <= INT_MAX) ” 
  &&  “ (n_den <= INT_MAX) ” 
  &&  “ ((x_num * n_num ) <= INT_MAX) ” 
  &&  “ ((x_den * n_den ) <= INT_MAX) ”
  &&  (CharArray.full n_pre (n_len + 1 ) (app (n_chars) ((cons (0) (nil)))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len_local" ) )) # Int  |-> x_len)
  **  ((( &( "n_len_local" ) )) # Int  |-> n_len)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> x_num)
  **  ((( &( "b" ) )) # Int  |-> x_den)
  **  (CharArray.full x_pre (x_len + 1 ) (app (x_chars) ((cons (0) (nil)))) )
|--
  “ (((c * 10 ) + ((Znth i (app (n_chars) ((cons (0) (nil)))) 0) - 48 ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((c * 10 ) + ((Znth i (app (n_chars) ((cons (0) (nil)))) 0) - 48 ) )) ”
.

Definition p144_simplify_safety_wit_24 := 
forall (n_pre: Z) (x_pre: Z) (n_den: Z) (n_num: Z) (x_den: Z) (x_num: Z) (n_len: Z) (x_len: Z) (n_chars: (@list Z)) (x_chars: (@list Z)) (i: Z) (c: Z) (num_prefix: (@list Z)) (num_suffix: (@list Z)) (den_digits: (@list Z)) ,
  “ ((Znth i (app (n_chars) ((cons (0) (nil)))) 0) <> 47) ” 
  &&  “ (0 <= (x_len + 1 )) ” 
  &&  “ (n_chars = (app (num_prefix) ((app (num_suffix) ((cons (47) (den_digits))))))) ” 
  &&  “ (c = (decimal_value (num_prefix))) ” 
  &&  “ (i = (Zlength (num_prefix))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_len) ” 
  &&  “ (FractionString x_chars x_num x_den ) ” 
  &&  “ (FractionString n_chars n_num n_den ) ” 
  &&  “ (x_num <= INT_MAX) ” 
  &&  “ (x_den <= INT_MAX) ” 
  &&  “ (n_num <= INT_MAX) ” 
  &&  “ (n_den <= INT_MAX) ” 
  &&  “ ((x_num * n_num ) <= INT_MAX) ” 
  &&  “ ((x_den * n_den ) <= INT_MAX) ”
  &&  (CharArray.full n_pre (n_len + 1 ) (app (n_chars) ((cons (0) (nil)))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len_local" ) )) # Int  |-> x_len)
  **  ((( &( "n_len_local" ) )) # Int  |-> n_len)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> x_num)
  **  ((( &( "b" ) )) # Int  |-> x_den)
  **  (CharArray.full x_pre (x_len + 1 ) (app (x_chars) ((cons (0) (nil)))) )
|--
  “ (((Znth i (app (n_chars) ((cons (0) (nil)))) 0) - 48 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth i (app (n_chars) ((cons (0) (nil)))) 0) - 48 )) ”
.

Definition p144_simplify_safety_wit_25 := 
forall (n_pre: Z) (x_pre: Z) (n_den: Z) (n_num: Z) (x_den: Z) (x_num: Z) (n_len: Z) (x_len: Z) (n_chars: (@list Z)) (x_chars: (@list Z)) (i: Z) (c: Z) (num_prefix: (@list Z)) (num_suffix: (@list Z)) (den_digits: (@list Z)) ,
  “ ((Znth i (app (n_chars) ((cons (0) (nil)))) 0) <> 47) ” 
  &&  “ (0 <= (x_len + 1 )) ” 
  &&  “ (n_chars = (app (num_prefix) ((app (num_suffix) ((cons (47) (den_digits))))))) ” 
  &&  “ (c = (decimal_value (num_prefix))) ” 
  &&  “ (i = (Zlength (num_prefix))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_len) ” 
  &&  “ (FractionString x_chars x_num x_den ) ” 
  &&  “ (FractionString n_chars n_num n_den ) ” 
  &&  “ (x_num <= INT_MAX) ” 
  &&  “ (x_den <= INT_MAX) ” 
  &&  “ (n_num <= INT_MAX) ” 
  &&  “ (n_den <= INT_MAX) ” 
  &&  “ ((x_num * n_num ) <= INT_MAX) ” 
  &&  “ ((x_den * n_den ) <= INT_MAX) ”
  &&  (CharArray.full n_pre (n_len + 1 ) (app (n_chars) ((cons (0) (nil)))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len_local" ) )) # Int  |-> x_len)
  **  ((( &( "n_len_local" ) )) # Int  |-> n_len)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> x_num)
  **  ((( &( "b" ) )) # Int  |-> x_den)
  **  (CharArray.full x_pre (x_len + 1 ) (app (x_chars) ((cons (0) (nil)))) )
|--
  “ ((c * 10 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (c * 10 )) ”
.

Definition p144_simplify_safety_wit_26 := 
forall (n_pre: Z) (x_pre: Z) (n_den: Z) (n_num: Z) (x_den: Z) (x_num: Z) (n_len: Z) (x_len: Z) (n_chars: (@list Z)) (x_chars: (@list Z)) (i: Z) (c: Z) (num_prefix: (@list Z)) (num_suffix: (@list Z)) (den_digits: (@list Z)) ,
  “ ((Znth i (app (n_chars) ((cons (0) (nil)))) 0) <> 47) ” 
  &&  “ (0 <= (x_len + 1 )) ” 
  &&  “ (n_chars = (app (num_prefix) ((app (num_suffix) ((cons (47) (den_digits))))))) ” 
  &&  “ (c = (decimal_value (num_prefix))) ” 
  &&  “ (i = (Zlength (num_prefix))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_len) ” 
  &&  “ (FractionString x_chars x_num x_den ) ” 
  &&  “ (FractionString n_chars n_num n_den ) ” 
  &&  “ (x_num <= INT_MAX) ” 
  &&  “ (x_den <= INT_MAX) ” 
  &&  “ (n_num <= INT_MAX) ” 
  &&  “ (n_den <= INT_MAX) ” 
  &&  “ ((x_num * n_num ) <= INT_MAX) ” 
  &&  “ ((x_den * n_den ) <= INT_MAX) ”
  &&  (CharArray.full n_pre (n_len + 1 ) (app (n_chars) ((cons (0) (nil)))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len_local" ) )) # Int  |-> x_len)
  **  ((( &( "n_len_local" ) )) # Int  |-> n_len)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> x_num)
  **  ((( &( "b" ) )) # Int  |-> x_den)
  **  (CharArray.full x_pre (x_len + 1 ) (app (x_chars) ((cons (0) (nil)))) )
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p144_simplify_safety_wit_27 := 
forall (n_pre: Z) (x_pre: Z) (n_den: Z) (n_num: Z) (x_den: Z) (x_num: Z) (n_len: Z) (x_len: Z) (n_chars: (@list Z)) (x_chars: (@list Z)) (i: Z) (c: Z) (num_prefix: (@list Z)) (num_suffix: (@list Z)) (den_digits: (@list Z)) ,
  “ ((Znth i (app (n_chars) ((cons (0) (nil)))) 0) <> 47) ” 
  &&  “ (0 <= (x_len + 1 )) ” 
  &&  “ (n_chars = (app (num_prefix) ((app (num_suffix) ((cons (47) (den_digits))))))) ” 
  &&  “ (c = (decimal_value (num_prefix))) ” 
  &&  “ (i = (Zlength (num_prefix))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_len) ” 
  &&  “ (FractionString x_chars x_num x_den ) ” 
  &&  “ (FractionString n_chars n_num n_den ) ” 
  &&  “ (x_num <= INT_MAX) ” 
  &&  “ (x_den <= INT_MAX) ” 
  &&  “ (n_num <= INT_MAX) ” 
  &&  “ (n_den <= INT_MAX) ” 
  &&  “ ((x_num * n_num ) <= INT_MAX) ” 
  &&  “ ((x_den * n_den ) <= INT_MAX) ”
  &&  (CharArray.full n_pre (n_len + 1 ) (app (n_chars) ((cons (0) (nil)))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len_local" ) )) # Int  |-> x_len)
  **  ((( &( "n_len_local" ) )) # Int  |-> n_len)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> x_num)
  **  ((( &( "b" ) )) # Int  |-> x_den)
  **  (CharArray.full x_pre (x_len + 1 ) (app (x_chars) ((cons (0) (nil)))) )
|--
  “ (48 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 48) ”
.

Definition p144_simplify_safety_wit_28 := 
forall (n_pre: Z) (x_pre: Z) (n_den: Z) (n_num: Z) (x_den: Z) (x_num: Z) (n_len: Z) (x_len: Z) (n_chars: (@list Z)) (x_chars: (@list Z)) (i: Z) (c: Z) (num_prefix: (@list Z)) (num_suffix: (@list Z)) (den_digits: (@list Z)) ,
  “ ((Znth i (app (n_chars) ((cons (0) (nil)))) 0) <> 47) ” 
  &&  “ (0 <= (x_len + 1 )) ” 
  &&  “ (n_chars = (app (num_prefix) ((app (num_suffix) ((cons (47) (den_digits))))))) ” 
  &&  “ (c = (decimal_value (num_prefix))) ” 
  &&  “ (i = (Zlength (num_prefix))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_len) ” 
  &&  “ (FractionString x_chars x_num x_den ) ” 
  &&  “ (FractionString n_chars n_num n_den ) ” 
  &&  “ (x_num <= INT_MAX) ” 
  &&  “ (x_den <= INT_MAX) ” 
  &&  “ (n_num <= INT_MAX) ” 
  &&  “ (n_den <= INT_MAX) ” 
  &&  “ ((x_num * n_num ) <= INT_MAX) ” 
  &&  “ ((x_den * n_den ) <= INT_MAX) ”
  &&  (CharArray.full n_pre (n_len + 1 ) (app (n_chars) ((cons (0) (nil)))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len_local" ) )) # Int  |-> x_len)
  **  ((( &( "n_len_local" ) )) # Int  |-> n_len)
  **  ((( &( "c" ) )) # Int  |-> ((c * 10 ) + ((Znth i (app (n_chars) ((cons (0) (nil)))) 0) - 48 ) ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> x_num)
  **  ((( &( "b" ) )) # Int  |-> x_den)
  **  (CharArray.full x_pre (x_len + 1 ) (app (x_chars) ((cons (0) (nil)))) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p144_simplify_safety_wit_29 := 
forall (n_pre: Z) (x_pre: Z) (n_den: Z) (n_num: Z) (x_den: Z) (x_num: Z) (n_len: Z) (x_len: Z) (n_chars: (@list Z)) (x_chars: (@list Z)) (i: Z) (c: Z) (num_prefix: (@list Z)) (num_suffix: (@list Z)) (den_digits: (@list Z)) ,
  “ ((Znth i (app (n_chars) ((cons (0) (nil)))) 0) = 47) ” 
  &&  “ (0 <= (x_len + 1 )) ” 
  &&  “ (n_chars = (app (num_prefix) ((app (num_suffix) ((cons (47) (den_digits))))))) ” 
  &&  “ (c = (decimal_value (num_prefix))) ” 
  &&  “ (i = (Zlength (num_prefix))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_len) ” 
  &&  “ (FractionString x_chars x_num x_den ) ” 
  &&  “ (FractionString n_chars n_num n_den ) ” 
  &&  “ (x_num <= INT_MAX) ” 
  &&  “ (x_den <= INT_MAX) ” 
  &&  “ (n_num <= INT_MAX) ” 
  &&  “ (n_den <= INT_MAX) ” 
  &&  “ ((x_num * n_num ) <= INT_MAX) ” 
  &&  “ ((x_den * n_den ) <= INT_MAX) ”
  &&  (CharArray.full n_pre (n_len + 1 ) (app (n_chars) ((cons (0) (nil)))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len_local" ) )) # Int  |-> x_len)
  **  ((( &( "n_len_local" ) )) # Int  |-> n_len)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> x_num)
  **  ((( &( "b" ) )) # Int  |-> x_den)
  **  (CharArray.full x_pre (x_len + 1 ) (app (x_chars) ((cons (0) (nil)))) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p144_simplify_safety_wit_30 := 
forall (n_pre: Z) (x_pre: Z) (n_den: Z) (n_num: Z) (x_den: Z) (x_num: Z) (n_len: Z) (x_len: Z) (n_chars: (@list Z)) (x_chars: (@list Z)) (i: Z) (c: Z) (num_prefix: (@list Z)) (num_suffix: (@list Z)) (den_digits: (@list Z)) ,
  “ ((Znth i (app (n_chars) ((cons (0) (nil)))) 0) = 47) ” 
  &&  “ (0 <= (x_len + 1 )) ” 
  &&  “ (n_chars = (app (num_prefix) ((app (num_suffix) ((cons (47) (den_digits))))))) ” 
  &&  “ (c = (decimal_value (num_prefix))) ” 
  &&  “ (i = (Zlength (num_prefix))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_len) ” 
  &&  “ (FractionString x_chars x_num x_den ) ” 
  &&  “ (FractionString n_chars n_num n_den ) ” 
  &&  “ (x_num <= INT_MAX) ” 
  &&  “ (x_den <= INT_MAX) ” 
  &&  “ (n_num <= INT_MAX) ” 
  &&  “ (n_den <= INT_MAX) ” 
  &&  “ ((x_num * n_num ) <= INT_MAX) ” 
  &&  “ ((x_den * n_den ) <= INT_MAX) ”
  &&  (CharArray.full n_pre (n_len + 1 ) (app (n_chars) ((cons (0) (nil)))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len_local" ) )) # Int  |-> x_len)
  **  ((( &( "n_len_local" ) )) # Int  |-> n_len)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Int  |-> x_num)
  **  ((( &( "b" ) )) # Int  |-> x_den)
  **  (CharArray.full x_pre (x_len + 1 ) (app (x_chars) ((cons (0) (nil)))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p144_simplify_safety_wit_31 := 
forall (n_pre: Z) (x_pre: Z) (n_den: Z) (n_num: Z) (x_den: Z) (x_num: Z) (n_len: Z) (x_len: Z) (n_chars: (@list Z)) (x_chars: (@list Z)) (i: Z) (d: Z) (num_digits: (@list Z)) (den_prefix: (@list Z)) (den_suffix: (@list Z)) ,
  “ (0 <= (x_len + 1 )) ” 
  &&  “ (i < n_len) ” 
  &&  “ (n_chars = (app (num_digits) ((cons (47) ((app (den_prefix) (den_suffix))))))) ” 
  &&  “ (d = (decimal_value (den_prefix))) ” 
  &&  “ (i = (((Zlength (num_digits)) + 1 ) + (Zlength (den_prefix)) )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_len) ” 
  &&  “ (FractionString x_chars x_num x_den ) ” 
  &&  “ (FractionString n_chars n_num n_den ) ” 
  &&  “ (x_num <= INT_MAX) ” 
  &&  “ (x_den <= INT_MAX) ” 
  &&  “ (n_num <= INT_MAX) ” 
  &&  “ (n_den <= INT_MAX) ” 
  &&  “ ((x_num * n_num ) <= INT_MAX) ” 
  &&  “ ((x_den * n_den ) <= INT_MAX) ”
  &&  (CharArray.full n_pre (n_len + 1 ) (app (n_chars) ((cons (0) (nil)))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len_local" ) )) # Int  |-> x_len)
  **  ((( &( "n_len_local" ) )) # Int  |-> n_len)
  **  ((( &( "a" ) )) # Int  |-> x_num)
  **  ((( &( "b" ) )) # Int  |-> x_den)
  **  ((( &( "c" ) )) # Int  |-> n_num)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full x_pre (x_len + 1 ) (app (x_chars) ((cons (0) (nil)))) )
|--
  “ (((d * 10 ) + ((Znth i (app (n_chars) ((cons (0) (nil)))) 0) - 48 ) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((d * 10 ) + ((Znth i (app (n_chars) ((cons (0) (nil)))) 0) - 48 ) )) ”
.

Definition p144_simplify_safety_wit_32 := 
forall (n_pre: Z) (x_pre: Z) (n_den: Z) (n_num: Z) (x_den: Z) (x_num: Z) (n_len: Z) (x_len: Z) (n_chars: (@list Z)) (x_chars: (@list Z)) (i: Z) (d: Z) (num_digits: (@list Z)) (den_prefix: (@list Z)) (den_suffix: (@list Z)) ,
  “ (0 <= (x_len + 1 )) ” 
  &&  “ (i < n_len) ” 
  &&  “ (n_chars = (app (num_digits) ((cons (47) ((app (den_prefix) (den_suffix))))))) ” 
  &&  “ (d = (decimal_value (den_prefix))) ” 
  &&  “ (i = (((Zlength (num_digits)) + 1 ) + (Zlength (den_prefix)) )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_len) ” 
  &&  “ (FractionString x_chars x_num x_den ) ” 
  &&  “ (FractionString n_chars n_num n_den ) ” 
  &&  “ (x_num <= INT_MAX) ” 
  &&  “ (x_den <= INT_MAX) ” 
  &&  “ (n_num <= INT_MAX) ” 
  &&  “ (n_den <= INT_MAX) ” 
  &&  “ ((x_num * n_num ) <= INT_MAX) ” 
  &&  “ ((x_den * n_den ) <= INT_MAX) ”
  &&  (CharArray.full n_pre (n_len + 1 ) (app (n_chars) ((cons (0) (nil)))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len_local" ) )) # Int  |-> x_len)
  **  ((( &( "n_len_local" ) )) # Int  |-> n_len)
  **  ((( &( "a" ) )) # Int  |-> x_num)
  **  ((( &( "b" ) )) # Int  |-> x_den)
  **  ((( &( "c" ) )) # Int  |-> n_num)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full x_pre (x_len + 1 ) (app (x_chars) ((cons (0) (nil)))) )
|--
  “ (((Znth i (app (n_chars) ((cons (0) (nil)))) 0) - 48 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth i (app (n_chars) ((cons (0) (nil)))) 0) - 48 )) ”
.

Definition p144_simplify_safety_wit_33 := 
forall (n_pre: Z) (x_pre: Z) (n_den: Z) (n_num: Z) (x_den: Z) (x_num: Z) (n_len: Z) (x_len: Z) (n_chars: (@list Z)) (x_chars: (@list Z)) (i: Z) (d: Z) (num_digits: (@list Z)) (den_prefix: (@list Z)) (den_suffix: (@list Z)) ,
  “ (i < n_len) ” 
  &&  “ (n_chars = (app (num_digits) ((cons (47) ((app (den_prefix) (den_suffix))))))) ” 
  &&  “ (d = (decimal_value (den_prefix))) ” 
  &&  “ (i = (((Zlength (num_digits)) + 1 ) + (Zlength (den_prefix)) )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_len) ” 
  &&  “ (FractionString x_chars x_num x_den ) ” 
  &&  “ (FractionString n_chars n_num n_den ) ” 
  &&  “ (x_num <= INT_MAX) ” 
  &&  “ (x_den <= INT_MAX) ” 
  &&  “ (n_num <= INT_MAX) ” 
  &&  “ (n_den <= INT_MAX) ” 
  &&  “ ((x_num * n_num ) <= INT_MAX) ” 
  &&  “ ((x_den * n_den ) <= INT_MAX) ”
  &&  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len_local" ) )) # Int  |-> x_len)
  **  ((( &( "n_len_local" ) )) # Int  |-> n_len)
  **  ((( &( "a" ) )) # Int  |-> x_num)
  **  ((( &( "b" ) )) # Int  |-> x_den)
  **  ((( &( "c" ) )) # Int  |-> n_num)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full x_pre (x_len + 1 ) (app (x_chars) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (n_len + 1 ) (app (n_chars) ((cons (0) (nil)))) )
|--
  “ ((d * 10 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (d * 10 )) ”
.

Definition p144_simplify_safety_wit_34 := 
forall (n_pre: Z) (x_pre: Z) (n_den: Z) (n_num: Z) (x_den: Z) (x_num: Z) (n_len: Z) (x_len: Z) (n_chars: (@list Z)) (x_chars: (@list Z)) (i: Z) (d: Z) (num_digits: (@list Z)) (den_prefix: (@list Z)) (den_suffix: (@list Z)) ,
  “ (i < n_len) ” 
  &&  “ (n_chars = (app (num_digits) ((cons (47) ((app (den_prefix) (den_suffix))))))) ” 
  &&  “ (d = (decimal_value (den_prefix))) ” 
  &&  “ (i = (((Zlength (num_digits)) + 1 ) + (Zlength (den_prefix)) )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_len) ” 
  &&  “ (FractionString x_chars x_num x_den ) ” 
  &&  “ (FractionString n_chars n_num n_den ) ” 
  &&  “ (x_num <= INT_MAX) ” 
  &&  “ (x_den <= INT_MAX) ” 
  &&  “ (n_num <= INT_MAX) ” 
  &&  “ (n_den <= INT_MAX) ” 
  &&  “ ((x_num * n_num ) <= INT_MAX) ” 
  &&  “ ((x_den * n_den ) <= INT_MAX) ”
  &&  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len_local" ) )) # Int  |-> x_len)
  **  ((( &( "n_len_local" ) )) # Int  |-> n_len)
  **  ((( &( "a" ) )) # Int  |-> x_num)
  **  ((( &( "b" ) )) # Int  |-> x_den)
  **  ((( &( "c" ) )) # Int  |-> n_num)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full x_pre (x_len + 1 ) (app (x_chars) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (n_len + 1 ) (app (n_chars) ((cons (0) (nil)))) )
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p144_simplify_safety_wit_35 := 
forall (n_pre: Z) (x_pre: Z) (n_den: Z) (n_num: Z) (x_den: Z) (x_num: Z) (n_len: Z) (x_len: Z) (n_chars: (@list Z)) (x_chars: (@list Z)) (i: Z) (d: Z) (num_digits: (@list Z)) (den_prefix: (@list Z)) (den_suffix: (@list Z)) ,
  “ (0 <= (x_len + 1 )) ” 
  &&  “ (i < n_len) ” 
  &&  “ (n_chars = (app (num_digits) ((cons (47) ((app (den_prefix) (den_suffix))))))) ” 
  &&  “ (d = (decimal_value (den_prefix))) ” 
  &&  “ (i = (((Zlength (num_digits)) + 1 ) + (Zlength (den_prefix)) )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_len) ” 
  &&  “ (FractionString x_chars x_num x_den ) ” 
  &&  “ (FractionString n_chars n_num n_den ) ” 
  &&  “ (x_num <= INT_MAX) ” 
  &&  “ (x_den <= INT_MAX) ” 
  &&  “ (n_num <= INT_MAX) ” 
  &&  “ (n_den <= INT_MAX) ” 
  &&  “ ((x_num * n_num ) <= INT_MAX) ” 
  &&  “ ((x_den * n_den ) <= INT_MAX) ”
  &&  (CharArray.full n_pre (n_len + 1 ) (app (n_chars) ((cons (0) (nil)))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len_local" ) )) # Int  |-> x_len)
  **  ((( &( "n_len_local" ) )) # Int  |-> n_len)
  **  ((( &( "a" ) )) # Int  |-> x_num)
  **  ((( &( "b" ) )) # Int  |-> x_den)
  **  ((( &( "c" ) )) # Int  |-> n_num)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full x_pre (x_len + 1 ) (app (x_chars) ((cons (0) (nil)))) )
|--
  “ (48 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 48) ”
.

Definition p144_simplify_safety_wit_36 := 
forall (n_pre: Z) (x_pre: Z) (n_den: Z) (n_num: Z) (x_den: Z) (x_num: Z) (n_len: Z) (x_len: Z) (n_chars: (@list Z)) (x_chars: (@list Z)) (i: Z) (d: Z) (num_digits: (@list Z)) (den_prefix: (@list Z)) (den_suffix: (@list Z)) ,
  “ (0 <= (x_len + 1 )) ” 
  &&  “ (i < n_len) ” 
  &&  “ (n_chars = (app (num_digits) ((cons (47) ((app (den_prefix) (den_suffix))))))) ” 
  &&  “ (d = (decimal_value (den_prefix))) ” 
  &&  “ (i = (((Zlength (num_digits)) + 1 ) + (Zlength (den_prefix)) )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_len) ” 
  &&  “ (FractionString x_chars x_num x_den ) ” 
  &&  “ (FractionString n_chars n_num n_den ) ” 
  &&  “ (x_num <= INT_MAX) ” 
  &&  “ (x_den <= INT_MAX) ” 
  &&  “ (n_num <= INT_MAX) ” 
  &&  “ (n_den <= INT_MAX) ” 
  &&  “ ((x_num * n_num ) <= INT_MAX) ” 
  &&  “ ((x_den * n_den ) <= INT_MAX) ”
  &&  (CharArray.full n_pre (n_len + 1 ) (app (n_chars) ((cons (0) (nil)))) )
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len_local" ) )) # Int  |-> x_len)
  **  ((( &( "n_len_local" ) )) # Int  |-> n_len)
  **  ((( &( "a" ) )) # Int  |-> x_num)
  **  ((( &( "b" ) )) # Int  |-> x_den)
  **  ((( &( "c" ) )) # Int  |-> n_num)
  **  ((( &( "d" ) )) # Int  |-> ((d * 10 ) + ((Znth i (app (n_chars) ((cons (0) (nil)))) 0) - 48 ) ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full x_pre (x_len + 1 ) (app (x_chars) ((cons (0) (nil)))) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p144_simplify_safety_wit_37 := 
forall (n_pre: Z) (x_pre: Z) (n_den: Z) (n_num: Z) (x_den: Z) (x_num: Z) (n_len: Z) (x_len: Z) (n_chars: (@list Z)) (x_chars: (@list Z)) (i: Z) (d: Z) (num_digits: (@list Z)) (den_prefix: (@list Z)) (den_suffix: (@list Z)) ,
  “ (i >= n_len) ” 
  &&  “ (n_chars = (app (num_digits) ((cons (47) ((app (den_prefix) (den_suffix))))))) ” 
  &&  “ (d = (decimal_value (den_prefix))) ” 
  &&  “ (i = (((Zlength (num_digits)) + 1 ) + (Zlength (den_prefix)) )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_len) ” 
  &&  “ (FractionString x_chars x_num x_den ) ” 
  &&  “ (FractionString n_chars n_num n_den ) ” 
  &&  “ (x_num <= INT_MAX) ” 
  &&  “ (x_den <= INT_MAX) ” 
  &&  “ (n_num <= INT_MAX) ” 
  &&  “ (n_den <= INT_MAX) ” 
  &&  “ ((x_num * n_num ) <= INT_MAX) ” 
  &&  “ ((x_den * n_den ) <= INT_MAX) ”
  &&  ((( &( "product_num" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len_local" ) )) # Int  |-> x_len)
  **  ((( &( "n_len_local" ) )) # Int  |-> n_len)
  **  ((( &( "a" ) )) # Int  |-> x_num)
  **  ((( &( "b" ) )) # Int  |-> x_den)
  **  ((( &( "c" ) )) # Int  |-> n_num)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full x_pre (x_len + 1 ) (app (x_chars) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (n_len + 1 ) (app (n_chars) ((cons (0) (nil)))) )
|--
  “ ((x_num * n_num ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (x_num * n_num )) ”
.

Definition p144_simplify_safety_wit_38 := 
forall (n_pre: Z) (x_pre: Z) (n_den: Z) (n_num: Z) (x_den: Z) (x_num: Z) (n_len: Z) (x_len: Z) (n_chars: (@list Z)) (x_chars: (@list Z)) (i: Z) (d: Z) (num_digits: (@list Z)) (den_prefix: (@list Z)) (den_suffix: (@list Z)) ,
  “ (i >= n_len) ” 
  &&  “ (n_chars = (app (num_digits) ((cons (47) ((app (den_prefix) (den_suffix))))))) ” 
  &&  “ (d = (decimal_value (den_prefix))) ” 
  &&  “ (i = (((Zlength (num_digits)) + 1 ) + (Zlength (den_prefix)) )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_len) ” 
  &&  “ (FractionString x_chars x_num x_den ) ” 
  &&  “ (FractionString n_chars n_num n_den ) ” 
  &&  “ (x_num <= INT_MAX) ” 
  &&  “ (x_den <= INT_MAX) ” 
  &&  “ (n_num <= INT_MAX) ” 
  &&  “ (n_den <= INT_MAX) ” 
  &&  “ ((x_num * n_num ) <= INT_MAX) ” 
  &&  “ ((x_den * n_den ) <= INT_MAX) ”
  &&  ((( &( "product_den" ) )) # Int  |->_)
  **  ((( &( "product_num" ) )) # Int  |-> (x_num * n_num ))
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len_local" ) )) # Int  |-> x_len)
  **  ((( &( "n_len_local" ) )) # Int  |-> n_len)
  **  ((( &( "a" ) )) # Int  |-> x_num)
  **  ((( &( "b" ) )) # Int  |-> x_den)
  **  ((( &( "c" ) )) # Int  |-> n_num)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full x_pre (x_len + 1 ) (app (x_chars) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (n_len + 1 ) (app (n_chars) ((cons (0) (nil)))) )
|--
  “ ((x_den * d ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (x_den * d )) ”
.

Definition p144_simplify_safety_wit_39 := 
forall (n_pre: Z) (x_pre: Z) (n_den: Z) (n_num: Z) (x_den: Z) (x_num: Z) (n_len: Z) (x_len: Z) (n_chars: (@list Z)) (x_chars: (@list Z)) (i: Z) (d: Z) (num_digits: (@list Z)) (den_prefix: (@list Z)) (den_suffix: (@list Z)) ,
  “ (i >= n_len) ” 
  &&  “ (n_chars = (app (num_digits) ((cons (47) ((app (den_prefix) (den_suffix))))))) ” 
  &&  “ (d = (decimal_value (den_prefix))) ” 
  &&  “ (i = (((Zlength (num_digits)) + 1 ) + (Zlength (den_prefix)) )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_len) ” 
  &&  “ (FractionString x_chars x_num x_den ) ” 
  &&  “ (FractionString n_chars n_num n_den ) ” 
  &&  “ (x_num <= INT_MAX) ” 
  &&  “ (x_den <= INT_MAX) ” 
  &&  “ (n_num <= INT_MAX) ” 
  &&  “ (n_den <= INT_MAX) ” 
  &&  “ ((x_num * n_num ) <= INT_MAX) ” 
  &&  “ ((x_den * n_den ) <= INT_MAX) ”
  &&  ((( &( "product_den" ) )) # Int  |-> (x_den * d ))
  **  ((( &( "product_num" ) )) # Int  |-> (x_num * n_num ))
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len_local" ) )) # Int  |-> x_len)
  **  ((( &( "n_len_local" ) )) # Int  |-> n_len)
  **  ((( &( "a" ) )) # Int  |-> x_num)
  **  ((( &( "b" ) )) # Int  |-> x_den)
  **  ((( &( "c" ) )) # Int  |-> n_num)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full x_pre (x_len + 1 ) (app (x_chars) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (n_len + 1 ) (app (n_chars) ((cons (0) (nil)))) )
|--
  “ (((x_num * n_num ) <> (INT_MIN)) \/ ((x_den * d ) <> (-1))) ” 
  &&  “ ((x_den * d ) <> 0) ”
.

Definition p144_simplify_safety_wit_40 := 
forall (n_pre: Z) (x_pre: Z) (n_den: Z) (n_num: Z) (x_den: Z) (x_num: Z) (n_len: Z) (x_len: Z) (n_chars: (@list Z)) (x_chars: (@list Z)) (i: Z) (d: Z) (num_digits: (@list Z)) (den_prefix: (@list Z)) (den_suffix: (@list Z)) ,
  “ (i >= n_len) ” 
  &&  “ (n_chars = (app (num_digits) ((cons (47) ((app (den_prefix) (den_suffix))))))) ” 
  &&  “ (d = (decimal_value (den_prefix))) ” 
  &&  “ (i = (((Zlength (num_digits)) + 1 ) + (Zlength (den_prefix)) )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_len) ” 
  &&  “ (FractionString x_chars x_num x_den ) ” 
  &&  “ (FractionString n_chars n_num n_den ) ” 
  &&  “ (x_num <= INT_MAX) ” 
  &&  “ (x_den <= INT_MAX) ” 
  &&  “ (n_num <= INT_MAX) ” 
  &&  “ (n_den <= INT_MAX) ” 
  &&  “ ((x_num * n_num ) <= INT_MAX) ” 
  &&  “ ((x_den * n_den ) <= INT_MAX) ”
  &&  ((( &( "product_den" ) )) # Int  |-> (x_den * d ))
  **  ((( &( "product_num" ) )) # Int  |-> (x_num * n_num ))
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len_local" ) )) # Int  |-> x_len)
  **  ((( &( "n_len_local" ) )) # Int  |-> n_len)
  **  ((( &( "a" ) )) # Int  |-> x_num)
  **  ((( &( "b" ) )) # Int  |-> x_den)
  **  ((( &( "c" ) )) # Int  |-> n_num)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full x_pre (x_len + 1 ) (app (x_chars) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (n_len + 1 ) (app (n_chars) ((cons (0) (nil)))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p144_simplify_safety_wit_41 := 
forall (n_pre: Z) (x_pre: Z) (n_den: Z) (n_num: Z) (x_den: Z) (x_num: Z) (n_len: Z) (x_len: Z) (n_chars: (@list Z)) (x_chars: (@list Z)) (i: Z) (d: Z) (num_digits: (@list Z)) (den_prefix: (@list Z)) (den_suffix: (@list Z)) ,
  “ (((x_num * n_num ) % ( (x_den * d ) ) ) = 0) ” 
  &&  “ (i >= n_len) ” 
  &&  “ (n_chars = (app (num_digits) ((cons (47) ((app (den_prefix) (den_suffix))))))) ” 
  &&  “ (d = (decimal_value (den_prefix))) ” 
  &&  “ (i = (((Zlength (num_digits)) + 1 ) + (Zlength (den_prefix)) )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_len) ” 
  &&  “ (FractionString x_chars x_num x_den ) ” 
  &&  “ (FractionString n_chars n_num n_den ) ” 
  &&  “ (x_num <= INT_MAX) ” 
  &&  “ (x_den <= INT_MAX) ” 
  &&  “ (n_num <= INT_MAX) ” 
  &&  “ (n_den <= INT_MAX) ” 
  &&  “ ((x_num * n_num ) <= INT_MAX) ” 
  &&  “ ((x_den * n_den ) <= INT_MAX) ”
  &&  ((( &( "product_den" ) )) # Int  |-> (x_den * d ))
  **  ((( &( "product_num" ) )) # Int  |-> (x_num * n_num ))
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len_local" ) )) # Int  |-> x_len)
  **  ((( &( "n_len_local" ) )) # Int  |-> n_len)
  **  ((( &( "a" ) )) # Int  |-> x_num)
  **  ((( &( "b" ) )) # Int  |-> x_den)
  **  ((( &( "c" ) )) # Int  |-> n_num)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full x_pre (x_len + 1 ) (app (x_chars) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (n_len + 1 ) (app (n_chars) ((cons (0) (nil)))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p144_simplify_safety_wit_42 := 
forall (n_pre: Z) (x_pre: Z) (n_den: Z) (n_num: Z) (x_den: Z) (x_num: Z) (n_len: Z) (x_len: Z) (n_chars: (@list Z)) (x_chars: (@list Z)) (i: Z) (d: Z) (num_digits: (@list Z)) (den_prefix: (@list Z)) (den_suffix: (@list Z)) ,
  “ (((x_num * n_num ) % ( (x_den * d ) ) ) <> 0) ” 
  &&  “ (i >= n_len) ” 
  &&  “ (n_chars = (app (num_digits) ((cons (47) ((app (den_prefix) (den_suffix))))))) ” 
  &&  “ (d = (decimal_value (den_prefix))) ” 
  &&  “ (i = (((Zlength (num_digits)) + 1 ) + (Zlength (den_prefix)) )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_len) ” 
  &&  “ (FractionString x_chars x_num x_den ) ” 
  &&  “ (FractionString n_chars n_num n_den ) ” 
  &&  “ (x_num <= INT_MAX) ” 
  &&  “ (x_den <= INT_MAX) ” 
  &&  “ (n_num <= INT_MAX) ” 
  &&  “ (n_den <= INT_MAX) ” 
  &&  “ ((x_num * n_num ) <= INT_MAX) ” 
  &&  “ ((x_den * n_den ) <= INT_MAX) ”
  &&  ((( &( "product_den" ) )) # Int  |-> (x_den * d ))
  **  ((( &( "product_num" ) )) # Int  |-> (x_num * n_num ))
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len_local" ) )) # Int  |-> x_len)
  **  ((( &( "n_len_local" ) )) # Int  |-> n_len)
  **  ((( &( "a" ) )) # Int  |-> x_num)
  **  ((( &( "b" ) )) # Int  |-> x_den)
  **  ((( &( "c" ) )) # Int  |-> n_num)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full x_pre (x_len + 1 ) (app (x_chars) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (n_len + 1 ) (app (n_chars) ((cons (0) (nil)))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p144_simplify_entail_wit_1 := 
forall (n_pre: Z) (x_pre: Z) (n_den: Z) (n_num: Z) (x_den: Z) (x_num: Z) (n_len: Z) (x_len: Z) (n_chars: (@list Z)) (x_chars: (@list Z)) (retval: Z) ,
  “ (retval = x_len) ” 
  &&  “ (0 <= (n_len + 1 )) ” 
  &&  “ (0 <= x_len) ” 
  &&  “ (x_len < INT_MAX) ” 
  &&  “ (0 <= n_len) ” 
  &&  “ (n_len < INT_MAX) ” 
  &&  “ ((Zlength (x_chars)) = x_len) ” 
  &&  “ ((Zlength (n_chars)) = n_len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < x_len)) -> ((Znth (k) (x_chars) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < n_len)) -> ((Znth (k_2) (n_chars) (0)) <> 0)) ” 
  &&  “ (FractionString x_chars x_num x_den ) ” 
  &&  “ (FractionString n_chars n_num n_den ) ” 
  &&  “ (x_num <= INT_MAX) ” 
  &&  “ (x_den <= INT_MAX) ” 
  &&  “ (n_num <= INT_MAX) ” 
  &&  “ (n_den <= INT_MAX) ” 
  &&  “ ((x_num * n_num ) <= INT_MAX) ” 
  &&  “ ((x_den * n_den ) <= INT_MAX) ”
  &&  (CharArray.full x_pre (x_len + 1 ) (app (x_chars) ((cons (0) (nil)))) )
  **  ((( &( "x_len_local" ) )) # Int  |-> retval)
  **  ((( &( "d" ) )) # Int  |-> 0)
  **  ((( &( "c" ) )) # Int  |-> 0)
  **  ((( &( "b" ) )) # Int  |-> 0)
  **  (CharArray.full n_pre (n_len + 1 ) (app (n_chars) ((cons (0) (nil)))) )
|--
  EX (num_prefix: (@list Z))  (num_suffix: (@list Z))  (den_digits: (@list Z)) ,
  “ (x_chars = (app (num_prefix) ((app (num_suffix) ((cons (47) (den_digits))))))) ” 
  &&  “ (0 = (decimal_value (num_prefix))) ” 
  &&  “ (0 = (Zlength (num_prefix))) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= x_len) ” 
  &&  “ (FractionString x_chars x_num x_den ) ” 
  &&  “ (FractionString n_chars n_num n_den ) ” 
  &&  “ (x_num <= INT_MAX) ” 
  &&  “ (x_den <= INT_MAX) ” 
  &&  “ (n_num <= INT_MAX) ” 
  &&  “ (n_den <= INT_MAX) ” 
  &&  “ ((x_num * n_num ) <= INT_MAX) ” 
  &&  “ ((x_den * n_den ) <= INT_MAX) ”
  &&  (CharArray.full x_pre (x_len + 1 ) (app (x_chars) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (n_len + 1 ) (app (n_chars) ((cons (0) (nil)))) )
.

Definition p144_simplify_entail_wit_2 := 
forall (n_pre: Z) (x_pre: Z) (n_den: Z) (n_num: Z) (x_den: Z) (x_num: Z) (n_len: Z) (x_len: Z) (n_chars: (@list Z)) (x_chars: (@list Z)) (i: Z) (a: Z) (num_prefix_2: (@list Z)) (num_suffix_2: (@list Z)) (den_digits_2: (@list Z)) ,
  “ ((Znth i (app (x_chars) ((cons (0) (nil)))) 0) <> 47) ” 
  &&  “ (0 <= (n_len + 1 )) ” 
  &&  “ (x_chars = (app (num_prefix_2) ((app (num_suffix_2) ((cons (47) (den_digits_2))))))) ” 
  &&  “ (a = (decimal_value (num_prefix_2))) ” 
  &&  “ (i = (Zlength (num_prefix_2))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= x_len) ” 
  &&  “ (FractionString x_chars x_num x_den ) ” 
  &&  “ (FractionString n_chars n_num n_den ) ” 
  &&  “ (x_num <= INT_MAX) ” 
  &&  “ (x_den <= INT_MAX) ” 
  &&  “ (n_num <= INT_MAX) ” 
  &&  “ (n_den <= INT_MAX) ” 
  &&  “ ((x_num * n_num ) <= INT_MAX) ” 
  &&  “ ((x_den * n_den ) <= INT_MAX) ”
  &&  (CharArray.full x_pre (x_len + 1 ) (app (x_chars) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (n_len + 1 ) (app (n_chars) ((cons (0) (nil)))) )
|--
  EX (num_prefix: (@list Z))  (num_suffix: (@list Z))  (den_digits: (@list Z)) ,
  “ (x_chars = (app (num_prefix) ((app (num_suffix) ((cons (47) (den_digits))))))) ” 
  &&  “ (((a * 10 ) + ((Znth i (app (x_chars) ((cons (0) (nil)))) 0) - 48 ) ) = (decimal_value (num_prefix))) ” 
  &&  “ ((i + 1 ) = (Zlength (num_prefix))) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= x_len) ” 
  &&  “ (FractionString x_chars x_num x_den ) ” 
  &&  “ (FractionString n_chars n_num n_den ) ” 
  &&  “ (x_num <= INT_MAX) ” 
  &&  “ (x_den <= INT_MAX) ” 
  &&  “ (n_num <= INT_MAX) ” 
  &&  “ (n_den <= INT_MAX) ” 
  &&  “ ((x_num * n_num ) <= INT_MAX) ” 
  &&  “ ((x_den * n_den ) <= INT_MAX) ”
  &&  (CharArray.full x_pre (x_len + 1 ) (app (x_chars) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (n_len + 1 ) (app (n_chars) ((cons (0) (nil)))) )
.

Definition p144_simplify_entail_wit_3 := 
forall (n_pre: Z) (x_pre: Z) (n_den: Z) (n_num: Z) (x_den: Z) (x_num: Z) (n_len: Z) (x_len: Z) (n_chars: (@list Z)) (x_chars: (@list Z)) (i: Z) (a: Z) (num_prefix: (@list Z)) (num_suffix: (@list Z)) (den_digits: (@list Z)) ,
  “ ((Znth i (app (x_chars) ((cons (0) (nil)))) 0) = 47) ” 
  &&  “ (0 <= (n_len + 1 )) ” 
  &&  “ (x_chars = (app (num_prefix) ((app (num_suffix) ((cons (47) (den_digits))))))) ” 
  &&  “ (a = (decimal_value (num_prefix))) ” 
  &&  “ (i = (Zlength (num_prefix))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= x_len) ” 
  &&  “ (FractionString x_chars x_num x_den ) ” 
  &&  “ (FractionString n_chars n_num n_den ) ” 
  &&  “ (x_num <= INT_MAX) ” 
  &&  “ (x_den <= INT_MAX) ” 
  &&  “ (n_num <= INT_MAX) ” 
  &&  “ (n_den <= INT_MAX) ” 
  &&  “ ((x_num * n_num ) <= INT_MAX) ” 
  &&  “ ((x_den * n_den ) <= INT_MAX) ”
  &&  (CharArray.full x_pre (x_len + 1 ) (app (x_chars) ((cons (0) (nil)))) )
  **  ((( &( "a" ) )) # Int  |-> a)
  **  (CharArray.full n_pre (n_len + 1 ) (app (n_chars) ((cons (0) (nil)))) )
|--
  EX (b: Z)  (num_digits: (@list Z))  (den_prefix: (@list Z))  (den_suffix: (@list Z)) ,
  “ (x_chars = (app (num_digits) ((cons (47) ((app (den_prefix) (den_suffix))))))) ” 
  &&  “ (b = (decimal_value (den_prefix))) ” 
  &&  “ ((i + 1 ) = (((Zlength (num_digits)) + 1 ) + (Zlength (den_prefix)) )) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= x_len) ” 
  &&  “ (FractionString x_chars x_num x_den ) ” 
  &&  “ (FractionString n_chars n_num n_den ) ” 
  &&  “ (x_num <= INT_MAX) ” 
  &&  “ (x_den <= INT_MAX) ” 
  &&  “ (n_num <= INT_MAX) ” 
  &&  “ (n_den <= INT_MAX) ” 
  &&  “ ((x_num * n_num ) <= INT_MAX) ” 
  &&  “ ((x_den * n_den ) <= INT_MAX) ”
  &&  ((( &( "x_len_local" ) )) # Int  |-> x_len)
  **  ((( &( "a" ) )) # Int  |-> x_num)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  (CharArray.full x_pre (x_len + 1 ) (app (x_chars) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (n_len + 1 ) (app (n_chars) ((cons (0) (nil)))) )
.

Definition p144_simplify_entail_wit_4 := 
forall (n_pre: Z) (x_pre: Z) (n_den: Z) (n_num: Z) (x_den: Z) (x_num: Z) (n_len: Z) (x_len: Z) (n_chars: (@list Z)) (x_chars: (@list Z)) (i: Z) (b: Z) (num_digits_2: (@list Z)) (den_prefix_2: (@list Z)) (den_suffix_2: (@list Z)) ,
  “ (0 <= (n_len + 1 )) ” 
  &&  “ (i < x_len) ” 
  &&  “ (x_chars = (app (num_digits_2) ((cons (47) ((app (den_prefix_2) (den_suffix_2))))))) ” 
  &&  “ (b = (decimal_value (den_prefix_2))) ” 
  &&  “ (i = (((Zlength (num_digits_2)) + 1 ) + (Zlength (den_prefix_2)) )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= x_len) ” 
  &&  “ (FractionString x_chars x_num x_den ) ” 
  &&  “ (FractionString n_chars n_num n_den ) ” 
  &&  “ (x_num <= INT_MAX) ” 
  &&  “ (x_den <= INT_MAX) ” 
  &&  “ (n_num <= INT_MAX) ” 
  &&  “ (n_den <= INT_MAX) ” 
  &&  “ ((x_num * n_num ) <= INT_MAX) ” 
  &&  “ ((x_den * n_den ) <= INT_MAX) ”
  &&  (CharArray.full x_pre (x_len + 1 ) (app (x_chars) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (n_len + 1 ) (app (n_chars) ((cons (0) (nil)))) )
|--
  EX (num_digits: (@list Z))  (den_prefix: (@list Z))  (den_suffix: (@list Z)) ,
  “ (x_chars = (app (num_digits) ((cons (47) ((app (den_prefix) (den_suffix))))))) ” 
  &&  “ (((b * 10 ) + ((Znth i (app (x_chars) ((cons (0) (nil)))) 0) - 48 ) ) = (decimal_value (den_prefix))) ” 
  &&  “ ((i + 1 ) = (((Zlength (num_digits)) + 1 ) + (Zlength (den_prefix)) )) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= x_len) ” 
  &&  “ (FractionString x_chars x_num x_den ) ” 
  &&  “ (FractionString n_chars n_num n_den ) ” 
  &&  “ (x_num <= INT_MAX) ” 
  &&  “ (x_den <= INT_MAX) ” 
  &&  “ (n_num <= INT_MAX) ” 
  &&  “ (n_den <= INT_MAX) ” 
  &&  “ ((x_num * n_num ) <= INT_MAX) ” 
  &&  “ ((x_den * n_den ) <= INT_MAX) ”
  &&  (CharArray.full x_pre (x_len + 1 ) (app (x_chars) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (n_len + 1 ) (app (n_chars) ((cons (0) (nil)))) )
.

Definition p144_simplify_entail_wit_5 := 
forall (n_pre: Z) (x_pre: Z) (n_den: Z) (n_num: Z) (x_den: Z) (x_num: Z) (n_len: Z) (x_len: Z) (n_chars: (@list Z)) (x_chars: (@list Z)) (i: Z) (b: Z) (num_digits: (@list Z)) (den_prefix: (@list Z)) (den_suffix: (@list Z)) (retval: Z) ,
  “ (retval = n_len) ” 
  &&  “ (0 <= (x_len + 1 )) ” 
  &&  “ (i >= x_len) ” 
  &&  “ (x_chars = (app (num_digits) ((cons (47) ((app (den_prefix) (den_suffix))))))) ” 
  &&  “ (b = (decimal_value (den_prefix))) ” 
  &&  “ (i = (((Zlength (num_digits)) + 1 ) + (Zlength (den_prefix)) )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= x_len) ” 
  &&  “ (FractionString x_chars x_num x_den ) ” 
  &&  “ (FractionString n_chars n_num n_den ) ” 
  &&  “ (x_num <= INT_MAX) ” 
  &&  “ (x_den <= INT_MAX) ” 
  &&  “ (n_num <= INT_MAX) ” 
  &&  “ (n_den <= INT_MAX) ” 
  &&  “ ((x_num * n_num ) <= INT_MAX) ” 
  &&  “ ((x_den * n_den ) <= INT_MAX) ”
  &&  (CharArray.full n_pre (n_len + 1 ) (app (n_chars) ((cons (0) (nil)))) )
  **  ((( &( "n_len_local" ) )) # Int  |-> retval)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  (CharArray.full x_pre (x_len + 1 ) (app (x_chars) ((cons (0) (nil)))) )
|--
  EX (c: Z)  (num_prefix: (@list Z))  (num_suffix: (@list Z))  (den_digits: (@list Z)) ,
  “ (n_chars = (app (num_prefix) ((app (num_suffix) ((cons (47) (den_digits))))))) ” 
  &&  “ (c = (decimal_value (num_prefix))) ” 
  &&  “ (0 = (Zlength (num_prefix))) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= n_len) ” 
  &&  “ (FractionString x_chars x_num x_den ) ” 
  &&  “ (FractionString n_chars n_num n_den ) ” 
  &&  “ (x_num <= INT_MAX) ” 
  &&  “ (x_den <= INT_MAX) ” 
  &&  “ (n_num <= INT_MAX) ” 
  &&  “ (n_den <= INT_MAX) ” 
  &&  “ ((x_num * n_num ) <= INT_MAX) ” 
  &&  “ ((x_den * n_den ) <= INT_MAX) ”
  &&  ((( &( "n_len_local" ) )) # Int  |-> n_len)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "b" ) )) # Int  |-> x_den)
  **  (CharArray.full x_pre (x_len + 1 ) (app (x_chars) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (n_len + 1 ) (app (n_chars) ((cons (0) (nil)))) )
.

Definition p144_simplify_entail_wit_6 := 
forall (n_pre: Z) (x_pre: Z) (n_den: Z) (n_num: Z) (x_den: Z) (x_num: Z) (n_len: Z) (x_len: Z) (n_chars: (@list Z)) (x_chars: (@list Z)) (i: Z) (c: Z) (num_prefix_2: (@list Z)) (num_suffix_2: (@list Z)) (den_digits_2: (@list Z)) ,
  “ ((Znth i (app (n_chars) ((cons (0) (nil)))) 0) <> 47) ” 
  &&  “ (0 <= (x_len + 1 )) ” 
  &&  “ (n_chars = (app (num_prefix_2) ((app (num_suffix_2) ((cons (47) (den_digits_2))))))) ” 
  &&  “ (c = (decimal_value (num_prefix_2))) ” 
  &&  “ (i = (Zlength (num_prefix_2))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_len) ” 
  &&  “ (FractionString x_chars x_num x_den ) ” 
  &&  “ (FractionString n_chars n_num n_den ) ” 
  &&  “ (x_num <= INT_MAX) ” 
  &&  “ (x_den <= INT_MAX) ” 
  &&  “ (n_num <= INT_MAX) ” 
  &&  “ (n_den <= INT_MAX) ” 
  &&  “ ((x_num * n_num ) <= INT_MAX) ” 
  &&  “ ((x_den * n_den ) <= INT_MAX) ”
  &&  (CharArray.full n_pre (n_len + 1 ) (app (n_chars) ((cons (0) (nil)))) )
  **  (CharArray.full x_pre (x_len + 1 ) (app (x_chars) ((cons (0) (nil)))) )
|--
  EX (num_prefix: (@list Z))  (num_suffix: (@list Z))  (den_digits: (@list Z)) ,
  “ (n_chars = (app (num_prefix) ((app (num_suffix) ((cons (47) (den_digits))))))) ” 
  &&  “ (((c * 10 ) + ((Znth i (app (n_chars) ((cons (0) (nil)))) 0) - 48 ) ) = (decimal_value (num_prefix))) ” 
  &&  “ ((i + 1 ) = (Zlength (num_prefix))) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n_len) ” 
  &&  “ (FractionString x_chars x_num x_den ) ” 
  &&  “ (FractionString n_chars n_num n_den ) ” 
  &&  “ (x_num <= INT_MAX) ” 
  &&  “ (x_den <= INT_MAX) ” 
  &&  “ (n_num <= INT_MAX) ” 
  &&  “ (n_den <= INT_MAX) ” 
  &&  “ ((x_num * n_num ) <= INT_MAX) ” 
  &&  “ ((x_den * n_den ) <= INT_MAX) ”
  &&  (CharArray.full x_pre (x_len + 1 ) (app (x_chars) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (n_len + 1 ) (app (n_chars) ((cons (0) (nil)))) )
.

Definition p144_simplify_entail_wit_7 := 
forall (n_pre: Z) (x_pre: Z) (n_den: Z) (n_num: Z) (x_den: Z) (x_num: Z) (n_len: Z) (x_len: Z) (n_chars: (@list Z)) (x_chars: (@list Z)) (i: Z) (c: Z) (num_prefix: (@list Z)) (num_suffix: (@list Z)) (den_digits: (@list Z)) ,
  “ ((Znth i (app (n_chars) ((cons (0) (nil)))) 0) = 47) ” 
  &&  “ (0 <= (x_len + 1 )) ” 
  &&  “ (n_chars = (app (num_prefix) ((app (num_suffix) ((cons (47) (den_digits))))))) ” 
  &&  “ (c = (decimal_value (num_prefix))) ” 
  &&  “ (i = (Zlength (num_prefix))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_len) ” 
  &&  “ (FractionString x_chars x_num x_den ) ” 
  &&  “ (FractionString n_chars n_num n_den ) ” 
  &&  “ (x_num <= INT_MAX) ” 
  &&  “ (x_den <= INT_MAX) ” 
  &&  “ (n_num <= INT_MAX) ” 
  &&  “ (n_den <= INT_MAX) ” 
  &&  “ ((x_num * n_num ) <= INT_MAX) ” 
  &&  “ ((x_den * n_den ) <= INT_MAX) ”
  &&  (CharArray.full n_pre (n_len + 1 ) (app (n_chars) ((cons (0) (nil)))) )
  **  ((( &( "c" ) )) # Int  |-> c)
  **  (CharArray.full x_pre (x_len + 1 ) (app (x_chars) ((cons (0) (nil)))) )
|--
  EX (d: Z)  (num_digits: (@list Z))  (den_prefix: (@list Z))  (den_suffix: (@list Z)) ,
  “ (n_chars = (app (num_digits) ((cons (47) ((app (den_prefix) (den_suffix))))))) ” 
  &&  “ (d = (decimal_value (den_prefix))) ” 
  &&  “ ((i + 1 ) = (((Zlength (num_digits)) + 1 ) + (Zlength (den_prefix)) )) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n_len) ” 
  &&  “ (FractionString x_chars x_num x_den ) ” 
  &&  “ (FractionString n_chars n_num n_den ) ” 
  &&  “ (x_num <= INT_MAX) ” 
  &&  “ (x_den <= INT_MAX) ” 
  &&  “ (n_num <= INT_MAX) ” 
  &&  “ (n_den <= INT_MAX) ” 
  &&  “ ((x_num * n_num ) <= INT_MAX) ” 
  &&  “ ((x_den * n_den ) <= INT_MAX) ”
  &&  ((( &( "c" ) )) # Int  |-> n_num)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  (CharArray.full x_pre (x_len + 1 ) (app (x_chars) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (n_len + 1 ) (app (n_chars) ((cons (0) (nil)))) )
.

Definition p144_simplify_entail_wit_8 := 
forall (n_pre: Z) (x_pre: Z) (n_den: Z) (n_num: Z) (x_den: Z) (x_num: Z) (n_len: Z) (x_len: Z) (n_chars: (@list Z)) (x_chars: (@list Z)) (i: Z) (d: Z) (num_digits_2: (@list Z)) (den_prefix_2: (@list Z)) (den_suffix_2: (@list Z)) ,
  “ (0 <= (x_len + 1 )) ” 
  &&  “ (i < n_len) ” 
  &&  “ (n_chars = (app (num_digits_2) ((cons (47) ((app (den_prefix_2) (den_suffix_2))))))) ” 
  &&  “ (d = (decimal_value (den_prefix_2))) ” 
  &&  “ (i = (((Zlength (num_digits_2)) + 1 ) + (Zlength (den_prefix_2)) )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_len) ” 
  &&  “ (FractionString x_chars x_num x_den ) ” 
  &&  “ (FractionString n_chars n_num n_den ) ” 
  &&  “ (x_num <= INT_MAX) ” 
  &&  “ (x_den <= INT_MAX) ” 
  &&  “ (n_num <= INT_MAX) ” 
  &&  “ (n_den <= INT_MAX) ” 
  &&  “ ((x_num * n_num ) <= INT_MAX) ” 
  &&  “ ((x_den * n_den ) <= INT_MAX) ”
  &&  (CharArray.full n_pre (n_len + 1 ) (app (n_chars) ((cons (0) (nil)))) )
  **  (CharArray.full x_pre (x_len + 1 ) (app (x_chars) ((cons (0) (nil)))) )
|--
  EX (num_digits: (@list Z))  (den_prefix: (@list Z))  (den_suffix: (@list Z)) ,
  “ (n_chars = (app (num_digits) ((cons (47) ((app (den_prefix) (den_suffix))))))) ” 
  &&  “ (((d * 10 ) + ((Znth i (app (n_chars) ((cons (0) (nil)))) 0) - 48 ) ) = (decimal_value (den_prefix))) ” 
  &&  “ ((i + 1 ) = (((Zlength (num_digits)) + 1 ) + (Zlength (den_prefix)) )) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n_len) ” 
  &&  “ (FractionString x_chars x_num x_den ) ” 
  &&  “ (FractionString n_chars n_num n_den ) ” 
  &&  “ (x_num <= INT_MAX) ” 
  &&  “ (x_den <= INT_MAX) ” 
  &&  “ (n_num <= INT_MAX) ” 
  &&  “ (n_den <= INT_MAX) ” 
  &&  “ ((x_num * n_num ) <= INT_MAX) ” 
  &&  “ ((x_den * n_den ) <= INT_MAX) ”
  &&  (CharArray.full x_pre (x_len + 1 ) (app (x_chars) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (n_len + 1 ) (app (n_chars) ((cons (0) (nil)))) )
.

Definition p144_simplify_return_wit_1 := 
forall (n_pre: Z) (x_pre: Z) (n_den: Z) (n_num: Z) (x_den: Z) (x_num: Z) (n_len: Z) (x_len: Z) (n_chars: (@list Z)) (x_chars: (@list Z)) (i: Z) (d: Z) (num_digits: (@list Z)) (den_prefix: (@list Z)) (den_suffix: (@list Z)) ,
  “ (((x_num * n_num ) % ( (x_den * d ) ) ) <> 0) ” 
  &&  “ (i >= n_len) ” 
  &&  “ (n_chars = (app (num_digits) ((cons (47) ((app (den_prefix) (den_suffix))))))) ” 
  &&  “ (d = (decimal_value (den_prefix))) ” 
  &&  “ (i = (((Zlength (num_digits)) + 1 ) + (Zlength (den_prefix)) )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_len) ” 
  &&  “ (FractionString x_chars x_num x_den ) ” 
  &&  “ (FractionString n_chars n_num n_den ) ” 
  &&  “ (x_num <= INT_MAX) ” 
  &&  “ (x_den <= INT_MAX) ” 
  &&  “ (n_num <= INT_MAX) ” 
  &&  “ (n_den <= INT_MAX) ” 
  &&  “ ((x_num * n_num ) <= INT_MAX) ” 
  &&  “ ((x_den * n_den ) <= INT_MAX) ”
  &&  (CharArray.full x_pre (x_len + 1 ) (app (x_chars) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (n_len + 1 ) (app (n_chars) ((cons (0) (nil)))) )
|--
  (“ (0 = 0) ” 
  &&  “ (((x_num * n_num ) % ( (x_den * n_den ) ) ) <> 0) ”
  &&  (CharArray.full x_pre (x_len + 1 ) (app (x_chars) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (n_len + 1 ) (app (n_chars) ((cons (0) (nil)))) ))
  ||
  (“ (0 = 1) ” 
  &&  “ (((x_num * n_num ) % ( (x_den * n_den ) ) ) = 0) ”
  &&  (CharArray.full x_pre (x_len + 1 ) (app (x_chars) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (n_len + 1 ) (app (n_chars) ((cons (0) (nil)))) ))
.

Definition p144_simplify_return_wit_2 := 
forall (n_pre: Z) (x_pre: Z) (n_den: Z) (n_num: Z) (x_den: Z) (x_num: Z) (n_len: Z) (x_len: Z) (n_chars: (@list Z)) (x_chars: (@list Z)) (i: Z) (d: Z) (num_digits: (@list Z)) (den_prefix: (@list Z)) (den_suffix: (@list Z)) ,
  “ (((x_num * n_num ) % ( (x_den * d ) ) ) = 0) ” 
  &&  “ (i >= n_len) ” 
  &&  “ (n_chars = (app (num_digits) ((cons (47) ((app (den_prefix) (den_suffix))))))) ” 
  &&  “ (d = (decimal_value (den_prefix))) ” 
  &&  “ (i = (((Zlength (num_digits)) + 1 ) + (Zlength (den_prefix)) )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_len) ” 
  &&  “ (FractionString x_chars x_num x_den ) ” 
  &&  “ (FractionString n_chars n_num n_den ) ” 
  &&  “ (x_num <= INT_MAX) ” 
  &&  “ (x_den <= INT_MAX) ” 
  &&  “ (n_num <= INT_MAX) ” 
  &&  “ (n_den <= INT_MAX) ” 
  &&  “ ((x_num * n_num ) <= INT_MAX) ” 
  &&  “ ((x_den * n_den ) <= INT_MAX) ”
  &&  (CharArray.full x_pre (x_len + 1 ) (app (x_chars) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (n_len + 1 ) (app (n_chars) ((cons (0) (nil)))) )
|--
  (“ (1 = 0) ” 
  &&  “ (((x_num * n_num ) % ( (x_den * n_den ) ) ) <> 0) ”
  &&  (CharArray.full x_pre (x_len + 1 ) (app (x_chars) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (n_len + 1 ) (app (n_chars) ((cons (0) (nil)))) ))
  ||
  (“ (1 = 1) ” 
  &&  “ (((x_num * n_num ) % ( (x_den * n_den ) ) ) = 0) ”
  &&  (CharArray.full x_pre (x_len + 1 ) (app (x_chars) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (n_len + 1 ) (app (n_chars) ((cons (0) (nil)))) ))
.

Definition p144_simplify_partial_solve_wit_1_pure := 
forall (n_pre: Z) (x_pre: Z) (n_den: Z) (n_num: Z) (x_den: Z) (x_num: Z) (n_len: Z) (x_len: Z) (n_chars: (@list Z)) (x_chars: (@list Z)) ,
  “ (0 <= x_len) ” 
  &&  “ (x_len < INT_MAX) ” 
  &&  “ (0 <= n_len) ” 
  &&  “ (n_len < INT_MAX) ” 
  &&  “ ((Zlength (x_chars)) = x_len) ” 
  &&  “ ((Zlength (n_chars)) = n_len) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < x_len)) -> ((Znth (k_2) (x_chars) (0)) <> 0)) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_len)) -> ((Znth (k_3) (n_chars) (0)) <> 0)) ” 
  &&  “ (FractionString x_chars x_num x_den ) ” 
  &&  “ (FractionString n_chars n_num n_den ) ” 
  &&  “ (x_num <= INT_MAX) ” 
  &&  “ (x_den <= INT_MAX) ” 
  &&  “ (n_num <= INT_MAX) ” 
  &&  “ (n_den <= INT_MAX) ” 
  &&  “ ((x_num * n_num ) <= INT_MAX) ” 
  &&  “ ((x_den * n_den ) <= INT_MAX) ”
  &&  ((( &( "x_len_local" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "d" ) )) # Int  |-> 0)
  **  ((( &( "c" ) )) # Int  |-> 0)
  **  ((( &( "b" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  (CharArray.full x_pre (x_len + 1 ) (app (x_chars) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (n_len + 1 ) (app (n_chars) ((cons (0) (nil)))) )
|--
  “ (0 <= x_len) ” 
  &&  “ (x_len < INT_MAX) ” 
  &&  “ ((Zlength (x_chars)) = x_len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < x_len)) -> ((Znth (k) (x_chars) (0)) <> 0)) ”
.

Definition p144_simplify_partial_solve_wit_1_aux := 
forall (n_pre: Z) (x_pre: Z) (n_den: Z) (n_num: Z) (x_den: Z) (x_num: Z) (n_len: Z) (x_len: Z) (n_chars: (@list Z)) (x_chars: (@list Z)) ,
  “ (0 <= x_len) ” 
  &&  “ (x_len < INT_MAX) ” 
  &&  “ (0 <= n_len) ” 
  &&  “ (n_len < INT_MAX) ” 
  &&  “ ((Zlength (x_chars)) = x_len) ” 
  &&  “ ((Zlength (n_chars)) = n_len) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < x_len)) -> ((Znth (k_2) (x_chars) (0)) <> 0)) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_len)) -> ((Znth (k_3) (n_chars) (0)) <> 0)) ” 
  &&  “ (FractionString x_chars x_num x_den ) ” 
  &&  “ (FractionString n_chars n_num n_den ) ” 
  &&  “ (x_num <= INT_MAX) ” 
  &&  “ (x_den <= INT_MAX) ” 
  &&  “ (n_num <= INT_MAX) ” 
  &&  “ (n_den <= INT_MAX) ” 
  &&  “ ((x_num * n_num ) <= INT_MAX) ” 
  &&  “ ((x_den * n_den ) <= INT_MAX) ”
  &&  (CharArray.full x_pre (x_len + 1 ) (app (x_chars) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (n_len + 1 ) (app (n_chars) ((cons (0) (nil)))) )
|--
  “ (0 <= x_len) ” 
  &&  “ (x_len < INT_MAX) ” 
  &&  “ ((Zlength (x_chars)) = x_len) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < x_len)) -> ((Znth (k) (x_chars) (0)) <> 0)) ” 
  &&  “ (0 <= (n_len + 1 )) ” 
  &&  “ (0 <= x_len) ” 
  &&  “ (x_len < INT_MAX) ” 
  &&  “ (0 <= n_len) ” 
  &&  “ (n_len < INT_MAX) ” 
  &&  “ ((Zlength (x_chars)) = x_len) ” 
  &&  “ ((Zlength (n_chars)) = n_len) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < x_len)) -> ((Znth (k_2) (x_chars) (0)) <> 0)) ” 
  &&  “ forall (k_3: Z) , (((0 <= k_3) /\ (k_3 < n_len)) -> ((Znth (k_3) (n_chars) (0)) <> 0)) ” 
  &&  “ (FractionString x_chars x_num x_den ) ” 
  &&  “ (FractionString n_chars n_num n_den ) ” 
  &&  “ (x_num <= INT_MAX) ” 
  &&  “ (x_den <= INT_MAX) ” 
  &&  “ (n_num <= INT_MAX) ” 
  &&  “ (n_den <= INT_MAX) ” 
  &&  “ ((x_num * n_num ) <= INT_MAX) ” 
  &&  “ ((x_den * n_den ) <= INT_MAX) ”
  &&  (CharArray.full x_pre (x_len + 1 ) (app (x_chars) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (n_len + 1 ) (app (n_chars) ((cons (0) (nil)))) )
.

Definition p144_simplify_partial_solve_wit_1 := p144_simplify_partial_solve_wit_1_pure -> p144_simplify_partial_solve_wit_1_aux.

Definition p144_simplify_partial_solve_wit_2 := 
forall (n_pre: Z) (x_pre: Z) (n_den: Z) (n_num: Z) (x_den: Z) (x_num: Z) (n_len: Z) (x_len: Z) (n_chars: (@list Z)) (x_chars: (@list Z)) (i: Z) (a: Z) (num_prefix: (@list Z)) (num_suffix: (@list Z)) (den_digits: (@list Z)) ,
  “ (x_chars = (app (num_prefix) ((app (num_suffix) ((cons (47) (den_digits))))))) ” 
  &&  “ (a = (decimal_value (num_prefix))) ” 
  &&  “ (i = (Zlength (num_prefix))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= x_len) ” 
  &&  “ (FractionString x_chars x_num x_den ) ” 
  &&  “ (FractionString n_chars n_num n_den ) ” 
  &&  “ (x_num <= INT_MAX) ” 
  &&  “ (x_den <= INT_MAX) ” 
  &&  “ (n_num <= INT_MAX) ” 
  &&  “ (n_den <= INT_MAX) ” 
  &&  “ ((x_num * n_num ) <= INT_MAX) ” 
  &&  “ ((x_den * n_den ) <= INT_MAX) ”
  &&  (CharArray.full x_pre (x_len + 1 ) (app (x_chars) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (n_len + 1 ) (app (n_chars) ((cons (0) (nil)))) )
|--
  “ (0 <= (n_len + 1 )) ” 
  &&  “ (x_chars = (app (num_prefix) ((app (num_suffix) ((cons (47) (den_digits))))))) ” 
  &&  “ (a = (decimal_value (num_prefix))) ” 
  &&  “ (i = (Zlength (num_prefix))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= x_len) ” 
  &&  “ (FractionString x_chars x_num x_den ) ” 
  &&  “ (FractionString n_chars n_num n_den ) ” 
  &&  “ (x_num <= INT_MAX) ” 
  &&  “ (x_den <= INT_MAX) ” 
  &&  “ (n_num <= INT_MAX) ” 
  &&  “ (n_den <= INT_MAX) ” 
  &&  “ ((x_num * n_num ) <= INT_MAX) ” 
  &&  “ ((x_den * n_den ) <= INT_MAX) ”
  &&  (((x_pre + (i * sizeof(CHAR) ) )) # Char  |-> (Znth i (app (x_chars) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i x_pre i 0 (x_len + 1 ) (app (x_chars) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (n_len + 1 ) (app (n_chars) ((cons (0) (nil)))) )
.

Definition p144_simplify_partial_solve_wit_3 := 
forall (n_pre: Z) (x_pre: Z) (n_den: Z) (n_num: Z) (x_den: Z) (x_num: Z) (n_len: Z) (x_len: Z) (n_chars: (@list Z)) (x_chars: (@list Z)) (i: Z) (a: Z) (num_prefix: (@list Z)) (num_suffix: (@list Z)) (den_digits: (@list Z)) ,
  “ ((Znth i (app (x_chars) ((cons (0) (nil)))) 0) <> 47) ” 
  &&  “ (0 <= (n_len + 1 )) ” 
  &&  “ (x_chars = (app (num_prefix) ((app (num_suffix) ((cons (47) (den_digits))))))) ” 
  &&  “ (a = (decimal_value (num_prefix))) ” 
  &&  “ (i = (Zlength (num_prefix))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= x_len) ” 
  &&  “ (FractionString x_chars x_num x_den ) ” 
  &&  “ (FractionString n_chars n_num n_den ) ” 
  &&  “ (x_num <= INT_MAX) ” 
  &&  “ (x_den <= INT_MAX) ” 
  &&  “ (n_num <= INT_MAX) ” 
  &&  “ (n_den <= INT_MAX) ” 
  &&  “ ((x_num * n_num ) <= INT_MAX) ” 
  &&  “ ((x_den * n_den ) <= INT_MAX) ”
  &&  (CharArray.full x_pre (x_len + 1 ) (app (x_chars) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (n_len + 1 ) (app (n_chars) ((cons (0) (nil)))) )
|--
  “ ((Znth i (app (x_chars) ((cons (0) (nil)))) 0) <> 47) ” 
  &&  “ (0 <= (n_len + 1 )) ” 
  &&  “ (x_chars = (app (num_prefix) ((app (num_suffix) ((cons (47) (den_digits))))))) ” 
  &&  “ (a = (decimal_value (num_prefix))) ” 
  &&  “ (i = (Zlength (num_prefix))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= x_len) ” 
  &&  “ (FractionString x_chars x_num x_den ) ” 
  &&  “ (FractionString n_chars n_num n_den ) ” 
  &&  “ (x_num <= INT_MAX) ” 
  &&  “ (x_den <= INT_MAX) ” 
  &&  “ (n_num <= INT_MAX) ” 
  &&  “ (n_den <= INT_MAX) ” 
  &&  “ ((x_num * n_num ) <= INT_MAX) ” 
  &&  “ ((x_den * n_den ) <= INT_MAX) ”
  &&  (((x_pre + (i * sizeof(CHAR) ) )) # Char  |-> (Znth i (app (x_chars) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i x_pre i 0 (x_len + 1 ) (app (x_chars) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (n_len + 1 ) (app (n_chars) ((cons (0) (nil)))) )
.

Definition p144_simplify_partial_solve_wit_4 := 
forall (n_pre: Z) (x_pre: Z) (n_den: Z) (n_num: Z) (x_den: Z) (x_num: Z) (n_len: Z) (x_len: Z) (n_chars: (@list Z)) (x_chars: (@list Z)) (i: Z) (b: Z) (num_digits: (@list Z)) (den_prefix: (@list Z)) (den_suffix: (@list Z)) ,
  “ (i < x_len) ” 
  &&  “ (x_chars = (app (num_digits) ((cons (47) ((app (den_prefix) (den_suffix))))))) ” 
  &&  “ (b = (decimal_value (den_prefix))) ” 
  &&  “ (i = (((Zlength (num_digits)) + 1 ) + (Zlength (den_prefix)) )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= x_len) ” 
  &&  “ (FractionString x_chars x_num x_den ) ” 
  &&  “ (FractionString n_chars n_num n_den ) ” 
  &&  “ (x_num <= INT_MAX) ” 
  &&  “ (x_den <= INT_MAX) ” 
  &&  “ (n_num <= INT_MAX) ” 
  &&  “ (n_den <= INT_MAX) ” 
  &&  “ ((x_num * n_num ) <= INT_MAX) ” 
  &&  “ ((x_den * n_den ) <= INT_MAX) ”
  &&  (CharArray.full x_pre (x_len + 1 ) (app (x_chars) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (n_len + 1 ) (app (n_chars) ((cons (0) (nil)))) )
|--
  “ (0 <= (n_len + 1 )) ” 
  &&  “ (i < x_len) ” 
  &&  “ (x_chars = (app (num_digits) ((cons (47) ((app (den_prefix) (den_suffix))))))) ” 
  &&  “ (b = (decimal_value (den_prefix))) ” 
  &&  “ (i = (((Zlength (num_digits)) + 1 ) + (Zlength (den_prefix)) )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= x_len) ” 
  &&  “ (FractionString x_chars x_num x_den ) ” 
  &&  “ (FractionString n_chars n_num n_den ) ” 
  &&  “ (x_num <= INT_MAX) ” 
  &&  “ (x_den <= INT_MAX) ” 
  &&  “ (n_num <= INT_MAX) ” 
  &&  “ (n_den <= INT_MAX) ” 
  &&  “ ((x_num * n_num ) <= INT_MAX) ” 
  &&  “ ((x_den * n_den ) <= INT_MAX) ”
  &&  (((x_pre + (i * sizeof(CHAR) ) )) # Char  |-> (Znth i (app (x_chars) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i x_pre i 0 (x_len + 1 ) (app (x_chars) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (n_len + 1 ) (app (n_chars) ((cons (0) (nil)))) )
.

Definition p144_simplify_partial_solve_wit_5_pure := 
forall (n_pre: Z) (x_pre: Z) (n_den: Z) (n_num: Z) (x_den: Z) (x_num: Z) (n_len: Z) (x_len: Z) (n_chars: (@list Z)) (x_chars: (@list Z)) (i: Z) (b: Z) (num_digits: (@list Z)) (den_prefix: (@list Z)) (den_suffix: (@list Z)) ,
  “ (i >= x_len) ” 
  &&  “ (x_chars = (app (num_digits) ((cons (47) ((app (den_prefix) (den_suffix))))))) ” 
  &&  “ (b = (decimal_value (den_prefix))) ” 
  &&  “ (i = (((Zlength (num_digits)) + 1 ) + (Zlength (den_prefix)) )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= x_len) ” 
  &&  “ (FractionString x_chars x_num x_den ) ” 
  &&  “ (FractionString n_chars n_num n_den ) ” 
  &&  “ (x_num <= INT_MAX) ” 
  &&  “ (x_den <= INT_MAX) ” 
  &&  “ (n_num <= INT_MAX) ” 
  &&  “ (n_den <= INT_MAX) ” 
  &&  “ ((x_num * n_num ) <= INT_MAX) ” 
  &&  “ ((x_den * n_den ) <= INT_MAX) ”
  &&  ((( &( "n_len_local" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "n" ) )) # Ptr  |-> n_pre)
  **  ((( &( "x_len_local" ) )) # Int  |-> x_len)
  **  ((( &( "a" ) )) # Int  |-> x_num)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (CharArray.full x_pre (x_len + 1 ) (app (x_chars) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (n_len + 1 ) (app (n_chars) ((cons (0) (nil)))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < n_len)) -> ((Znth (k) (n_chars) (0)) <> 0)) ” 
  &&  “ (((Znth (0) (n_chars) (0)) <> 0) /\ ((Znth ((n_len - 1 )) (n_chars) (0)) <> 0)) ” 
  &&  “ ((Zlength (n_chars)) = n_len) ” 
  &&  “ (n_len < INT_MAX) ” 
  &&  “ (0 <= n_len) ”
.

Definition p144_simplify_partial_solve_wit_5_aux := 
forall (n_pre: Z) (x_pre: Z) (n_den: Z) (n_num: Z) (x_den: Z) (x_num: Z) (n_len: Z) (x_len: Z) (n_chars: (@list Z)) (x_chars: (@list Z)) (i: Z) (b: Z) (num_digits: (@list Z)) (den_prefix: (@list Z)) (den_suffix: (@list Z)) ,
  “ (i >= x_len) ” 
  &&  “ (x_chars = (app (num_digits) ((cons (47) ((app (den_prefix) (den_suffix))))))) ” 
  &&  “ (b = (decimal_value (den_prefix))) ” 
  &&  “ (i = (((Zlength (num_digits)) + 1 ) + (Zlength (den_prefix)) )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= x_len) ” 
  &&  “ (FractionString x_chars x_num x_den ) ” 
  &&  “ (FractionString n_chars n_num n_den ) ” 
  &&  “ (x_num <= INT_MAX) ” 
  &&  “ (x_den <= INT_MAX) ” 
  &&  “ (n_num <= INT_MAX) ” 
  &&  “ (n_den <= INT_MAX) ” 
  &&  “ ((x_num * n_num ) <= INT_MAX) ” 
  &&  “ ((x_den * n_den ) <= INT_MAX) ”
  &&  (CharArray.full x_pre (x_len + 1 ) (app (x_chars) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (n_len + 1 ) (app (n_chars) ((cons (0) (nil)))) )
|--
  “ forall (k: Z) , (((0 <= k) /\ (k < n_len)) -> ((Znth (k) (n_chars) (0)) <> 0)) ” 
  &&  “ (((Znth (0) (n_chars) (0)) <> 0) /\ ((Znth ((n_len - 1 )) (n_chars) (0)) <> 0)) ” 
  &&  “ ((Zlength (n_chars)) = n_len) ” 
  &&  “ (n_len < INT_MAX) ” 
  &&  “ (0 <= n_len) ” 
  &&  “ (0 <= (x_len + 1 )) ” 
  &&  “ (i >= x_len) ” 
  &&  “ (x_chars = (app (num_digits) ((cons (47) ((app (den_prefix) (den_suffix))))))) ” 
  &&  “ (b = (decimal_value (den_prefix))) ” 
  &&  “ (i = (((Zlength (num_digits)) + 1 ) + (Zlength (den_prefix)) )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= x_len) ” 
  &&  “ (FractionString x_chars x_num x_den ) ” 
  &&  “ (FractionString n_chars n_num n_den ) ” 
  &&  “ (x_num <= INT_MAX) ” 
  &&  “ (x_den <= INT_MAX) ” 
  &&  “ (n_num <= INT_MAX) ” 
  &&  “ (n_den <= INT_MAX) ” 
  &&  “ ((x_num * n_num ) <= INT_MAX) ” 
  &&  “ ((x_den * n_den ) <= INT_MAX) ”
  &&  (CharArray.full n_pre (n_len + 1 ) (app (n_chars) ((cons (0) (nil)))) )
  **  (CharArray.full x_pre (x_len + 1 ) (app (x_chars) ((cons (0) (nil)))) )
.

Definition p144_simplify_partial_solve_wit_5 := p144_simplify_partial_solve_wit_5_pure -> p144_simplify_partial_solve_wit_5_aux.

Definition p144_simplify_partial_solve_wit_6 := 
forall (n_pre: Z) (x_pre: Z) (n_den: Z) (n_num: Z) (x_den: Z) (x_num: Z) (n_len: Z) (x_len: Z) (n_chars: (@list Z)) (x_chars: (@list Z)) (i: Z) (c: Z) (num_prefix: (@list Z)) (num_suffix: (@list Z)) (den_digits: (@list Z)) ,
  “ (n_chars = (app (num_prefix) ((app (num_suffix) ((cons (47) (den_digits))))))) ” 
  &&  “ (c = (decimal_value (num_prefix))) ” 
  &&  “ (i = (Zlength (num_prefix))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_len) ” 
  &&  “ (FractionString x_chars x_num x_den ) ” 
  &&  “ (FractionString n_chars n_num n_den ) ” 
  &&  “ (x_num <= INT_MAX) ” 
  &&  “ (x_den <= INT_MAX) ” 
  &&  “ (n_num <= INT_MAX) ” 
  &&  “ (n_den <= INT_MAX) ” 
  &&  “ ((x_num * n_num ) <= INT_MAX) ” 
  &&  “ ((x_den * n_den ) <= INT_MAX) ”
  &&  (CharArray.full x_pre (x_len + 1 ) (app (x_chars) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (n_len + 1 ) (app (n_chars) ((cons (0) (nil)))) )
|--
  “ (0 <= (x_len + 1 )) ” 
  &&  “ (n_chars = (app (num_prefix) ((app (num_suffix) ((cons (47) (den_digits))))))) ” 
  &&  “ (c = (decimal_value (num_prefix))) ” 
  &&  “ (i = (Zlength (num_prefix))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_len) ” 
  &&  “ (FractionString x_chars x_num x_den ) ” 
  &&  “ (FractionString n_chars n_num n_den ) ” 
  &&  “ (x_num <= INT_MAX) ” 
  &&  “ (x_den <= INT_MAX) ” 
  &&  “ (n_num <= INT_MAX) ” 
  &&  “ (n_den <= INT_MAX) ” 
  &&  “ ((x_num * n_num ) <= INT_MAX) ” 
  &&  “ ((x_den * n_den ) <= INT_MAX) ”
  &&  (((n_pre + (i * sizeof(CHAR) ) )) # Char  |-> (Znth i (app (n_chars) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i n_pre i 0 (n_len + 1 ) (app (n_chars) ((cons (0) (nil)))) )
  **  (CharArray.full x_pre (x_len + 1 ) (app (x_chars) ((cons (0) (nil)))) )
.

Definition p144_simplify_partial_solve_wit_7 := 
forall (n_pre: Z) (x_pre: Z) (n_den: Z) (n_num: Z) (x_den: Z) (x_num: Z) (n_len: Z) (x_len: Z) (n_chars: (@list Z)) (x_chars: (@list Z)) (i: Z) (c: Z) (num_prefix: (@list Z)) (num_suffix: (@list Z)) (den_digits: (@list Z)) ,
  “ ((Znth i (app (n_chars) ((cons (0) (nil)))) 0) <> 47) ” 
  &&  “ (0 <= (x_len + 1 )) ” 
  &&  “ (n_chars = (app (num_prefix) ((app (num_suffix) ((cons (47) (den_digits))))))) ” 
  &&  “ (c = (decimal_value (num_prefix))) ” 
  &&  “ (i = (Zlength (num_prefix))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_len) ” 
  &&  “ (FractionString x_chars x_num x_den ) ” 
  &&  “ (FractionString n_chars n_num n_den ) ” 
  &&  “ (x_num <= INT_MAX) ” 
  &&  “ (x_den <= INT_MAX) ” 
  &&  “ (n_num <= INT_MAX) ” 
  &&  “ (n_den <= INT_MAX) ” 
  &&  “ ((x_num * n_num ) <= INT_MAX) ” 
  &&  “ ((x_den * n_den ) <= INT_MAX) ”
  &&  (CharArray.full n_pre (n_len + 1 ) (app (n_chars) ((cons (0) (nil)))) )
  **  (CharArray.full x_pre (x_len + 1 ) (app (x_chars) ((cons (0) (nil)))) )
|--
  “ ((Znth i (app (n_chars) ((cons (0) (nil)))) 0) <> 47) ” 
  &&  “ (0 <= (x_len + 1 )) ” 
  &&  “ (n_chars = (app (num_prefix) ((app (num_suffix) ((cons (47) (den_digits))))))) ” 
  &&  “ (c = (decimal_value (num_prefix))) ” 
  &&  “ (i = (Zlength (num_prefix))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_len) ” 
  &&  “ (FractionString x_chars x_num x_den ) ” 
  &&  “ (FractionString n_chars n_num n_den ) ” 
  &&  “ (x_num <= INT_MAX) ” 
  &&  “ (x_den <= INT_MAX) ” 
  &&  “ (n_num <= INT_MAX) ” 
  &&  “ (n_den <= INT_MAX) ” 
  &&  “ ((x_num * n_num ) <= INT_MAX) ” 
  &&  “ ((x_den * n_den ) <= INT_MAX) ”
  &&  (((n_pre + (i * sizeof(CHAR) ) )) # Char  |-> (Znth i (app (n_chars) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i n_pre i 0 (n_len + 1 ) (app (n_chars) ((cons (0) (nil)))) )
  **  (CharArray.full x_pre (x_len + 1 ) (app (x_chars) ((cons (0) (nil)))) )
.

Definition p144_simplify_partial_solve_wit_8 := 
forall (n_pre: Z) (x_pre: Z) (n_den: Z) (n_num: Z) (x_den: Z) (x_num: Z) (n_len: Z) (x_len: Z) (n_chars: (@list Z)) (x_chars: (@list Z)) (i: Z) (d: Z) (num_digits: (@list Z)) (den_prefix: (@list Z)) (den_suffix: (@list Z)) ,
  “ (i < n_len) ” 
  &&  “ (n_chars = (app (num_digits) ((cons (47) ((app (den_prefix) (den_suffix))))))) ” 
  &&  “ (d = (decimal_value (den_prefix))) ” 
  &&  “ (i = (((Zlength (num_digits)) + 1 ) + (Zlength (den_prefix)) )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_len) ” 
  &&  “ (FractionString x_chars x_num x_den ) ” 
  &&  “ (FractionString n_chars n_num n_den ) ” 
  &&  “ (x_num <= INT_MAX) ” 
  &&  “ (x_den <= INT_MAX) ” 
  &&  “ (n_num <= INT_MAX) ” 
  &&  “ (n_den <= INT_MAX) ” 
  &&  “ ((x_num * n_num ) <= INT_MAX) ” 
  &&  “ ((x_den * n_den ) <= INT_MAX) ”
  &&  (CharArray.full x_pre (x_len + 1 ) (app (x_chars) ((cons (0) (nil)))) )
  **  (CharArray.full n_pre (n_len + 1 ) (app (n_chars) ((cons (0) (nil)))) )
|--
  “ (0 <= (x_len + 1 )) ” 
  &&  “ (i < n_len) ” 
  &&  “ (n_chars = (app (num_digits) ((cons (47) ((app (den_prefix) (den_suffix))))))) ” 
  &&  “ (d = (decimal_value (den_prefix))) ” 
  &&  “ (i = (((Zlength (num_digits)) + 1 ) + (Zlength (den_prefix)) )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= n_len) ” 
  &&  “ (FractionString x_chars x_num x_den ) ” 
  &&  “ (FractionString n_chars n_num n_den ) ” 
  &&  “ (x_num <= INT_MAX) ” 
  &&  “ (x_den <= INT_MAX) ” 
  &&  “ (n_num <= INT_MAX) ” 
  &&  “ (n_den <= INT_MAX) ” 
  &&  “ ((x_num * n_num ) <= INT_MAX) ” 
  &&  “ ((x_den * n_den ) <= INT_MAX) ”
  &&  (((n_pre + (i * sizeof(CHAR) ) )) # Char  |-> (Znth i (app (n_chars) ((cons (0) (nil)))) 0))
  **  (CharArray.missing_i n_pre i 0 (n_len + 1 ) (app (n_chars) ((cons (0) (nil)))) )
  **  (CharArray.full x_pre (x_len + 1 ) (app (x_chars) ((cons (0) (nil)))) )
.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.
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
