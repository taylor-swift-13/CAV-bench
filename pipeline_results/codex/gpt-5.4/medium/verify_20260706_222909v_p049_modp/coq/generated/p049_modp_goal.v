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
Require Import p049_modp.
Local Open Scope sac.

(*----- Function p049_modp -----*)

Definition p049_modp_safety_wit_1 := 
forall (p_pre: Z) (n_pre: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= INT_MAX)) (PreH3 : (1 < p_pre)) (PreH4 : (p_pre <= INT_MAX)) ,
  ((( &( "out" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |-> p_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p049_modp_safety_wit_2 := 
forall (p_pre: Z) (n_pre: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= INT_MAX)) (PreH3 : (1 < p_pre)) (PreH4 : (p_pre <= INT_MAX)) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "out" ) )) # Int  |-> 1)
  **  ((( &( "p" ) )) # Int  |-> p_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p049_modp_safety_wit_3 := 
forall (p_pre: Z) (n_pre: Z) (out: Z) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre <= INT_MAX)) (PreH6 : (1 < p_pre)) (PreH7 : (p_pre <= INT_MAX)) (PreH8 : (0 <= out)) (PreH9 : (out < p_pre)) (PreH10 : (out = (pow2_mod (i) (p_pre)))) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "p" ) )) # Int  |-> p_pre)
  **  ((( &( "out" ) )) # Int  |-> out)
|--
  “ (((out * 2 ) <> (-9223372036854775808)) \/ (p_pre <> (-1))) ” 
  &&  “ (p_pre <> 0) ”
.

Definition p049_modp_safety_wit_4 := 
forall (p_pre: Z) (n_pre: Z) (out: Z) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre <= INT_MAX)) (PreH6 : (1 < p_pre)) (PreH7 : (p_pre <= INT_MAX)) (PreH8 : (0 <= out)) (PreH9 : (out < p_pre)) (PreH10 : (out = (pow2_mod (i) (p_pre)))) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "p" ) )) # Int  |-> p_pre)
  **  ((( &( "out" ) )) # Int  |-> out)
|--
  “ ((out * 2 ) <= 9223372036854775807) ” 
  &&  “ ((-9223372036854775808) <= (out * 2 )) ”
.

Definition p049_modp_safety_wit_5 := 
forall (p_pre: Z) (n_pre: Z) (out: Z) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre <= INT_MAX)) (PreH6 : (1 < p_pre)) (PreH7 : (p_pre <= INT_MAX)) (PreH8 : (0 <= out)) (PreH9 : (out < p_pre)) (PreH10 : (out = (pow2_mod (i) (p_pre)))) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "p" ) )) # Int  |-> p_pre)
  **  ((( &( "out" ) )) # Int  |-> out)
|--
  “ (2 <= 9223372036854775807) ” 
  &&  “ ((-9223372036854775808) <= 2) ”
.

Definition p049_modp_safety_wit_6 := 
forall (p_pre: Z) (n_pre: Z) (out: Z) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre <= INT_MAX)) (PreH6 : (1 < p_pre)) (PreH7 : (p_pre <= INT_MAX)) (PreH8 : (0 <= out)) (PreH9 : (out < p_pre)) (PreH10 : (out = (pow2_mod (i) (p_pre)))) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "p" ) )) # Int  |-> p_pre)
  **  ((( &( "out" ) )) # Int  |-> (signed_last_nbits (((out * 2 ) % ( p_pre ) )) (32)))
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p049_modp_entail_wit_1 := 
(
forall (p_pre: Z) (n_pre: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= INT_MAX)) (PreH3 : (1 < p_pre)) (PreH4 : (p_pre <= INT_MAX)) ,
  TT && emp 
|--
  “ (0 <= 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (1 < p_pre) ” 
  &&  “ (p_pre <= INT_MAX) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (1 < p_pre) ” 
  &&  “ (1 = (pow2_mod (0) (p_pre))) ”
  &&  emp
) \/
(
forall (p_pre: Z) (n_pre: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= INT_MAX)) (PreH3 : (1 < p_pre)) (PreH4 : (p_pre <= INT_MAX)) ,
  TT && emp 
|--
  “ (1 = (pow2_mod (0) (p_pre))) ”
  &&  emp
).

Definition p049_modp_entail_wit_1_split_goal_1 := 
forall (p_pre: Z) (n_pre: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= INT_MAX)) (PreH3 : (1 < p_pre)) (PreH4 : (p_pre <= INT_MAX)) ,
  TT && emp 
|--
  “ (1 = (pow2_mod (0) (p_pre))) ”
.

Definition p049_modp_entail_wit_2 := 
(
forall (p_pre: Z) (n_pre: Z) (out: Z) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre <= INT_MAX)) (PreH6 : (1 < p_pre)) (PreH7 : (p_pre <= INT_MAX)) (PreH8 : (0 <= out)) (PreH9 : (out < p_pre)) (PreH10 : (out = (pow2_mod (i) (p_pre)))) ,
  TT && emp 
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ (1 < p_pre) ” 
  &&  “ (p_pre <= INT_MAX) ” 
  &&  “ (0 <= (signed_last_nbits (((out * 2 ) % ( p_pre ) )) (32))) ” 
  &&  “ ((signed_last_nbits (((out * 2 ) % ( p_pre ) )) (32)) < p_pre) ” 
  &&  “ ((signed_last_nbits (((out * 2 ) % ( p_pre ) )) (32)) = (pow2_mod ((i + 1 )) (p_pre))) ”
  &&  emp
) \/
(
forall (p_pre: Z) (n_pre: Z) (out: Z) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre <= INT_MAX)) (PreH6 : (1 < p_pre)) (PreH7 : (p_pre <= INT_MAX)) (PreH8 : (0 <= out)) (PreH9 : (out < p_pre)) (PreH10 : (out = (pow2_mod (i) (p_pre)))) ,
  TT && emp 
|--
  “ ((signed_last_nbits (((out * 2 ) % ( p_pre ) )) (32)) = (pow2_mod ((i + 1 )) (p_pre))) ” 
  &&  “ ((signed_last_nbits (((out * 2 ) % ( p_pre ) )) (32)) < p_pre) ” 
  &&  “ (0 <= (signed_last_nbits (((out * 2 ) % ( p_pre ) )) (32))) ”
  &&  emp
).

Definition p049_modp_entail_wit_2_split_goal_1 := 
forall (p_pre: Z) (n_pre: Z) (out: Z) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre <= INT_MAX)) (PreH6 : (1 < p_pre)) (PreH7 : (p_pre <= INT_MAX)) (PreH8 : (0 <= out)) (PreH9 : (out < p_pre)) (PreH10 : (out = (pow2_mod (i) (p_pre)))) ,
  TT && emp 
|--
  “ ((signed_last_nbits (((out * 2 ) % ( p_pre ) )) (32)) = (pow2_mod ((i + 1 )) (p_pre))) ”
.

Definition p049_modp_entail_wit_2_split_goal_2 := 
forall (p_pre: Z) (n_pre: Z) (out: Z) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre <= INT_MAX)) (PreH6 : (1 < p_pre)) (PreH7 : (p_pre <= INT_MAX)) (PreH8 : (0 <= out)) (PreH9 : (out < p_pre)) (PreH10 : (out = (pow2_mod (i) (p_pre)))) ,
  TT && emp 
|--
  “ ((signed_last_nbits (((out * 2 ) % ( p_pre ) )) (32)) < p_pre) ”
.

Definition p049_modp_entail_wit_2_split_goal_3 := 
forall (p_pre: Z) (n_pre: Z) (out: Z) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre <= INT_MAX)) (PreH6 : (1 < p_pre)) (PreH7 : (p_pre <= INT_MAX)) (PreH8 : (0 <= out)) (PreH9 : (out < p_pre)) (PreH10 : (out = (pow2_mod (i) (p_pre)))) ,
  TT && emp 
|--
  “ (0 <= (signed_last_nbits (((out * 2 ) % ( p_pre ) )) (32))) ”
.

Definition p049_modp_return_wit_1 := 
(
forall (p_pre: Z) (n_pre: Z) (out: Z) (i: Z) (PreH1 : (i >= n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre <= INT_MAX)) (PreH6 : (1 < p_pre)) (PreH7 : (p_pre <= INT_MAX)) (PreH8 : (0 <= out)) (PreH9 : (out < p_pre)) (PreH10 : (out = (pow2_mod (i) (p_pre)))) ,
  TT && emp 
|--
  “ (out = (pow2_mod (n_pre) (p_pre))) ”
  &&  emp
) \/
(
forall (p_pre: Z) (n_pre: Z) (out: Z) (i: Z) (PreH1 : (i >= n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre <= INT_MAX)) (PreH6 : (1 < p_pre)) (PreH7 : (p_pre <= INT_MAX)) (PreH8 : (0 <= out)) (PreH9 : (out < p_pre)) (PreH10 : (out = (pow2_mod (i) (p_pre)))) ,
  TT && emp 
|--
  “ (out = (pow2_mod (n_pre) (p_pre))) ”
  &&  emp
).

Definition p049_modp_return_wit_1_split_goal_1 := 
forall (p_pre: Z) (n_pre: Z) (out: Z) (i: Z) (PreH1 : (i >= n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre <= INT_MAX)) (PreH6 : (1 < p_pre)) (PreH7 : (p_pre <= INT_MAX)) (PreH8 : (0 <= out)) (PreH9 : (out < p_pre)) (PreH10 : (out = (pow2_mod (i) (p_pre)))) ,
  TT && emp 
|--
  “ (out = (pow2_mod (n_pre) (p_pre))) ”
.

Module Type VC_Correct.


Axiom proof_of_p049_modp_safety_wit_1 : p049_modp_safety_wit_1.
Axiom proof_of_p049_modp_safety_wit_2 : p049_modp_safety_wit_2.
Axiom proof_of_p049_modp_safety_wit_3 : p049_modp_safety_wit_3.
Axiom proof_of_p049_modp_safety_wit_4 : p049_modp_safety_wit_4.
Axiom proof_of_p049_modp_safety_wit_5 : p049_modp_safety_wit_5.
Axiom proof_of_p049_modp_safety_wit_6 : p049_modp_safety_wit_6.
Axiom proof_of_p049_modp_entail_wit_1 : p049_modp_entail_wit_1.
Axiom proof_of_p049_modp_entail_wit_2 : p049_modp_entail_wit_2.
Axiom proof_of_p049_modp_return_wit_1 : p049_modp_return_wit_1.

End VC_Correct.
