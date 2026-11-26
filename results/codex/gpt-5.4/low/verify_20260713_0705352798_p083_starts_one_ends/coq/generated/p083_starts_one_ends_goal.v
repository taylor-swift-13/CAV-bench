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
Local Open Scope sac.

(*----- Function p083_starts_one_ends -----*)

Definition p083_starts_one_ends_safety_wit_1 := 
forall (n_pre: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 10)) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p083_starts_one_ends_safety_wit_2 := 
forall (n_pre: Z) (PreH1 : (n_pre < 1)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 10)) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p083_starts_one_ends_safety_wit_3 := 
forall (n_pre: Z) (PreH1 : (n_pre >= 1)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 10)) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p083_starts_one_ends_safety_wit_4 := 
forall (n_pre: Z) (PreH1 : (n_pre = 1)) (PreH2 : (n_pre >= 1)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 10)) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p083_starts_one_ends_safety_wit_5 := 
forall (n_pre: Z) (PreH1 : (n_pre <> 1)) (PreH2 : (n_pre >= 1)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 10)) ,
  ((( &( "out" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (18 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 18) ”
.

Definition p083_starts_one_ends_safety_wit_6 := 
forall (n_pre: Z) (PreH1 : (n_pre <> 1)) (PreH2 : (n_pre >= 1)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 10)) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "out" ) )) # Int  |-> 18)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p083_starts_one_ends_safety_wit_7 := 
forall (n_pre: Z) (out: Z) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 10)) (PreH4 : (2 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (out = (18 * (Z.pow (10) ((i - 2 ))) ))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Int  |-> (out * 10 ))
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p083_starts_one_ends_safety_wit_8 := 
(
forall (n_pre: Z) (out: Z) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 10)) (PreH4 : (2 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (out = (18 * (Z.pow (10) ((i - 2 ))) ))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Int  |-> out)
|--
  “ ((out * 10 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out * 10 )) ”
) \/
(
forall (n_pre: Z) (out: Z) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 10)) (PreH4 : (2 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (out = (18 * (Z.pow (10) ((i - 2 ))) ))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Int  |-> out)
|--
  “ ((out * 10 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out * 10 )) ”
).

Definition p083_starts_one_ends_safety_wit_8_split_goal_1 := 
forall (n_pre: Z) (out: Z) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 10)) (PreH4 : (2 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (out = (18 * (Z.pow (10) ((i - 2 ))) ))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Int  |-> out)
|--
  “ ((out * 10 ) <= INT_MAX) ”
.

Definition p083_starts_one_ends_safety_wit_8_split_goal_2 := 
forall (n_pre: Z) (out: Z) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 10)) (PreH4 : (2 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (out = (18 * (Z.pow (10) ((i - 2 ))) ))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Int  |-> out)
|--
  “ ((INT_MIN) <= (out * 10 )) ”
.

Definition p083_starts_one_ends_safety_wit_9 := 
forall (n_pre: Z) (out: Z) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 10)) (PreH4 : (2 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (out = (18 * (Z.pow (10) ((i - 2 ))) ))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Int  |-> out)
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p083_starts_one_ends_entail_wit_1 := 
(
forall (n_pre: Z) (PreH1 : (n_pre <> 1)) (PreH2 : (n_pre >= 1)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 10)) ,
  TT && emp 
|--
  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= 10) ” 
  &&  “ (2 <= 2) ” 
  &&  “ (2 <= n_pre) ” 
  &&  “ (18 = (18 * (Z.pow (10) ((2 - 2 ))) )) ”
  &&  emp
) \/
(
forall (n_pre: Z) (PreH1 : (n_pre <> 1)) (PreH2 : (n_pre >= 1)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 10)) ,
  TT && emp 
|--
  “ (18 = (18 * (Z.pow (10) ((2 - 2 ))) )) ”
  &&  emp
).

Definition p083_starts_one_ends_entail_wit_1_split_goal_1 := 
forall (n_pre: Z) (PreH1 : (n_pre <> 1)) (PreH2 : (n_pre >= 1)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 10)) ,
  (18 = (18 * (Z.pow (10) ((2 - 2 ))) ))
.

Definition p083_starts_one_ends_entail_wit_2 := 
(
forall (n_pre: Z) (out: Z) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 10)) (PreH4 : (2 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (out = (18 * (Z.pow (10) ((i - 2 ))) ))) ,
  TT && emp 
|--
  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= 10) ” 
  &&  “ (2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n_pre) ” 
  &&  “ ((out * 10 ) = (18 * (Z.pow (10) (((i + 1 ) - 2 ))) )) ”
  &&  emp
) \/
(
forall (n_pre: Z) (out: Z) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 10)) (PreH4 : (2 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (out = (18 * (Z.pow (10) ((i - 2 ))) ))) ,
  TT && emp 
|--
  “ ((out * 10 ) = (18 * (Z.pow (10) (((i + 1 ) - 2 ))) )) ”
  &&  emp
).

Definition p083_starts_one_ends_entail_wit_2_split_goal_1 := 
forall (n_pre: Z) (out: Z) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 10)) (PreH4 : (2 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (out = (18 * (Z.pow (10) ((i - 2 ))) ))) ,
  ((out * 10 ) = (18 * (Z.pow (10) (((i + 1 ) - 2 ))) ))
.

Definition p083_starts_one_ends_return_wit_1 := 
(
forall (n_pre: Z) (out: Z) (i: Z) (PreH1 : (i >= n_pre)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 10)) (PreH4 : (2 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (out = (18 * (Z.pow (10) ((i - 2 ))) ))) ,
  TT && emp 
|--
  “ (2 <= n_pre) ” 
  &&  “ (out = (18 * (Z.pow (10) ((n_pre - 2 ))) )) ”
  &&  emp
) \/
(
forall (n_pre: Z) (out: Z) (i: Z) (PreH1 : (i >= n_pre)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 10)) (PreH4 : (2 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (out = (18 * (Z.pow (10) ((i - 2 ))) ))) ,
  TT && emp 
|--
  “ (out = (18 * (Z.pow (10) ((n_pre - 2 ))) )) ”
  &&  emp
).

Definition p083_starts_one_ends_return_wit_1_split_goal_1 := 
forall (n_pre: Z) (out: Z) (i: Z) (PreH1 : (i >= n_pre)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 10)) (PreH4 : (2 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (out = (18 * (Z.pow (10) ((i - 2 ))) ))) ,
  (out = (18 * (Z.pow (10) ((n_pre - 2 ))) ))
.

Definition p083_starts_one_ends_return_wit_2 := 
forall (n_pre: Z) (PreH1 : (n_pre = 1)) (PreH2 : (n_pre >= 1)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 10)) ,
  TT && emp 
|--
  “ (n_pre = 1) ” 
  &&  “ (1 = 1) ”
  &&  emp
.

Definition p083_starts_one_ends_return_wit_3 := 
forall (n_pre: Z) (PreH1 : (n_pre < 1)) (PreH2 : (0 <= n_pre)) (PreH3 : (n_pre <= 10)) ,
  TT && emp 
|--
  “ (n_pre < 1) ” 
  &&  “ (0 = 0) ”
  &&  emp
.

Module Type VC_Correct.


Axiom proof_of_p083_starts_one_ends_safety_wit_1 : p083_starts_one_ends_safety_wit_1.
Axiom proof_of_p083_starts_one_ends_safety_wit_2 : p083_starts_one_ends_safety_wit_2.
Axiom proof_of_p083_starts_one_ends_safety_wit_3 : p083_starts_one_ends_safety_wit_3.
Axiom proof_of_p083_starts_one_ends_safety_wit_4 : p083_starts_one_ends_safety_wit_4.
Axiom proof_of_p083_starts_one_ends_safety_wit_5 : p083_starts_one_ends_safety_wit_5.
Axiom proof_of_p083_starts_one_ends_safety_wit_6 : p083_starts_one_ends_safety_wit_6.
Axiom proof_of_p083_starts_one_ends_safety_wit_7 : p083_starts_one_ends_safety_wit_7.
Axiom proof_of_p083_starts_one_ends_safety_wit_8 : p083_starts_one_ends_safety_wit_8.
Axiom proof_of_p083_starts_one_ends_safety_wit_9 : p083_starts_one_ends_safety_wit_9.
Axiom proof_of_p083_starts_one_ends_entail_wit_1 : p083_starts_one_ends_entail_wit_1.
Axiom proof_of_p083_starts_one_ends_entail_wit_2 : p083_starts_one_ends_entail_wit_2.
Axiom proof_of_p083_starts_one_ends_return_wit_1 : p083_starts_one_ends_return_wit_1.
Axiom proof_of_p083_starts_one_ends_return_wit_2 : p083_starts_one_ends_return_wit_2.
Axiom proof_of_p083_starts_one_ends_return_wit_3 : p083_starts_one_ends_return_wit_3.

End VC_Correct.
