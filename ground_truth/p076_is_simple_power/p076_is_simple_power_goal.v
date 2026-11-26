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
Require Import p076_is_simple_power.
Local Open Scope sac.

(*----- Function p076_is_simple_power -----*)

Definition p076_is_simple_power_safety_wit_1 := 
forall (n_pre: Z) (x_pre: Z) (PreH1 : (1 <= x_pre)) (PreH2 : (x_pre <= INT_MAX)) (PreH3 : (1 <= n_pre)) (PreH4 : (n_pre <= INT_MAX)) (PreH5 : ((x_pre * n_pre ) <= INT_MAX)) ,
  ((( &( "count" ) )) # Int  |->_)
  **  ((( &( "p" ) )) # Int  |-> 1)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p076_is_simple_power_safety_wit_2 := 
forall (n_pre: Z) (x_pre: Z) (PreH1 : (1 <= x_pre)) (PreH2 : (x_pre <= INT_MAX)) (PreH3 : (1 <= n_pre)) (PreH4 : (n_pre <= INT_MAX)) (PreH5 : ((x_pre * n_pre ) <= INT_MAX)) ,
  ((( &( "p" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p076_is_simple_power_safety_wit_3 := 
forall (n_pre: Z) (x_pre: Z) (count: Z) (p: Z) (PreH1 : (p <= x_pre)) (PreH2 : (1 <= p)) (PreH3 : (0 <= count)) (PreH4 : (count <= 100)) (PreH5 : (sp_inv x_pre n_pre count p )) (PreH6 : (1 <= x_pre)) (PreH7 : (x_pre <= INT_MAX)) (PreH8 : (1 <= n_pre)) (PreH9 : (n_pre <= INT_MAX)) (PreH10 : ((x_pre * n_pre ) <= INT_MAX)) ,
  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (100 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 100) ”
.

Definition p076_is_simple_power_safety_wit_4 := 
forall (n_pre: Z) (x_pre: Z) (count: Z) (p: Z) (PreH1 : (p = x_pre)) (PreH2 : (count < 100)) (PreH3 : (p <= x_pre)) (PreH4 : (1 <= p)) (PreH5 : (0 <= count)) (PreH6 : (count <= 100)) (PreH7 : (sp_inv x_pre n_pre count p )) (PreH8 : (1 <= x_pre)) (PreH9 : (x_pre <= INT_MAX)) (PreH10 : (1 <= n_pre)) (PreH11 : (n_pre <= INT_MAX)) (PreH12 : ((x_pre * n_pre ) <= INT_MAX)) ,
  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p076_is_simple_power_safety_wit_5 := 
(
forall (n_pre: Z) (x_pre: Z) (count: Z) (p: Z) (PreH1 : (p <> x_pre)) (PreH2 : (count < 100)) (PreH3 : (p <= x_pre)) (PreH4 : (1 <= p)) (PreH5 : (0 <= count)) (PreH6 : (count <= 100)) (PreH7 : (sp_inv x_pre n_pre count p )) (PreH8 : (1 <= x_pre)) (PreH9 : (x_pre <= INT_MAX)) (PreH10 : (1 <= n_pre)) (PreH11 : (n_pre <= INT_MAX)) (PreH12 : ((x_pre * n_pre ) <= INT_MAX)) ,
  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ ((p * n_pre ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (p * n_pre )) ”
) \/
(
forall (n_pre: Z) (x_pre: Z) (count: Z) (p: Z) (PreH1 : (p <> x_pre)) (PreH2 : (count < 100)) (PreH3 : (p <= x_pre)) (PreH4 : (1 <= p)) (PreH5 : (0 <= count)) (PreH6 : (count <= 100)) (PreH7 : (sp_inv x_pre n_pre count p )) (PreH8 : (1 <= x_pre)) (PreH9 : (x_pre <= INT_MAX)) (PreH10 : (1 <= n_pre)) (PreH11 : (n_pre <= INT_MAX)) (PreH12 : ((x_pre * n_pre ) <= INT_MAX)) ,
  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ ((p * n_pre ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (p * n_pre )) ”
).

Definition p076_is_simple_power_safety_wit_5_split_goal_1 := 
forall (n_pre: Z) (x_pre: Z) (count: Z) (p: Z) (PreH1 : (p <> x_pre)) (PreH2 : (count < 100)) (PreH3 : (p <= x_pre)) (PreH4 : (1 <= p)) (PreH5 : (0 <= count)) (PreH6 : (count <= 100)) (PreH7 : (sp_inv x_pre n_pre count p )) (PreH8 : (1 <= x_pre)) (PreH9 : (x_pre <= INT_MAX)) (PreH10 : (1 <= n_pre)) (PreH11 : (n_pre <= INT_MAX)) (PreH12 : ((x_pre * n_pre ) <= INT_MAX)) ,
  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ ((p * n_pre ) <= INT_MAX) ”
.

Definition p076_is_simple_power_safety_wit_5_split_goal_2 := 
forall (n_pre: Z) (x_pre: Z) (count: Z) (p: Z) (PreH1 : (p <> x_pre)) (PreH2 : (count < 100)) (PreH3 : (p <= x_pre)) (PreH4 : (1 <= p)) (PreH5 : (0 <= count)) (PreH6 : (count <= 100)) (PreH7 : (sp_inv x_pre n_pre count p )) (PreH8 : (1 <= x_pre)) (PreH9 : (x_pre <= INT_MAX)) (PreH10 : (1 <= n_pre)) (PreH11 : (n_pre <= INT_MAX)) (PreH12 : ((x_pre * n_pre ) <= INT_MAX)) ,
  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ ((INT_MIN) <= (p * n_pre )) ”
.

Definition p076_is_simple_power_safety_wit_6 := 
forall (n_pre: Z) (x_pre: Z) (count: Z) (p: Z) (PreH1 : (p <> x_pre)) (PreH2 : (count < 100)) (PreH3 : (p <= x_pre)) (PreH4 : (1 <= p)) (PreH5 : (0 <= count)) (PreH6 : (count <= 100)) (PreH7 : (sp_inv x_pre n_pre count p )) (PreH8 : (1 <= x_pre)) (PreH9 : (x_pre <= INT_MAX)) (PreH10 : (1 <= n_pre)) (PreH11 : (n_pre <= INT_MAX)) (PreH12 : ((x_pre * n_pre ) <= INT_MAX)) ,
  ((( &( "p" ) )) # Int  |-> (p * n_pre ))
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ ((count + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (count + 1 )) ”
.

Definition p076_is_simple_power_safety_wit_7 := 
forall (n_pre: Z) (x_pre: Z) (count: Z) (p: Z) (PreH1 : (p <> x_pre)) (PreH2 : (count < 100)) (PreH3 : (p <= x_pre)) (PreH4 : (1 <= p)) (PreH5 : (0 <= count)) (PreH6 : (count <= 100)) (PreH7 : (sp_inv x_pre n_pre count p )) (PreH8 : (1 <= x_pre)) (PreH9 : (x_pre <= INT_MAX)) (PreH10 : (1 <= n_pre)) (PreH11 : (n_pre <= INT_MAX)) (PreH12 : ((x_pre * n_pre ) <= INT_MAX)) ,
  ((( &( "p" ) )) # Int  |-> (p * n_pre ))
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p076_is_simple_power_safety_wit_8 := 
forall (n_pre: Z) (x_pre: Z) (count: Z) (p: Z) (PreH1 : (p > x_pre)) (PreH2 : (1 <= p)) (PreH3 : (0 <= count)) (PreH4 : (count <= 100)) (PreH5 : (sp_inv x_pre n_pre count p )) (PreH6 : (1 <= x_pre)) (PreH7 : (x_pre <= INT_MAX)) (PreH8 : (1 <= n_pre)) (PreH9 : (n_pre <= INT_MAX)) (PreH10 : ((x_pre * n_pre ) <= INT_MAX)) ,
  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p076_is_simple_power_safety_wit_9 := 
forall (n_pre: Z) (x_pre: Z) (count: Z) (p: Z) (PreH1 : (count >= 100)) (PreH2 : (p <= x_pre)) (PreH3 : (1 <= p)) (PreH4 : (0 <= count)) (PreH5 : (count <= 100)) (PreH6 : (sp_inv x_pre n_pre count p )) (PreH7 : (1 <= x_pre)) (PreH8 : (x_pre <= INT_MAX)) (PreH9 : (1 <= n_pre)) (PreH10 : (n_pre <= INT_MAX)) (PreH11 : ((x_pre * n_pre ) <= INT_MAX)) ,
  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p076_is_simple_power_entail_wit_1 := 
(
forall (n_pre: Z) (x_pre: Z) (PreH1 : (1 <= x_pre)) (PreH2 : (x_pre <= INT_MAX)) (PreH3 : (1 <= n_pre)) (PreH4 : (n_pre <= INT_MAX)) (PreH5 : ((x_pre * n_pre ) <= INT_MAX)) ,
  TT && emp 
|--
  “ (1 <= 1) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= 100) ” 
  &&  “ (sp_inv x_pre n_pre 0 1 ) ” 
  &&  “ (1 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((x_pre * n_pre ) <= INT_MAX) ”
  &&  emp
) \/
(
forall (n_pre: Z) (x_pre: Z) (PreH1 : (1 <= x_pre)) (PreH2 : (x_pre <= INT_MAX)) (PreH3 : (1 <= n_pre)) (PreH4 : (n_pre <= INT_MAX)) (PreH5 : ((x_pre * n_pre ) <= INT_MAX)) ,
  TT && emp 
|--
  “ (sp_inv x_pre n_pre 0 1 ) ”
  &&  emp
).

Definition p076_is_simple_power_entail_wit_1_split_goal_1 := 
forall (n_pre: Z) (x_pre: Z) (PreH1 : (1 <= x_pre)) (PreH2 : (x_pre <= INT_MAX)) (PreH3 : (1 <= n_pre)) (PreH4 : (n_pre <= INT_MAX)) (PreH5 : ((x_pre * n_pre ) <= INT_MAX)) ,
  (sp_inv x_pre n_pre 0 1 )
.

Definition p076_is_simple_power_entail_wit_2 := 
(
forall (n_pre: Z) (x_pre: Z) (count: Z) (p: Z) (PreH1 : (p <> x_pre)) (PreH2 : (count < 100)) (PreH3 : (p <= x_pre)) (PreH4 : (1 <= p)) (PreH5 : (0 <= count)) (PreH6 : (count <= 100)) (PreH7 : (sp_inv x_pre n_pre count p )) (PreH8 : (1 <= x_pre)) (PreH9 : (x_pre <= INT_MAX)) (PreH10 : (1 <= n_pre)) (PreH11 : (n_pre <= INT_MAX)) (PreH12 : ((x_pre * n_pre ) <= INT_MAX)) ,
  TT && emp 
|--
  “ (1 <= (p * n_pre )) ” 
  &&  “ (0 <= (count + 1 )) ” 
  &&  “ ((count + 1 ) <= 100) ” 
  &&  “ (sp_inv x_pre n_pre (count + 1 ) (p * n_pre ) ) ” 
  &&  “ (1 <= x_pre) ” 
  &&  “ (x_pre <= INT_MAX) ” 
  &&  “ (1 <= n_pre) ” 
  &&  “ (n_pre <= INT_MAX) ” 
  &&  “ ((x_pre * n_pre ) <= INT_MAX) ”
  &&  emp
) \/
(
forall (n_pre: Z) (x_pre: Z) (count: Z) (p: Z) (PreH1 : (p <> x_pre)) (PreH2 : (count < 100)) (PreH3 : (p <= x_pre)) (PreH4 : (1 <= p)) (PreH5 : (0 <= count)) (PreH6 : (count <= 100)) (PreH7 : (sp_inv x_pre n_pre count p )) (PreH8 : (1 <= x_pre)) (PreH9 : (x_pre <= INT_MAX)) (PreH10 : (1 <= n_pre)) (PreH11 : (n_pre <= INT_MAX)) (PreH12 : ((x_pre * n_pre ) <= INT_MAX)) ,
  TT && emp 
|--
  “ (sp_inv x_pre n_pre (count + 1 ) (p * n_pre ) ) ”
  &&  emp
).

Definition p076_is_simple_power_entail_wit_2_split_goal_1 := 
forall (n_pre: Z) (x_pre: Z) (count: Z) (p: Z) (PreH1 : (p <> x_pre)) (PreH2 : (count < 100)) (PreH3 : (p <= x_pre)) (PreH4 : (1 <= p)) (PreH5 : (0 <= count)) (PreH6 : (count <= 100)) (PreH7 : (sp_inv x_pre n_pre count p )) (PreH8 : (1 <= x_pre)) (PreH9 : (x_pre <= INT_MAX)) (PreH10 : (1 <= n_pre)) (PreH11 : (n_pre <= INT_MAX)) (PreH12 : ((x_pre * n_pre ) <= INT_MAX)) ,
  (sp_inv x_pre n_pre (count + 1 ) (p * n_pre ) )
.

Definition p076_is_simple_power_return_wit_1 := 
(
forall (n_pre: Z) (x_pre: Z) (count: Z) (p: Z) (PreH1 : (p > x_pre)) (PreH2 : (1 <= p)) (PreH3 : (0 <= count)) (PreH4 : (count <= 100)) (PreH5 : (sp_inv x_pre n_pre count p )) (PreH6 : (1 <= x_pre)) (PreH7 : (x_pre <= INT_MAX)) (PreH8 : (1 <= n_pre)) (PreH9 : (n_pre <= INT_MAX)) (PreH10 : ((x_pre * n_pre ) <= INT_MAX)) ,
  TT && emp 
|--
  “ (is_simple_power_spec x_pre n_pre 0 ) ”
  &&  emp
) \/
(
forall (n_pre: Z) (x_pre: Z) (count: Z) (p: Z) (PreH1 : (p > x_pre)) (PreH2 : (1 <= p)) (PreH3 : (0 <= count)) (PreH4 : (count <= 100)) (PreH5 : (sp_inv x_pre n_pre count p )) (PreH6 : (1 <= x_pre)) (PreH7 : (x_pre <= INT_MAX)) (PreH8 : (1 <= n_pre)) (PreH9 : (n_pre <= INT_MAX)) (PreH10 : ((x_pre * n_pre ) <= INT_MAX)) ,
  TT && emp 
|--
  “ (is_simple_power_spec x_pre n_pre 0 ) ”
  &&  emp
).

Definition p076_is_simple_power_return_wit_1_split_goal_1 := 
forall (n_pre: Z) (x_pre: Z) (count: Z) (p: Z) (PreH1 : (p > x_pre)) (PreH2 : (1 <= p)) (PreH3 : (0 <= count)) (PreH4 : (count <= 100)) (PreH5 : (sp_inv x_pre n_pre count p )) (PreH6 : (1 <= x_pre)) (PreH7 : (x_pre <= INT_MAX)) (PreH8 : (1 <= n_pre)) (PreH9 : (n_pre <= INT_MAX)) (PreH10 : ((x_pre * n_pre ) <= INT_MAX)) ,
  (is_simple_power_spec x_pre n_pre 0 )
.

Definition p076_is_simple_power_return_wit_2 := 
(
forall (n_pre: Z) (x_pre: Z) (count: Z) (p: Z) (PreH1 : (count >= 100)) (PreH2 : (p <= x_pre)) (PreH3 : (1 <= p)) (PreH4 : (0 <= count)) (PreH5 : (count <= 100)) (PreH6 : (sp_inv x_pre n_pre count p )) (PreH7 : (1 <= x_pre)) (PreH8 : (x_pre <= INT_MAX)) (PreH9 : (1 <= n_pre)) (PreH10 : (n_pre <= INT_MAX)) (PreH11 : ((x_pre * n_pre ) <= INT_MAX)) ,
  TT && emp 
|--
  “ (is_simple_power_spec x_pre n_pre 0 ) ”
  &&  emp
) \/
(
forall (n_pre: Z) (x_pre: Z) (count: Z) (p: Z) (PreH1 : (count >= 100)) (PreH2 : (p <= x_pre)) (PreH3 : (1 <= p)) (PreH4 : (0 <= count)) (PreH5 : (count <= 100)) (PreH6 : (sp_inv x_pre n_pre count p )) (PreH7 : (1 <= x_pre)) (PreH8 : (x_pre <= INT_MAX)) (PreH9 : (1 <= n_pre)) (PreH10 : (n_pre <= INT_MAX)) (PreH11 : ((x_pre * n_pre ) <= INT_MAX)) ,
  TT && emp 
|--
  “ (is_simple_power_spec x_pre n_pre 0 ) ”
  &&  emp
).

Definition p076_is_simple_power_return_wit_2_split_goal_1 := 
forall (n_pre: Z) (x_pre: Z) (count: Z) (p: Z) (PreH1 : (count >= 100)) (PreH2 : (p <= x_pre)) (PreH3 : (1 <= p)) (PreH4 : (0 <= count)) (PreH5 : (count <= 100)) (PreH6 : (sp_inv x_pre n_pre count p )) (PreH7 : (1 <= x_pre)) (PreH8 : (x_pre <= INT_MAX)) (PreH9 : (1 <= n_pre)) (PreH10 : (n_pre <= INT_MAX)) (PreH11 : ((x_pre * n_pre ) <= INT_MAX)) ,
  (is_simple_power_spec x_pre n_pre 0 )
.

Definition p076_is_simple_power_return_wit_3 := 
(
forall (n_pre: Z) (x_pre: Z) (count: Z) (p: Z) (PreH1 : (p = x_pre)) (PreH2 : (count < 100)) (PreH3 : (p <= x_pre)) (PreH4 : (1 <= p)) (PreH5 : (0 <= count)) (PreH6 : (count <= 100)) (PreH7 : (sp_inv x_pre n_pre count p )) (PreH8 : (1 <= x_pre)) (PreH9 : (x_pre <= INT_MAX)) (PreH10 : (1 <= n_pre)) (PreH11 : (n_pre <= INT_MAX)) (PreH12 : ((x_pre * n_pre ) <= INT_MAX)) ,
  TT && emp 
|--
  “ (is_simple_power_spec x_pre n_pre 1 ) ”
  &&  emp
) \/
(
forall (n_pre: Z) (x_pre: Z) (count: Z) (p: Z) (PreH1 : (p = x_pre)) (PreH2 : (count < 100)) (PreH3 : (p <= x_pre)) (PreH4 : (1 <= p)) (PreH5 : (0 <= count)) (PreH6 : (count <= 100)) (PreH7 : (sp_inv x_pre n_pre count p )) (PreH8 : (1 <= x_pre)) (PreH9 : (x_pre <= INT_MAX)) (PreH10 : (1 <= n_pre)) (PreH11 : (n_pre <= INT_MAX)) (PreH12 : ((x_pre * n_pre ) <= INT_MAX)) ,
  TT && emp 
|--
  “ (is_simple_power_spec x_pre n_pre 1 ) ”
  &&  emp
).

Definition p076_is_simple_power_return_wit_3_split_goal_1 := 
forall (n_pre: Z) (x_pre: Z) (count: Z) (p: Z) (PreH1 : (p = x_pre)) (PreH2 : (count < 100)) (PreH3 : (p <= x_pre)) (PreH4 : (1 <= p)) (PreH5 : (0 <= count)) (PreH6 : (count <= 100)) (PreH7 : (sp_inv x_pre n_pre count p )) (PreH8 : (1 <= x_pre)) (PreH9 : (x_pre <= INT_MAX)) (PreH10 : (1 <= n_pre)) (PreH11 : (n_pre <= INT_MAX)) (PreH12 : ((x_pre * n_pre ) <= INT_MAX)) ,
  (is_simple_power_spec x_pre n_pre 1 )
.

Module Type VC_Correct.


Axiom proof_of_p076_is_simple_power_safety_wit_1 : p076_is_simple_power_safety_wit_1.
Axiom proof_of_p076_is_simple_power_safety_wit_2 : p076_is_simple_power_safety_wit_2.
Axiom proof_of_p076_is_simple_power_safety_wit_3 : p076_is_simple_power_safety_wit_3.
Axiom proof_of_p076_is_simple_power_safety_wit_4 : p076_is_simple_power_safety_wit_4.
Axiom proof_of_p076_is_simple_power_safety_wit_5 : p076_is_simple_power_safety_wit_5.
Axiom proof_of_p076_is_simple_power_safety_wit_6 : p076_is_simple_power_safety_wit_6.
Axiom proof_of_p076_is_simple_power_safety_wit_7 : p076_is_simple_power_safety_wit_7.
Axiom proof_of_p076_is_simple_power_safety_wit_8 : p076_is_simple_power_safety_wit_8.
Axiom proof_of_p076_is_simple_power_safety_wit_9 : p076_is_simple_power_safety_wit_9.
Axiom proof_of_p076_is_simple_power_entail_wit_1 : p076_is_simple_power_entail_wit_1.
Axiom proof_of_p076_is_simple_power_entail_wit_2 : p076_is_simple_power_entail_wit_2.
Axiom proof_of_p076_is_simple_power_return_wit_1 : p076_is_simple_power_return_wit_1.
Axiom proof_of_p076_is_simple_power_return_wit_2 : p076_is_simple_power_return_wit_2.
Axiom proof_of_p076_is_simple_power_return_wit_3 : p076_is_simple_power_return_wit_3.

End VC_Correct.
