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

(*----- Function p041_car_race_collision -----*)

Definition p041_car_race_collision_safety_wit_1 := 
(
forall (n_pre: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 46340)) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ ((n_pre * n_pre ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n_pre * n_pre )) ”
) \/
(
forall (n_pre: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 46340)) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ ((n_pre * n_pre ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n_pre * n_pre )) ”
).

Definition p041_car_race_collision_safety_wit_1_split_goal_1 := 
forall (n_pre: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 46340)) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ ((n_pre * n_pre ) <= INT_MAX) ”
.

Definition p041_car_race_collision_safety_wit_1_split_goal_2 := 
forall (n_pre: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 46340)) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ ((INT_MIN) <= (n_pre * n_pre )) ”
.

Definition p041_car_race_collision_return_wit_1 := 
forall (n_pre: Z) (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 46340)) ,
  TT && emp 
|--
  “ ((n_pre * n_pre ) = (n_pre * n_pre )) ”
  &&  emp
.

Module Type VC_Correct.


Axiom proof_of_p041_car_race_collision_safety_wit_1 : p041_car_race_collision_safety_wit_1.
Axiom proof_of_p041_car_race_collision_return_wit_1 : p041_car_race_collision_return_wit_1.

End VC_Correct.
