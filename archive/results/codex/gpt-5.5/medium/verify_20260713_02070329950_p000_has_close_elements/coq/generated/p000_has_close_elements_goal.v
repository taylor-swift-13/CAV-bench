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

(*----- Function p000_has_close_elements -----*)

Definition p000_has_close_elements_safety_wit_1 := 
forall (threshold_pre: fp32) (numbers_size_pre: Z) (numbers_pre: Z) (PreH1 : (0 <= numbers_size_pre)) (PreH2 : (numbers_size_pre <= 1)) ,
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "threshold" ) )) # Float  |-> threshold_pre)
  **  ((( &( "numbers_size" ) )) # Int  |-> numbers_size_pre)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p000_has_close_elements_safety_wit_2 := 
forall (threshold_pre: fp32) (numbers_size_pre: Z) (numbers_pre: Z) (PreH1 : (0 <= numbers_size_pre)) (PreH2 : (numbers_size_pre <= 1)) ,
  ((( &( "j" ) )) # Int  |-> 0)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "threshold" ) )) # Float  |-> threshold_pre)
  **  ((( &( "numbers_size" ) )) # Int  |-> numbers_size_pre)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p000_has_close_elements_safety_wit_3 := 
forall (threshold_pre: fp32) (numbers_pre: Z) (j: Z) (i: Z) (numbers_size: Z) (PreH1 : (i < numbers_size)) (PreH2 : (0 <= numbers_size)) (PreH3 : (numbers_size <= 1)) (PreH4 : (0 <= i)) (PreH5 : (i <= numbers_size)) (PreH6 : (0 <= j)) (PreH7 : (j <= numbers_size)) ,
  ((( &( "numbers_size" ) )) # Int  |-> numbers_size)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers_pre)
  **  ((( &( "threshold" ) )) # Float  |-> threshold_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p000_has_close_elements_safety_wit_4 := 
forall (threshold_pre: fp32) (numbers_pre: Z) (j: Z) (i: Z) (numbers_size: Z) (PreH1 : (i < numbers_size)) (PreH2 : (0 <= numbers_size)) (PreH3 : (numbers_size <= 1)) (PreH4 : (0 <= i)) (PreH5 : (i <= numbers_size)) (PreH6 : (0 <= j)) (PreH7 : (j <= numbers_size)) ,
  ((( &( "numbers_size" ) )) # Int  |-> numbers_size)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers_pre)
  **  ((( &( "threshold" ) )) # Float  |-> threshold_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p000_has_close_elements_safety_wit_5 := 
forall (threshold_pre: fp32) (numbers_pre: Z) (j: Z) (i: Z) (numbers_size: Z) (PreH1 : (j < numbers_size)) (PreH2 : (0 <= numbers_size)) (PreH3 : (numbers_size <= 1)) (PreH4 : (0 <= i)) (PreH5 : (i < numbers_size)) (PreH6 : ((i + 1 ) <= j)) (PreH7 : (j <= numbers_size)) ,
  ((( &( "numbers_size" ) )) # Int  |-> numbers_size)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers_pre)
  **  ((( &( "threshold" ) )) # Float  |-> threshold_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ False ”
.

Definition p000_has_close_elements_safety_wit_6 := 
forall (threshold_pre: fp32) (numbers_pre: Z) (j: Z) (i: Z) (numbers_size: Z) (PreH1 : (j >= numbers_size)) (PreH2 : (0 <= numbers_size)) (PreH3 : (numbers_size <= 1)) (PreH4 : (0 <= i)) (PreH5 : (i < numbers_size)) (PreH6 : ((i + 1 ) <= j)) (PreH7 : (j <= numbers_size)) ,
  ((( &( "numbers_size" ) )) # Int  |-> numbers_size)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers_pre)
  **  ((( &( "threshold" ) )) # Float  |-> threshold_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p000_has_close_elements_safety_wit_7 := 
forall (threshold_pre: fp32) (numbers_pre: Z) (j: Z) (i: Z) (numbers_size: Z) (PreH1 : (i >= numbers_size)) (PreH2 : (0 <= numbers_size)) (PreH3 : (numbers_size <= 1)) (PreH4 : (0 <= i)) (PreH5 : (i <= numbers_size)) (PreH6 : (0 <= j)) (PreH7 : (j <= numbers_size)) ,
  ((( &( "numbers_size" ) )) # Int  |-> numbers_size)
  **  ((( &( "numbers" ) )) # Ptr  |-> numbers_pre)
  **  ((( &( "threshold" ) )) # Float  |-> threshold_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p000_has_close_elements_entail_wit_1 := 
forall (numbers_size_pre: Z) (PreH1 : (0 <= numbers_size_pre)) (PreH2 : (numbers_size_pre <= 1)) ,
  TT && emp 
|--
  “ (0 <= numbers_size_pre) ” 
  &&  “ (numbers_size_pre <= 1) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= numbers_size_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= numbers_size_pre) ”
  &&  emp
.

Definition p000_has_close_elements_entail_wit_2 := 
forall (j: Z) (i: Z) (numbers_size: Z) (PreH1 : (i < numbers_size)) (PreH2 : (0 <= numbers_size)) (PreH3 : (numbers_size <= 1)) (PreH4 : (0 <= i)) (PreH5 : (i <= numbers_size)) (PreH6 : (0 <= j)) (PreH7 : (j <= numbers_size)) ,
  TT && emp 
|--
  “ (0 <= numbers_size) ” 
  &&  “ (numbers_size <= 1) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < numbers_size) ” 
  &&  “ ((i + 1 ) <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= numbers_size) ”
  &&  emp
.

Definition p000_has_close_elements_entail_wit_3 := 
forall (j: Z) (i: Z) (numbers_size: Z) (PreH1 : (j >= numbers_size)) (PreH2 : (0 <= numbers_size)) (PreH3 : (numbers_size <= 1)) (PreH4 : (0 <= i)) (PreH5 : (i < numbers_size)) (PreH6 : ((i + 1 ) <= j)) (PreH7 : (j <= numbers_size)) ,
  TT && emp 
|--
  “ (0 <= numbers_size) ” 
  &&  “ (numbers_size <= 1) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= numbers_size) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= numbers_size) ”
  &&  emp
.

Definition p000_has_close_elements_return_wit_1 := 
forall (j: Z) (i: Z) (numbers_size: Z) (PreH1 : (i >= numbers_size)) (PreH2 : (0 <= numbers_size)) (PreH3 : (numbers_size <= 1)) (PreH4 : (0 <= i)) (PreH5 : (i <= numbers_size)) (PreH6 : (0 <= j)) (PreH7 : (j <= numbers_size)) ,
  TT && emp 
|--
  “ (0 = 0) ”
  &&  emp
.

Module Type VC_Correct.


Axiom proof_of_p000_has_close_elements_safety_wit_1 : p000_has_close_elements_safety_wit_1.
Axiom proof_of_p000_has_close_elements_safety_wit_2 : p000_has_close_elements_safety_wit_2.
Axiom proof_of_p000_has_close_elements_safety_wit_3 : p000_has_close_elements_safety_wit_3.
Axiom proof_of_p000_has_close_elements_safety_wit_4 : p000_has_close_elements_safety_wit_4.
Axiom proof_of_p000_has_close_elements_safety_wit_5 : p000_has_close_elements_safety_wit_5.
Axiom proof_of_p000_has_close_elements_safety_wit_6 : p000_has_close_elements_safety_wit_6.
Axiom proof_of_p000_has_close_elements_safety_wit_7 : p000_has_close_elements_safety_wit_7.
Axiom proof_of_p000_has_close_elements_entail_wit_1 : p000_has_close_elements_entail_wit_1.
Axiom proof_of_p000_has_close_elements_entail_wit_2 : p000_has_close_elements_entail_wit_2.
Axiom proof_of_p000_has_close_elements_entail_wit_3 : p000_has_close_elements_entail_wit_3.
Axiom proof_of_p000_has_close_elements_return_wit_1 : p000_has_close_elements_return_wit_1.

End VC_Correct.
