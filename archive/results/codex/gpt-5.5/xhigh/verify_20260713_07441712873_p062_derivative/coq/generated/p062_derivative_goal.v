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

(*----- Function p062_derivative -----*)

Definition p062_derivative_safety_wit_1 := 
forall (xs_size_pre: Z) (xs_pre: Z) (PreH1 : (xs_size_pre > 0)) (PreH2 : (xs_size_pre <= 1)) ,
  ((( &( "out_size" ) )) # Int  |->_)
  **  ((( &( "xs_size" ) )) # Int  |-> xs_size_pre)
  **  ((( &( "xs" ) )) # Ptr  |-> xs_pre)
|--
  “ ((xs_size_pre - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (xs_size_pre - 1 )) ”
.

Definition p062_derivative_safety_wit_2 := 
forall (xs_size_pre: Z) (xs_pre: Z) (PreH1 : (xs_size_pre <= 1)) ,
  ((( &( "out_size" ) )) # Int  |->_)
  **  ((( &( "xs_size" ) )) # Int  |-> xs_size_pre)
  **  ((( &( "xs" ) )) # Ptr  |-> xs_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p062_derivative_safety_wit_3 := 
forall (xs_size_pre: Z) (xs_pre: Z) (PreH1 : (xs_size_pre > 0)) (PreH2 : (xs_size_pre <= 1)) ,
  ((( &( "out_size" ) )) # Int  |->_)
  **  ((( &( "xs_size" ) )) # Int  |-> xs_size_pre)
  **  ((( &( "xs" ) )) # Ptr  |-> xs_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p062_derivative_safety_wit_4 := 
forall (xs_size_pre: Z) (xs_pre: Z) (PreH1 : (xs_size_pre <= 0)) (PreH2 : (xs_size_pre <= 1)) ,
  ((( &( "out_size" ) )) # Int  |->_)
  **  ((( &( "xs_size" ) )) # Int  |-> xs_size_pre)
  **  ((( &( "xs" ) )) # Ptr  |-> xs_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p062_derivative_safety_wit_5 := 
forall (xs_size_pre: Z) (xs_pre: Z) (retval: Z) (PreH1 : (xs_size_pre > 0)) (PreH2 : (xs_size_pre <= 1)) ,
  ((( &( "out_data" ) )) # Ptr  |-> retval)
  **  ((( &( "out_size" ) )) # Int  |-> (xs_size_pre - 1 ))
  **  ((( &( "xs_size" ) )) # Int  |-> xs_size_pre)
  **  ((( &( "xs" ) )) # Ptr  |-> xs_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p062_derivative_safety_wit_6 := 
forall (xs_size_pre: Z) (xs_pre: Z) (retval: Z) (PreH1 : (xs_size_pre <= 0)) (PreH2 : (xs_size_pre <= 1)) ,
  ((( &( "out_data" ) )) # Ptr  |-> retval)
  **  ((( &( "out_size" ) )) # Int  |-> 0)
  **  ((( &( "xs_size" ) )) # Int  |-> xs_size_pre)
  **  ((( &( "xs" ) )) # Ptr  |-> xs_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p062_derivative_safety_wit_7 := 
forall (xs_size_pre: Z) (xs_pre: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (xs_size_pre <= 0)) (PreH3 : (xs_size_pre <= 1)) ,
  ((( &( "out_data" ) )) # Ptr  |-> retval)
  **  ((( &( "out_size" ) )) # Int  |-> 0)
  **  ((( &( "xs_size" ) )) # Int  |-> xs_size_pre)
  **  ((( &( "xs" ) )) # Ptr  |-> xs_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p062_derivative_safety_wit_8 := 
forall (xs_size_pre: Z) (xs_pre: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (xs_size_pre > 0)) (PreH3 : (xs_size_pre <= 1)) ,
  ((( &( "out_data" ) )) # Ptr  |-> retval)
  **  ((( &( "out_size" ) )) # Int  |-> (xs_size_pre - 1 ))
  **  ((( &( "xs_size" ) )) # Int  |-> xs_size_pre)
  **  ((( &( "xs" ) )) # Ptr  |-> xs_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p062_derivative_safety_wit_9 := 
forall (xs_size_pre: Z) (xs_pre: Z) (retval: Z) (PreH1 : ((xs_size_pre - 1 ) > 0)) (PreH2 : (retval = 0)) (PreH3 : (xs_size_pre > 0)) (PreH4 : (xs_size_pre <= 1)) ,
  ((( &( "out_data" ) )) # Ptr  |-> retval)
  **  ((( &( "out_size" ) )) # Int  |-> (xs_size_pre - 1 ))
  **  ((( &( "xs_size" ) )) # Int  |-> xs_size_pre)
  **  ((( &( "xs" ) )) # Ptr  |-> xs_pre)
|--
  “ False ”
.

Definition p062_derivative_safety_wit_10 := 
forall (xs_size_pre: Z) (xs_pre: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (xs_size_pre <= 0)) (PreH3 : (xs_size_pre <= 1)) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "out_data" ) )) # Ptr  |-> retval)
  **  ((( &( "out_size" ) )) # Int  |-> 0)
  **  ((( &( "xs_size" ) )) # Int  |-> xs_size_pre)
  **  ((( &( "xs" ) )) # Ptr  |-> xs_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p062_derivative_safety_wit_11 := 
forall (xs_size_pre: Z) (xs_pre: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (xs_size_pre > 0)) (PreH3 : (xs_size_pre <= 1)) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "out_data" ) )) # Ptr  |-> retval)
  **  ((( &( "out_size" ) )) # Int  |-> (xs_size_pre - 1 ))
  **  ((( &( "xs_size" ) )) # Int  |-> xs_size_pre)
  **  ((( &( "xs" ) )) # Ptr  |-> xs_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p062_derivative_safety_wit_12 := 
forall (xs_size_pre: Z) (xs_pre: Z) (retval: Z) (PreH1 : ((xs_size_pre - 1 ) <= 0)) (PreH2 : (retval = 0)) (PreH3 : (xs_size_pre > 0)) (PreH4 : (xs_size_pre <= 1)) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "out_data" ) )) # Ptr  |-> retval)
  **  ((( &( "out_size" ) )) # Int  |-> (xs_size_pre - 1 ))
  **  ((( &( "xs_size" ) )) # Int  |-> xs_size_pre)
  **  ((( &( "xs" ) )) # Ptr  |-> xs_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p062_derivative_safety_wit_13 := 
forall (xs_size_pre: Z) (xs_pre: Z) (retval: Z) (PreH1 : (retval = 0)) (PreH2 : (xs_size_pre <= 0)) (PreH3 : (xs_size_pre <= 1)) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "out_data" ) )) # Ptr  |-> retval)
  **  ((( &( "out_size" ) )) # Int  |-> 0)
  **  ((( &( "xs_size" ) )) # Int  |-> xs_size_pre)
  **  ((( &( "xs" ) )) # Ptr  |-> xs_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p062_derivative_safety_wit_14 := 
forall (xs_size_pre: Z) (xs_pre: Z) (retval: Z) (PreH1 : (1 < xs_size_pre)) (PreH2 : (retval <> 0)) (PreH3 : (xs_size_pre <= 0)) (PreH4 : (xs_size_pre <= 1)) ,
  ((( &( "i" ) )) # Int  |-> 1)
  **  ((( &( "out_data" ) )) # Ptr  |-> retval)
  **  ((( &( "out_size" ) )) # Int  |-> 0)
  **  ((( &( "xs_size" ) )) # Int  |-> xs_size_pre)
  **  ((( &( "xs" ) )) # Ptr  |-> xs_pre)
|--
  “ False ”
.

Definition p062_derivative_safety_wit_15 := 
forall (xs_size_pre: Z) (xs_pre: Z) (retval: Z) (PreH1 : (1 < xs_size_pre)) (PreH2 : (retval <> 0)) (PreH3 : (xs_size_pre > 0)) (PreH4 : (xs_size_pre <= 1)) ,
  ((( &( "i" ) )) # Int  |-> 1)
  **  ((( &( "out_data" ) )) # Ptr  |-> retval)
  **  ((( &( "out_size" ) )) # Int  |-> (xs_size_pre - 1 ))
  **  ((( &( "xs_size" ) )) # Int  |-> xs_size_pre)
  **  ((( &( "xs" ) )) # Ptr  |-> xs_pre)
|--
  “ False ”
.

Definition p062_derivative_safety_wit_16 := 
forall (xs_size_pre: Z) (xs_pre: Z) (retval: Z) (PreH1 : (1 < xs_size_pre)) (PreH2 : ((xs_size_pre - 1 ) <= 0)) (PreH3 : (retval = 0)) (PreH4 : (xs_size_pre > 0)) (PreH5 : (xs_size_pre <= 1)) ,
  ((( &( "i" ) )) # Int  |-> 1)
  **  ((( &( "out_data" ) )) # Ptr  |-> retval)
  **  ((( &( "out_size" ) )) # Int  |-> (xs_size_pre - 1 ))
  **  ((( &( "xs_size" ) )) # Int  |-> xs_size_pre)
  **  ((( &( "xs" ) )) # Ptr  |-> xs_pre)
|--
  “ False ”
.

Definition p062_derivative_safety_wit_17 := 
forall (xs_size_pre: Z) (xs_pre: Z) (retval: Z) (PreH1 : (1 < xs_size_pre)) (PreH2 : (retval = 0)) (PreH3 : (xs_size_pre <= 0)) (PreH4 : (xs_size_pre <= 1)) ,
  ((( &( "i" ) )) # Int  |-> 1)
  **  ((( &( "out_data" ) )) # Ptr  |-> retval)
  **  ((( &( "out_size" ) )) # Int  |-> 0)
  **  ((( &( "xs_size" ) )) # Int  |-> xs_size_pre)
  **  ((( &( "xs" ) )) # Ptr  |-> xs_pre)
|--
  “ False ”
.

Definition p062_derivative_return_wit_1 := 
forall (xs_size_pre: Z) (retval: Z) (PreH1 : (1 >= xs_size_pre)) (PreH2 : (retval <> 0)) (PreH3 : (xs_size_pre <= 0)) (PreH4 : (xs_size_pre <= 1)) ,
  TT && emp 
|--
  TT && emp 
.

Definition p062_derivative_return_wit_2 := 
forall (xs_size_pre: Z) (retval: Z) (PreH1 : (1 >= xs_size_pre)) (PreH2 : (retval <> 0)) (PreH3 : (xs_size_pre > 0)) (PreH4 : (xs_size_pre <= 1)) ,
  TT && emp 
|--
  TT && emp 
.

Definition p062_derivative_return_wit_3 := 
forall (xs_size_pre: Z) (retval: Z) (PreH1 : (1 >= xs_size_pre)) (PreH2 : ((xs_size_pre - 1 ) <= 0)) (PreH3 : (retval = 0)) (PreH4 : (xs_size_pre > 0)) (PreH5 : (xs_size_pre <= 1)) ,
  TT && emp 
|--
  TT && emp 
.

Definition p062_derivative_return_wit_4 := 
forall (xs_size_pre: Z) (retval: Z) (PreH1 : (1 >= xs_size_pre)) (PreH2 : (retval = 0)) (PreH3 : (xs_size_pre <= 0)) (PreH4 : (xs_size_pre <= 1)) ,
  TT && emp 
|--
  TT && emp 
.

Definition p062_derivative_partial_solve_wit_1 := 
forall (xs_size_pre: Z) (PreH1 : (xs_size_pre > 0)) (PreH2 : (xs_size_pre <= 1)) ,
  TT && emp 
|--
  “ (xs_size_pre > 0) ” 
  &&  “ (xs_size_pre <= 1) ”
  &&  emp
.

Definition p062_derivative_partial_solve_wit_2 := 
forall (xs_size_pre: Z) (PreH1 : (xs_size_pre <= 0)) (PreH2 : (xs_size_pre <= 1)) ,
  TT && emp 
|--
  “ (xs_size_pre <= 0) ” 
  &&  “ (xs_size_pre <= 1) ”
  &&  emp
.

Definition p062_derivative_partial_solve_wit_3 := 
forall (xs_size_pre: Z) (retval: Z) (PreH1 : (1 >= xs_size_pre)) (PreH2 : (retval <> 0)) (PreH3 : (xs_size_pre <= 0)) (PreH4 : (xs_size_pre <= 1)) ,
  TT && emp 
|--
  “ (1 >= xs_size_pre) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (xs_size_pre <= 0) ” 
  &&  “ (xs_size_pre <= 1) ”
  &&  emp
.

Definition p062_derivative_partial_solve_wit_4 := 
forall (xs_size_pre: Z) (retval: Z) (PreH1 : (1 >= xs_size_pre)) (PreH2 : (retval <> 0)) (PreH3 : (xs_size_pre > 0)) (PreH4 : (xs_size_pre <= 1)) ,
  TT && emp 
|--
  “ (1 >= xs_size_pre) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (xs_size_pre > 0) ” 
  &&  “ (xs_size_pre <= 1) ”
  &&  emp
.

Definition p062_derivative_partial_solve_wit_5 := 
forall (xs_size_pre: Z) (retval: Z) (PreH1 : (1 >= xs_size_pre)) (PreH2 : ((xs_size_pre - 1 ) <= 0)) (PreH3 : (retval = 0)) (PreH4 : (xs_size_pre > 0)) (PreH5 : (xs_size_pre <= 1)) ,
  TT && emp 
|--
  “ (1 >= xs_size_pre) ” 
  &&  “ ((xs_size_pre - 1 ) <= 0) ” 
  &&  “ (retval = 0) ” 
  &&  “ (xs_size_pre > 0) ” 
  &&  “ (xs_size_pre <= 1) ”
  &&  emp
.

Definition p062_derivative_partial_solve_wit_6 := 
forall (xs_size_pre: Z) (retval: Z) (PreH1 : (1 >= xs_size_pre)) (PreH2 : (retval = 0)) (PreH3 : (xs_size_pre <= 0)) (PreH4 : (xs_size_pre <= 1)) ,
  TT && emp 
|--
  “ (1 >= xs_size_pre) ” 
  &&  “ (retval = 0) ” 
  &&  “ (xs_size_pre <= 0) ” 
  &&  “ (xs_size_pre <= 1) ”
  &&  emp
.

(*----- Function make_FloatArray -----*)

Module Type VC_Correct.


Axiom proof_of_p062_derivative_safety_wit_1 : p062_derivative_safety_wit_1.
Axiom proof_of_p062_derivative_safety_wit_2 : p062_derivative_safety_wit_2.
Axiom proof_of_p062_derivative_safety_wit_3 : p062_derivative_safety_wit_3.
Axiom proof_of_p062_derivative_safety_wit_4 : p062_derivative_safety_wit_4.
Axiom proof_of_p062_derivative_safety_wit_5 : p062_derivative_safety_wit_5.
Axiom proof_of_p062_derivative_safety_wit_6 : p062_derivative_safety_wit_6.
Axiom proof_of_p062_derivative_safety_wit_7 : p062_derivative_safety_wit_7.
Axiom proof_of_p062_derivative_safety_wit_8 : p062_derivative_safety_wit_8.
Axiom proof_of_p062_derivative_safety_wit_9 : p062_derivative_safety_wit_9.
Axiom proof_of_p062_derivative_safety_wit_10 : p062_derivative_safety_wit_10.
Axiom proof_of_p062_derivative_safety_wit_11 : p062_derivative_safety_wit_11.
Axiom proof_of_p062_derivative_safety_wit_12 : p062_derivative_safety_wit_12.
Axiom proof_of_p062_derivative_safety_wit_13 : p062_derivative_safety_wit_13.
Axiom proof_of_p062_derivative_safety_wit_14 : p062_derivative_safety_wit_14.
Axiom proof_of_p062_derivative_safety_wit_15 : p062_derivative_safety_wit_15.
Axiom proof_of_p062_derivative_safety_wit_16 : p062_derivative_safety_wit_16.
Axiom proof_of_p062_derivative_safety_wit_17 : p062_derivative_safety_wit_17.
Axiom proof_of_p062_derivative_return_wit_1 : p062_derivative_return_wit_1.
Axiom proof_of_p062_derivative_return_wit_2 : p062_derivative_return_wit_2.
Axiom proof_of_p062_derivative_return_wit_3 : p062_derivative_return_wit_3.
Axiom proof_of_p062_derivative_return_wit_4 : p062_derivative_return_wit_4.
Axiom proof_of_p062_derivative_partial_solve_wit_1 : p062_derivative_partial_solve_wit_1.
Axiom proof_of_p062_derivative_partial_solve_wit_2 : p062_derivative_partial_solve_wit_2.
Axiom proof_of_p062_derivative_partial_solve_wit_3 : p062_derivative_partial_solve_wit_3.
Axiom proof_of_p062_derivative_partial_solve_wit_4 : p062_derivative_partial_solve_wit_4.
Axiom proof_of_p062_derivative_partial_solve_wit_5 : p062_derivative_partial_solve_wit_5.
Axiom proof_of_p062_derivative_partial_solve_wit_6 : p062_derivative_partial_solve_wit_6.

End VC_Correct.
