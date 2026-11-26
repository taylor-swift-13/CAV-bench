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
forall (n_pre: Z) (PreH1 : (n_pre <= 10)) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p083_starts_one_ends_safety_wit_2 := 
forall (n_pre: Z) (PreH1 : (n_pre < 1)) (PreH2 : (n_pre <= 10)) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition p083_starts_one_ends_safety_wit_3 := 
forall (n_pre: Z) (PreH1 : (n_pre >= 1)) (PreH2 : (n_pre <= 10)) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p083_starts_one_ends_safety_wit_4 := 
forall (n_pre: Z) (PreH1 : (n_pre = 1)) (PreH2 : (n_pre >= 1)) (PreH3 : (n_pre <= 10)) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition p083_starts_one_ends_safety_wit_5 := 
forall (n_pre: Z) (PreH1 : (n_pre <> 1)) (PreH2 : (n_pre >= 1)) (PreH3 : (n_pre <= 10)) ,
  ((( &( "out" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (18 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 18) ”
.

Definition p083_starts_one_ends_safety_wit_6 := 
forall (n_pre: Z) (PreH1 : (n_pre <> 1)) (PreH2 : (n_pre >= 1)) (PreH3 : (n_pre <= 10)) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "out" ) )) # Int  |-> 18)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition p083_starts_one_ends_safety_wit_7 := 
forall (n_pre: Z) (out: Z) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 10)) (PreH4 : (2 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (i = 10)) (PreH7 : (out = 1800000000)) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Int  |-> out)
|--
  “ False ”
.

Definition p083_starts_one_ends_safety_wit_8 := 
forall (n_pre: Z) (out: Z) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 10)) (PreH4 : (2 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (i = 9)) (PreH7 : (out = 180000000)) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Int  |-> out)
|--
  “ ((out * 10 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out * 10 )) ”
.

Definition p083_starts_one_ends_safety_wit_9 := 
forall (n_pre: Z) (out: Z) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 10)) (PreH4 : (2 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (i = 9)) (PreH7 : (out = 180000000)) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Int  |-> out)
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p083_starts_one_ends_safety_wit_10 := 
forall (n_pre: Z) (out: Z) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 10)) (PreH4 : (2 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (i = 8)) (PreH7 : (out = 18000000)) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Int  |-> out)
|--
  “ ((out * 10 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out * 10 )) ”
.

Definition p083_starts_one_ends_safety_wit_11 := 
forall (n_pre: Z) (out: Z) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 10)) (PreH4 : (2 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (i = 8)) (PreH7 : (out = 18000000)) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Int  |-> out)
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p083_starts_one_ends_safety_wit_12 := 
forall (n_pre: Z) (out: Z) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 10)) (PreH4 : (2 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (i = 7)) (PreH7 : (out = 1800000)) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Int  |-> out)
|--
  “ ((out * 10 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out * 10 )) ”
.

Definition p083_starts_one_ends_safety_wit_13 := 
forall (n_pre: Z) (out: Z) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 10)) (PreH4 : (2 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (i = 7)) (PreH7 : (out = 1800000)) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Int  |-> out)
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p083_starts_one_ends_safety_wit_14 := 
forall (n_pre: Z) (out: Z) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 10)) (PreH4 : (2 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (i = 6)) (PreH7 : (out = 180000)) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Int  |-> out)
|--
  “ ((out * 10 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out * 10 )) ”
.

Definition p083_starts_one_ends_safety_wit_15 := 
forall (n_pre: Z) (out: Z) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 10)) (PreH4 : (2 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (i = 6)) (PreH7 : (out = 180000)) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Int  |-> out)
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p083_starts_one_ends_safety_wit_16 := 
forall (n_pre: Z) (out: Z) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 10)) (PreH4 : (2 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (i = 5)) (PreH7 : (out = 18000)) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Int  |-> out)
|--
  “ ((out * 10 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out * 10 )) ”
.

Definition p083_starts_one_ends_safety_wit_17 := 
forall (n_pre: Z) (out: Z) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 10)) (PreH4 : (2 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (i = 5)) (PreH7 : (out = 18000)) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Int  |-> out)
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p083_starts_one_ends_safety_wit_18 := 
forall (n_pre: Z) (out: Z) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 10)) (PreH4 : (2 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (i = 4)) (PreH7 : (out = 1800)) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Int  |-> out)
|--
  “ ((out * 10 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out * 10 )) ”
.

Definition p083_starts_one_ends_safety_wit_19 := 
forall (n_pre: Z) (out: Z) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 10)) (PreH4 : (2 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (i = 4)) (PreH7 : (out = 1800)) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Int  |-> out)
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p083_starts_one_ends_safety_wit_20 := 
forall (n_pre: Z) (out: Z) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 10)) (PreH4 : (2 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (i = 3)) (PreH7 : (out = 180)) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Int  |-> out)
|--
  “ ((out * 10 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out * 10 )) ”
.

Definition p083_starts_one_ends_safety_wit_21 := 
forall (n_pre: Z) (out: Z) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 10)) (PreH4 : (2 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (i = 3)) (PreH7 : (out = 180)) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Int  |-> out)
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p083_starts_one_ends_safety_wit_22 := 
forall (n_pre: Z) (out: Z) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 10)) (PreH4 : (2 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (i = 2)) (PreH7 : (out = 18)) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Int  |-> out)
|--
  “ ((out * 10 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out * 10 )) ”
.

Definition p083_starts_one_ends_safety_wit_23 := 
forall (n_pre: Z) (out: Z) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 10)) (PreH4 : (2 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (i = 2)) (PreH7 : (out = 18)) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Int  |-> out)
|--
  “ (10 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 10) ”
.

Definition p083_starts_one_ends_safety_wit_24 := 
forall (n_pre: Z) (out: Z) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 10)) (PreH4 : (2 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (i = 9)) (PreH7 : (out = 180000000)) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Int  |-> (out * 10 ))
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p083_starts_one_ends_safety_wit_25 := 
forall (n_pre: Z) (out: Z) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 10)) (PreH4 : (2 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (i = 8)) (PreH7 : (out = 18000000)) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Int  |-> (out * 10 ))
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p083_starts_one_ends_safety_wit_26 := 
forall (n_pre: Z) (out: Z) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 10)) (PreH4 : (2 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (i = 7)) (PreH7 : (out = 1800000)) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Int  |-> (out * 10 ))
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p083_starts_one_ends_safety_wit_27 := 
forall (n_pre: Z) (out: Z) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 10)) (PreH4 : (2 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (i = 6)) (PreH7 : (out = 180000)) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Int  |-> (out * 10 ))
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p083_starts_one_ends_safety_wit_28 := 
forall (n_pre: Z) (out: Z) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 10)) (PreH4 : (2 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (i = 5)) (PreH7 : (out = 18000)) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Int  |-> (out * 10 ))
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p083_starts_one_ends_safety_wit_29 := 
forall (n_pre: Z) (out: Z) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 10)) (PreH4 : (2 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (i = 4)) (PreH7 : (out = 1800)) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Int  |-> (out * 10 ))
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p083_starts_one_ends_safety_wit_30 := 
forall (n_pre: Z) (out: Z) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 10)) (PreH4 : (2 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (i = 3)) (PreH7 : (out = 180)) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Int  |-> (out * 10 ))
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p083_starts_one_ends_safety_wit_31 := 
forall (n_pre: Z) (out: Z) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 10)) (PreH4 : (2 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (i = 2)) (PreH7 : (out = 18)) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out" ) )) # Int  |-> (out * 10 ))
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition p083_starts_one_ends_entail_wit_1 := 
forall (n_pre: Z) (PreH1 : (n_pre <> 1)) (PreH2 : (n_pre >= 1)) (PreH3 : (n_pre <= 10)) ,
  TT && emp 
|--
  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= 10) ” 
  &&  “ (2 <= 2) ” 
  &&  “ (2 <= n_pre) ” 
  &&  “ (2 = 2) ” 
  &&  “ (18 = 18) ”
  &&  emp
.

Definition p083_starts_one_ends_entail_wit_2_1 := 
forall (n_pre: Z) (out: Z) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 10)) (PreH4 : (2 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (i = 9)) (PreH7 : (out = 180000000)) ,
  TT && emp 
|--
  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= 10) ” 
  &&  “ (2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n_pre) ” 
  &&  “ ((i + 1 ) = 10) ” 
  &&  “ ((out * 10 ) = 1800000000) ”
  &&  emp
.

Definition p083_starts_one_ends_entail_wit_2_2 := 
forall (n_pre: Z) (out: Z) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 10)) (PreH4 : (2 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (i = 8)) (PreH7 : (out = 18000000)) ,
  TT && emp 
|--
  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= 10) ” 
  &&  “ (2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n_pre) ” 
  &&  “ ((i + 1 ) = 9) ” 
  &&  “ ((out * 10 ) = 180000000) ”
  &&  emp
.

Definition p083_starts_one_ends_entail_wit_2_3 := 
forall (n_pre: Z) (out: Z) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 10)) (PreH4 : (2 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (i = 7)) (PreH7 : (out = 1800000)) ,
  TT && emp 
|--
  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= 10) ” 
  &&  “ (2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n_pre) ” 
  &&  “ ((i + 1 ) = 8) ” 
  &&  “ ((out * 10 ) = 18000000) ”
  &&  emp
.

Definition p083_starts_one_ends_entail_wit_2_4 := 
forall (n_pre: Z) (out: Z) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 10)) (PreH4 : (2 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (i = 6)) (PreH7 : (out = 180000)) ,
  TT && emp 
|--
  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= 10) ” 
  &&  “ (2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n_pre) ” 
  &&  “ ((i + 1 ) = 7) ” 
  &&  “ ((out * 10 ) = 1800000) ”
  &&  emp
.

Definition p083_starts_one_ends_entail_wit_2_5 := 
forall (n_pre: Z) (out: Z) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 10)) (PreH4 : (2 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (i = 5)) (PreH7 : (out = 18000)) ,
  TT && emp 
|--
  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= 10) ” 
  &&  “ (2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n_pre) ” 
  &&  “ ((i + 1 ) = 6) ” 
  &&  “ ((out * 10 ) = 180000) ”
  &&  emp
.

Definition p083_starts_one_ends_entail_wit_2_6 := 
forall (n_pre: Z) (out: Z) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 10)) (PreH4 : (2 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (i = 4)) (PreH7 : (out = 1800)) ,
  TT && emp 
|--
  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= 10) ” 
  &&  “ (2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n_pre) ” 
  &&  “ ((i + 1 ) = 5) ” 
  &&  “ ((out * 10 ) = 18000) ”
  &&  emp
.

Definition p083_starts_one_ends_entail_wit_2_7 := 
forall (n_pre: Z) (out: Z) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 10)) (PreH4 : (2 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (i = 3)) (PreH7 : (out = 180)) ,
  TT && emp 
|--
  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= 10) ” 
  &&  “ (2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n_pre) ” 
  &&  “ ((i + 1 ) = 4) ” 
  &&  “ ((out * 10 ) = 1800) ”
  &&  emp
.

Definition p083_starts_one_ends_entail_wit_2_8 := 
forall (n_pre: Z) (out: Z) (i: Z) (PreH1 : (i < n_pre)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 10)) (PreH4 : (2 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (i = 2)) (PreH7 : (out = 18)) ,
  TT && emp 
|--
  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= 10) ” 
  &&  “ (2 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n_pre) ” 
  &&  “ ((i + 1 ) = 3) ” 
  &&  “ ((out * 10 ) = 180) ”
  &&  emp
.

Definition p083_starts_one_ends_return_wit_1 := 
forall (n_pre: Z) (out: Z) (i: Z) (PreH1 : (i >= n_pre)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 10)) (PreH4 : (2 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (i = 10)) (PreH7 : (out = 1800000000)) ,
  TT && emp 
|--
  “ (n_pre = 10) ” 
  &&  “ (out = 1800000000) ”
  &&  emp
.

Definition p083_starts_one_ends_return_wit_2 := 
forall (n_pre: Z) (out: Z) (i: Z) (PreH1 : (i >= n_pre)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 10)) (PreH4 : (2 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (i = 9)) (PreH7 : (out = 180000000)) ,
  TT && emp 
|--
  “ (n_pre = 9) ” 
  &&  “ (out = 180000000) ”
  &&  emp
.

Definition p083_starts_one_ends_return_wit_3 := 
forall (n_pre: Z) (out: Z) (i: Z) (PreH1 : (i >= n_pre)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 10)) (PreH4 : (2 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (i = 8)) (PreH7 : (out = 18000000)) ,
  TT && emp 
|--
  “ (n_pre = 8) ” 
  &&  “ (out = 18000000) ”
  &&  emp
.

Definition p083_starts_one_ends_return_wit_4 := 
forall (n_pre: Z) (out: Z) (i: Z) (PreH1 : (i >= n_pre)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 10)) (PreH4 : (2 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (i = 7)) (PreH7 : (out = 1800000)) ,
  TT && emp 
|--
  “ (n_pre = 7) ” 
  &&  “ (out = 1800000) ”
  &&  emp
.

Definition p083_starts_one_ends_return_wit_5 := 
forall (n_pre: Z) (out: Z) (i: Z) (PreH1 : (i >= n_pre)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 10)) (PreH4 : (2 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (i = 6)) (PreH7 : (out = 180000)) ,
  TT && emp 
|--
  “ (n_pre = 6) ” 
  &&  “ (out = 180000) ”
  &&  emp
.

Definition p083_starts_one_ends_return_wit_6 := 
forall (n_pre: Z) (out: Z) (i: Z) (PreH1 : (i >= n_pre)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 10)) (PreH4 : (2 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (i = 5)) (PreH7 : (out = 18000)) ,
  TT && emp 
|--
  “ (n_pre = 5) ” 
  &&  “ (out = 18000) ”
  &&  emp
.

Definition p083_starts_one_ends_return_wit_7 := 
forall (n_pre: Z) (out: Z) (i: Z) (PreH1 : (i >= n_pre)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 10)) (PreH4 : (2 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (i = 4)) (PreH7 : (out = 1800)) ,
  TT && emp 
|--
  “ (n_pre = 4) ” 
  &&  “ (out = 1800) ”
  &&  emp
.

Definition p083_starts_one_ends_return_wit_8 := 
forall (n_pre: Z) (out: Z) (i: Z) (PreH1 : (i >= n_pre)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 10)) (PreH4 : (2 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (i = 3)) (PreH7 : (out = 180)) ,
  TT && emp 
|--
  “ (n_pre = 3) ” 
  &&  “ (out = 180) ”
  &&  emp
.

Definition p083_starts_one_ends_return_wit_9 := 
forall (n_pre: Z) (out: Z) (i: Z) (PreH1 : (i >= n_pre)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 10)) (PreH4 : (2 <= i)) (PreH5 : (i <= n_pre)) (PreH6 : (i = 2)) (PreH7 : (out = 18)) ,
  TT && emp 
|--
  “ (n_pre = 2) ” 
  &&  “ (out = 18) ”
  &&  emp
.

Definition p083_starts_one_ends_return_wit_10 := 
forall (n_pre: Z) (PreH1 : (n_pre = 1)) (PreH2 : (n_pre >= 1)) (PreH3 : (n_pre <= 10)) ,
  TT && emp 
|--
  “ (n_pre = 1) ” 
  &&  “ (1 = 1) ”
  &&  emp
.

Definition p083_starts_one_ends_return_wit_11 := 
forall (n_pre: Z) (PreH1 : (n_pre < 1)) (PreH2 : (n_pre <= 10)) ,
  TT && emp 
|--
  “ (n_pre <= 0) ” 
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
Axiom proof_of_p083_starts_one_ends_safety_wit_10 : p083_starts_one_ends_safety_wit_10.
Axiom proof_of_p083_starts_one_ends_safety_wit_11 : p083_starts_one_ends_safety_wit_11.
Axiom proof_of_p083_starts_one_ends_safety_wit_12 : p083_starts_one_ends_safety_wit_12.
Axiom proof_of_p083_starts_one_ends_safety_wit_13 : p083_starts_one_ends_safety_wit_13.
Axiom proof_of_p083_starts_one_ends_safety_wit_14 : p083_starts_one_ends_safety_wit_14.
Axiom proof_of_p083_starts_one_ends_safety_wit_15 : p083_starts_one_ends_safety_wit_15.
Axiom proof_of_p083_starts_one_ends_safety_wit_16 : p083_starts_one_ends_safety_wit_16.
Axiom proof_of_p083_starts_one_ends_safety_wit_17 : p083_starts_one_ends_safety_wit_17.
Axiom proof_of_p083_starts_one_ends_safety_wit_18 : p083_starts_one_ends_safety_wit_18.
Axiom proof_of_p083_starts_one_ends_safety_wit_19 : p083_starts_one_ends_safety_wit_19.
Axiom proof_of_p083_starts_one_ends_safety_wit_20 : p083_starts_one_ends_safety_wit_20.
Axiom proof_of_p083_starts_one_ends_safety_wit_21 : p083_starts_one_ends_safety_wit_21.
Axiom proof_of_p083_starts_one_ends_safety_wit_22 : p083_starts_one_ends_safety_wit_22.
Axiom proof_of_p083_starts_one_ends_safety_wit_23 : p083_starts_one_ends_safety_wit_23.
Axiom proof_of_p083_starts_one_ends_safety_wit_24 : p083_starts_one_ends_safety_wit_24.
Axiom proof_of_p083_starts_one_ends_safety_wit_25 : p083_starts_one_ends_safety_wit_25.
Axiom proof_of_p083_starts_one_ends_safety_wit_26 : p083_starts_one_ends_safety_wit_26.
Axiom proof_of_p083_starts_one_ends_safety_wit_27 : p083_starts_one_ends_safety_wit_27.
Axiom proof_of_p083_starts_one_ends_safety_wit_28 : p083_starts_one_ends_safety_wit_28.
Axiom proof_of_p083_starts_one_ends_safety_wit_29 : p083_starts_one_ends_safety_wit_29.
Axiom proof_of_p083_starts_one_ends_safety_wit_30 : p083_starts_one_ends_safety_wit_30.
Axiom proof_of_p083_starts_one_ends_safety_wit_31 : p083_starts_one_ends_safety_wit_31.
Axiom proof_of_p083_starts_one_ends_entail_wit_1 : p083_starts_one_ends_entail_wit_1.
Axiom proof_of_p083_starts_one_ends_entail_wit_2_1 : p083_starts_one_ends_entail_wit_2_1.
Axiom proof_of_p083_starts_one_ends_entail_wit_2_2 : p083_starts_one_ends_entail_wit_2_2.
Axiom proof_of_p083_starts_one_ends_entail_wit_2_3 : p083_starts_one_ends_entail_wit_2_3.
Axiom proof_of_p083_starts_one_ends_entail_wit_2_4 : p083_starts_one_ends_entail_wit_2_4.
Axiom proof_of_p083_starts_one_ends_entail_wit_2_5 : p083_starts_one_ends_entail_wit_2_5.
Axiom proof_of_p083_starts_one_ends_entail_wit_2_6 : p083_starts_one_ends_entail_wit_2_6.
Axiom proof_of_p083_starts_one_ends_entail_wit_2_7 : p083_starts_one_ends_entail_wit_2_7.
Axiom proof_of_p083_starts_one_ends_entail_wit_2_8 : p083_starts_one_ends_entail_wit_2_8.
Axiom proof_of_p083_starts_one_ends_return_wit_1 : p083_starts_one_ends_return_wit_1.
Axiom proof_of_p083_starts_one_ends_return_wit_2 : p083_starts_one_ends_return_wit_2.
Axiom proof_of_p083_starts_one_ends_return_wit_3 : p083_starts_one_ends_return_wit_3.
Axiom proof_of_p083_starts_one_ends_return_wit_4 : p083_starts_one_ends_return_wit_4.
Axiom proof_of_p083_starts_one_ends_return_wit_5 : p083_starts_one_ends_return_wit_5.
Axiom proof_of_p083_starts_one_ends_return_wit_6 : p083_starts_one_ends_return_wit_6.
Axiom proof_of_p083_starts_one_ends_return_wit_7 : p083_starts_one_ends_return_wit_7.
Axiom proof_of_p083_starts_one_ends_return_wit_8 : p083_starts_one_ends_return_wit_8.
Axiom proof_of_p083_starts_one_ends_return_wit_9 : p083_starts_one_ends_return_wit_9.
Axiom proof_of_p083_starts_one_ends_return_wit_10 : p083_starts_one_ends_return_wit_10.
Axiom proof_of_p083_starts_one_ends_return_wit_11 : p083_starts_one_ends_return_wit_11.

End VC_Correct.
