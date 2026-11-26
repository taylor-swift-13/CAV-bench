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
Require Import p129_minPath.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import int_ptr_array2_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import int_ptr_array2_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_proof.

(*----- Function minPath -----*)

Definition minPath_safety_wit_1 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (retval: Z) (retval_2: Z)  __default__List_Z (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (2 <= n_pre)) (PreH4 : (n_pre <= 100)) (PreH5 : (1 <= k_pre)) (PreH6 : (k_pre < INT_MAX)) (PreH7 : ((n_pre * n_pre ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n_pre)) (PreH9 : (problem_129_pre_z rows k_pre )) (PreH10 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH11 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH12 : (0 <= one_x)) (PreH13 : (one_x < n_pre)) (PreH14 : (0 <= one_y)) (PreH15 : (one_y < n_pre)) (PreH16 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) ,
  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_2 k_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "y" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Int  |->_)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  (IntPtrArray2.full grid_pre n_pre rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition minPath_safety_wit_2 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (retval: Z) (retval_2: Z)  __default__List_Z (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (2 <= n_pre)) (PreH4 : (n_pre <= 100)) (PreH5 : (1 <= k_pre)) (PreH6 : (k_pre < INT_MAX)) (PreH7 : ((n_pre * n_pre ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n_pre)) (PreH9 : (problem_129_pre_z rows k_pre )) (PreH10 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH11 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH12 : (0 <= one_x)) (PreH13 : (one_x < n_pre)) (PreH14 : (0 <= one_y)) (PreH15 : (one_y < n_pre)) (PreH16 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) ,
  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_2 k_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "y" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Int  |-> 0)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  (IntPtrArray2.full grid_pre n_pre rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition minPath_safety_wit_3 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (retval: Z) (retval_2: Z)  __default__List_Z (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (2 <= n_pre)) (PreH4 : (n_pre <= 100)) (PreH5 : (1 <= k_pre)) (PreH6 : (k_pre < INT_MAX)) (PreH7 : ((n_pre * n_pre ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n_pre)) (PreH9 : (problem_129_pre_z rows k_pre )) (PreH10 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH11 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH12 : (0 <= one_x)) (PreH13 : (one_x < n_pre)) (PreH14 : (0 <= one_y)) (PreH15 : (one_y < n_pre)) (PreH16 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_2 k_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "y" ) )) # Int  |-> 0)
  **  ((( &( "x" ) )) # Int  |-> 0)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  (IntPtrArray2.full grid_pre n_pre rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition minPath_safety_wit_4 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (data: Z) (y: Z) (x: Z) (i: Z)  __default__List_Z (PreH1 : (i < n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre <= 100)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre < INT_MAX)) (PreH8 : (0 <= x)) (PreH9 : (x < n_pre)) (PreH10 : (0 <= y)) (PreH11 : (y < n_pre)) (PreH12 : ((Zlength (rows)) = n_pre)) (PreH13 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH14 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  (IntPtrArray2.full grid_pre n_pre rows )
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (IntArray.undef_full data k_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition minPath_safety_wit_5 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (j: Z) (x: Z) (y: Z) (data: Z)  __default__List_Z (PreH1 : (0 <= i)) (PreH2 : (i < n_pre)) (PreH3 : (0 <= j)) (PreH4 : (j < (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH5 : (0 <= n_pre)) (PreH6 : (n_pre <= 100)) (PreH7 : (1 <= k_pre)) (PreH8 : (k_pre < INT_MAX)) (PreH9 : (0 <= x)) (PreH10 : (x < n_pre)) (PreH11 : (0 <= y)) (PreH12 : (y < n_pre)) (PreH13 : ((Zlength (rows)) = n_pre)) (PreH14 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH15 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH16 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre)) ,
  (IntArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  (IntPtrArray2.missing_i grid_pre n_pre i row_ptr rows )
  **  (((grid_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (IntArray.undef_full data k_pre )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_6 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (j: Z) (x: Z) (y: Z) (data: Z)  __default__List_Z (PreH1 : ((Znth j (Znth (i) (rows) ((@nil Z))) 0) = 1)) (PreH2 : (0 <= i)) (PreH3 : (i < n_pre)) (PreH4 : (0 <= j)) (PreH5 : (j < (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH6 : (0 <= n_pre)) (PreH7 : (n_pre <= 100)) (PreH8 : (1 <= k_pre)) (PreH9 : (k_pre < INT_MAX)) (PreH10 : (0 <= x)) (PreH11 : (x < n_pre)) (PreH12 : (0 <= y)) (PreH13 : (y < n_pre)) (PreH14 : ((Zlength (rows)) = n_pre)) (PreH15 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH16 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH17 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre)) ,
  (IntArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "x" ) )) # Int  |-> i)
  **  ((( &( "y" ) )) # Int  |-> j)
  **  (IntPtrArray2.missing_i grid_pre n_pre i row_ptr rows )
  **  (((grid_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (IntArray.undef_full data k_pre )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition minPath_safety_wit_7 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (j: Z) (x: Z) (y: Z) (data: Z)  __default__List_Z (PreH1 : ((Znth j (Znth (i) (rows) ((@nil Z))) 0) <> 1)) (PreH2 : (0 <= i)) (PreH3 : (i < n_pre)) (PreH4 : (0 <= j)) (PreH5 : (j < (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH6 : (0 <= n_pre)) (PreH7 : (n_pre <= 100)) (PreH8 : (1 <= k_pre)) (PreH9 : (k_pre < INT_MAX)) (PreH10 : (0 <= x)) (PreH11 : (x < n_pre)) (PreH12 : (0 <= y)) (PreH13 : (y < n_pre)) (PreH14 : ((Zlength (rows)) = n_pre)) (PreH15 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH16 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH17 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre)) ,
  (IntArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  (IntPtrArray2.missing_i grid_pre n_pre i row_ptr rows )
  **  (((grid_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (IntArray.undef_full data k_pre )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition minPath_safety_wit_8 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (i: Z) (x: Z) (y: Z) (data: Z)  __default__List_Z (PreH1 : (0 <= i)) (PreH2 : (i < n_pre)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 100)) (PreH5 : (1 <= k_pre)) (PreH6 : (k_pre < INT_MAX)) (PreH7 : (0 <= x)) (PreH8 : (x < n_pre)) (PreH9 : (0 <= y)) (PreH10 : (y < n_pre)) (PreH11 : ((Zlength (rows)) = n_pre)) (PreH12 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH13 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  (IntPtrArray2.full grid_pre n_pre rows )
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (IntArray.undef_full data k_pre )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition minPath_safety_wit_9 := 
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (x: Z) (y: Z) (data: Z)  __default__List_Z (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 100)) (PreH3 : (1 <= k_pre)) (PreH4 : (k_pre < INT_MAX)) (PreH5 : (0 <= x)) (PreH6 : (x < n_pre)) (PreH7 : (0 <= y)) (PreH8 : (y < n_pre)) (PreH9 : ((Zlength (rows)) = n_pre)) (PreH10 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH11 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  ((( &( "min" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  (IntPtrArray2.full grid_pre n_pre rows )
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (IntArray.undef_full data k_pre )
|--
  “ ((n_pre * n_pre ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n_pre * n_pre )) ”
) \/
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (x: Z) (y: Z) (data: Z)  __default__List_Z (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 100)) (PreH3 : (1 <= k_pre)) (PreH4 : (k_pre < INT_MAX)) (PreH5 : (0 <= x)) (PreH6 : (x < n_pre)) (PreH7 : (0 <= y)) (PreH8 : (y < n_pre)) (PreH9 : ((Zlength (rows)) = n_pre)) (PreH10 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH11 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  ((( &( "min" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  (IntPtrArray2.full grid_pre n_pre rows )
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (IntArray.undef_full data k_pre )
|--
  “ ((n_pre * n_pre ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n_pre * n_pre )) ”
).

Definition minPath_safety_wit_9_split_goal_1 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (x: Z) (y: Z) (data: Z)  __default__List_Z (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 100)) (PreH3 : (1 <= k_pre)) (PreH4 : (k_pre < INT_MAX)) (PreH5 : (0 <= x)) (PreH6 : (x < n_pre)) (PreH7 : (0 <= y)) (PreH8 : (y < n_pre)) (PreH9 : ((Zlength (rows)) = n_pre)) (PreH10 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH11 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  ((( &( "min" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  (IntPtrArray2.full grid_pre n_pre rows )
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (IntArray.undef_full data k_pre )
|--
  “ ((n_pre * n_pre ) <= INT_MAX) ”
.

Definition minPath_safety_wit_9_split_goal_2 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (x: Z) (y: Z) (data: Z)  __default__List_Z (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 100)) (PreH3 : (1 <= k_pre)) (PreH4 : (k_pre < INT_MAX)) (PreH5 : (0 <= x)) (PreH6 : (x < n_pre)) (PreH7 : (0 <= y)) (PreH8 : (y < n_pre)) (PreH9 : ((Zlength (rows)) = n_pre)) (PreH10 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH11 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  ((( &( "min" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  (IntPtrArray2.full grid_pre n_pre rows )
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (IntArray.undef_full data k_pre )
|--
  “ ((INT_MIN) <= (n_pre * n_pre )) ”
.

Definition minPath_safety_wit_10 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (x: Z) (y: Z) (data: Z)  __default__List_Z (PreH1 : (0 <= (n_pre * n_pre ))) (PreH2 : ((n_pre * n_pre ) = (n_pre * n_pre ))) (PreH3 : (y <= INT_MAX)) (PreH4 : (x <= INT_MAX)) (PreH5 : (k_pre <= INT_MAX)) (PreH6 : (y >= INT_MIN)) (PreH7 : (x >= INT_MIN)) (PreH8 : (k_pre >= INT_MIN)) (PreH9 : (0 <= n_pre)) (PreH10 : (n_pre <= 100)) (PreH11 : (1 <= k_pre)) (PreH12 : (k_pre < INT_MAX)) (PreH13 : (0 <= x)) (PreH14 : (x < n_pre)) (PreH15 : (0 <= y)) (PreH16 : (y < n_pre)) (PreH17 : ((Zlength (rows)) = n_pre)) (PreH18 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH19 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  ((( &( "min" ) )) # Int  |-> (n_pre * n_pre ))
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  (IntPtrArray2.full grid_pre n_pre rows )
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (IntArray.undef_full data k_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition minPath_safety_wit_11 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (0 <= min)) (PreH2 : (min = (n_pre * n_pre ))) (PreH3 : (0 <= x)) (PreH4 : ((x - 1 ) < n_pre)) (PreH5 : (0 <= y)) (PreH6 : (y < (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))))) (PreH7 : (0 <= n_pre)) (PreH8 : (n_pre <= 100)) (PreH9 : (1 <= k_pre)) (PreH10 : (k_pre < INT_MAX)) (PreH11 : ((Zlength (rows)) = n_pre)) (PreH12 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH13 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  (IntPtrArray2.missing_i grid_pre n_pre (x - 1 ) row_ptr rows )
  **  (((grid_pre + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
|--
  “ ((x - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (x - 1 )) ”
.

Definition minPath_safety_wit_12 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (0 <= min)) (PreH2 : (min = (n_pre * n_pre ))) (PreH3 : (0 <= x)) (PreH4 : ((x - 1 ) < n_pre)) (PreH5 : (0 <= y)) (PreH6 : (y < (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))))) (PreH7 : (0 <= n_pre)) (PreH8 : (n_pre <= 100)) (PreH9 : (1 <= k_pre)) (PreH10 : (k_pre < INT_MAX)) (PreH11 : ((Zlength (rows)) = n_pre)) (PreH12 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH13 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  (IntPtrArray2.missing_i grid_pre n_pre (x - 1 ) row_ptr rows )
  **  (((grid_pre + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_13 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) < min)) (PreH2 : (0 <= min)) (PreH3 : (min = (n_pre * n_pre ))) (PreH4 : (0 <= x)) (PreH5 : ((x - 1 ) < n_pre)) (PreH6 : (0 <= y)) (PreH7 : (y < (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))))) (PreH8 : (0 <= n_pre)) (PreH9 : (n_pre <= 100)) (PreH10 : (1 <= k_pre)) (PreH11 : (k_pre < INT_MAX)) (PreH12 : ((Zlength (rows)) = n_pre)) (PreH13 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH14 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  (IntPtrArray2.missing_i grid_pre n_pre (x - 1 ) row_ptr rows )
  **  (((grid_pre + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((x - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (x - 1 )) ”
.

Definition minPath_safety_wit_14 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) < min)) (PreH2 : (0 <= min)) (PreH3 : (min = (n_pre * n_pre ))) (PreH4 : (0 <= x)) (PreH5 : ((x - 1 ) < n_pre)) (PreH6 : (0 <= y)) (PreH7 : (y < (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))))) (PreH8 : (0 <= n_pre)) (PreH9 : (n_pre <= 100)) (PreH10 : (1 <= k_pre)) (PreH11 : (k_pre < INT_MAX)) (PreH12 : ((Zlength (rows)) = n_pre)) (PreH13 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH14 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  (IntPtrArray2.missing_i grid_pre n_pre (x - 1 ) row_ptr rows )
  **  (((grid_pre + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_15 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (x: Z) (y: Z) (data: Z)  __default__List_Z (PreH1 : (x <= 0)) (PreH2 : (0 <= (n_pre * n_pre ))) (PreH3 : ((n_pre * n_pre ) = (n_pre * n_pre ))) (PreH4 : (y <= INT_MAX)) (PreH5 : (x <= INT_MAX)) (PreH6 : (k_pre <= INT_MAX)) (PreH7 : (y >= INT_MIN)) (PreH8 : (x >= INT_MIN)) (PreH9 : (k_pre >= INT_MIN)) (PreH10 : (0 <= n_pre)) (PreH11 : (n_pre <= 100)) (PreH12 : (1 <= k_pre)) (PreH13 : (k_pre < INT_MAX)) (PreH14 : (0 <= x)) (PreH15 : (x < n_pre)) (PreH16 : (0 <= y)) (PreH17 : (y < n_pre)) (PreH18 : ((Zlength (rows)) = n_pre)) (PreH19 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH20 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  ((( &( "min" ) )) # Int  |-> (n_pre * n_pre ))
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  (IntPtrArray2.full grid_pre n_pre rows )
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (IntArray.undef_full data k_pre )
|--
  “ ((n_pre - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n_pre - 1 )) ”
.

Definition minPath_safety_wit_16 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) >= min)) (PreH2 : (0 <= min)) (PreH3 : (min = (n_pre * n_pre ))) (PreH4 : (0 <= x)) (PreH5 : ((x - 1 ) < n_pre)) (PreH6 : (0 <= y)) (PreH7 : (y < (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))))) (PreH8 : (0 <= n_pre)) (PreH9 : (n_pre <= 100)) (PreH10 : (1 <= k_pre)) (PreH11 : (k_pre < INT_MAX)) (PreH12 : ((Zlength (rows)) = n_pre)) (PreH13 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH14 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  (IntPtrArray2.missing_i grid_pre n_pre (x - 1 ) row_ptr rows )
  **  (((grid_pre + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((n_pre - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n_pre - 1 )) ”
.

Definition minPath_safety_wit_17 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) < min)) (PreH2 : (0 <= min)) (PreH3 : (min = (n_pre * n_pre ))) (PreH4 : (0 <= x)) (PreH5 : ((x - 1 ) < n_pre)) (PreH6 : (0 <= y)) (PreH7 : (y < (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))))) (PreH8 : (0 <= n_pre)) (PreH9 : (n_pre <= 100)) (PreH10 : (1 <= k_pre)) (PreH11 : (k_pre < INT_MAX)) (PreH12 : ((Zlength (rows)) = n_pre)) (PreH13 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH14 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  ((( &( "min" ) )) # Int  |-> (Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0))
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  (IntPtrArray2.missing_i grid_pre n_pre (x - 1 ) row_ptr rows )
  **  (((grid_pre + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((n_pre - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n_pre - 1 )) ”
.

Definition minPath_safety_wit_18 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) < min)) (PreH2 : (0 <= min)) (PreH3 : (min = (n_pre * n_pre ))) (PreH4 : (0 <= x)) (PreH5 : ((x - 1 ) < n_pre)) (PreH6 : (0 <= y)) (PreH7 : (y < (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))))) (PreH8 : (0 <= n_pre)) (PreH9 : (n_pre <= 100)) (PreH10 : (1 <= k_pre)) (PreH11 : (k_pre < INT_MAX)) (PreH12 : ((Zlength (rows)) = n_pre)) (PreH13 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH14 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  ((( &( "min" ) )) # Int  |-> (Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0))
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  (IntPtrArray2.missing_i grid_pre n_pre (x - 1 ) row_ptr rows )
  **  (((grid_pre + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_19 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) >= min)) (PreH2 : (0 <= min)) (PreH3 : (min = (n_pre * n_pre ))) (PreH4 : (0 <= x)) (PreH5 : ((x - 1 ) < n_pre)) (PreH6 : (0 <= y)) (PreH7 : (y < (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))))) (PreH8 : (0 <= n_pre)) (PreH9 : (n_pre <= 100)) (PreH10 : (1 <= k_pre)) (PreH11 : (k_pre < INT_MAX)) (PreH12 : ((Zlength (rows)) = n_pre)) (PreH13 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH14 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  (IntPtrArray2.missing_i grid_pre n_pre (x - 1 ) row_ptr rows )
  **  (((grid_pre + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_20 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (x: Z) (y: Z) (data: Z)  __default__List_Z (PreH1 : (x <= 0)) (PreH2 : (0 <= (n_pre * n_pre ))) (PreH3 : ((n_pre * n_pre ) = (n_pre * n_pre ))) (PreH4 : (y <= INT_MAX)) (PreH5 : (x <= INT_MAX)) (PreH6 : (k_pre <= INT_MAX)) (PreH7 : (y >= INT_MIN)) (PreH8 : (x >= INT_MIN)) (PreH9 : (k_pre >= INT_MIN)) (PreH10 : (0 <= n_pre)) (PreH11 : (n_pre <= 100)) (PreH12 : (1 <= k_pre)) (PreH13 : (k_pre < INT_MAX)) (PreH14 : (0 <= x)) (PreH15 : (x < n_pre)) (PreH16 : (0 <= y)) (PreH17 : (y < n_pre)) (PreH18 : ((Zlength (rows)) = n_pre)) (PreH19 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH20 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  ((( &( "min" ) )) # Int  |-> (n_pre * n_pre ))
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  (IntPtrArray2.full grid_pre n_pre rows )
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (IntArray.undef_full data k_pre )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_21 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (0 <= min)) (PreH2 : (min = (n_pre * n_pre ))) (PreH3 : (0 <= (x + 1 ))) (PreH4 : ((x + 1 ) < n_pre)) (PreH5 : (0 <= y)) (PreH6 : (y < (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))))) (PreH7 : (0 <= n_pre)) (PreH8 : (n_pre <= 100)) (PreH9 : (1 <= k_pre)) (PreH10 : (k_pre < INT_MAX)) (PreH11 : ((Zlength (rows)) = n_pre)) (PreH12 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH13 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  (IntPtrArray2.missing_i grid_pre n_pre (x + 1 ) row_ptr rows )
  **  (((grid_pre + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
|--
  “ ((x + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (x + 1 )) ”
.

Definition minPath_safety_wit_22 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (0 <= min)) (PreH2 : (min = (n_pre * n_pre ))) (PreH3 : (0 <= (x + 1 ))) (PreH4 : ((x + 1 ) < n_pre)) (PreH5 : (0 <= y)) (PreH6 : (y < (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))))) (PreH7 : (0 <= n_pre)) (PreH8 : (n_pre <= 100)) (PreH9 : (1 <= k_pre)) (PreH10 : (k_pre < INT_MAX)) (PreH11 : ((Zlength (rows)) = n_pre)) (PreH12 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH13 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  (IntPtrArray2.missing_i grid_pre n_pre (x + 1 ) row_ptr rows )
  **  (((grid_pre + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_23 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) < min)) (PreH2 : (0 <= min)) (PreH3 : (min = (n_pre * n_pre ))) (PreH4 : (0 <= (x + 1 ))) (PreH5 : ((x + 1 ) < n_pre)) (PreH6 : (0 <= y)) (PreH7 : (y < (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))))) (PreH8 : (0 <= n_pre)) (PreH9 : (n_pre <= 100)) (PreH10 : (1 <= k_pre)) (PreH11 : (k_pre < INT_MAX)) (PreH12 : ((Zlength (rows)) = n_pre)) (PreH13 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH14 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  (IntPtrArray2.missing_i grid_pre n_pre (x + 1 ) row_ptr rows )
  **  (((grid_pre + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((x + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (x + 1 )) ”
.

Definition minPath_safety_wit_24 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) < min)) (PreH2 : (0 <= min)) (PreH3 : (min = (n_pre * n_pre ))) (PreH4 : (0 <= (x + 1 ))) (PreH5 : ((x + 1 ) < n_pre)) (PreH6 : (0 <= y)) (PreH7 : (y < (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))))) (PreH8 : (0 <= n_pre)) (PreH9 : (n_pre <= 100)) (PreH10 : (1 <= k_pre)) (PreH11 : (k_pre < INT_MAX)) (PreH12 : ((Zlength (rows)) = n_pre)) (PreH13 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH14 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  (IntPtrArray2.missing_i grid_pre n_pre (x + 1 ) row_ptr rows )
  **  (((grid_pre + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_25 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) < min)) (PreH2 : (0 <= min)) (PreH3 : (min = (n_pre * n_pre ))) (PreH4 : (0 <= (x + 1 ))) (PreH5 : ((x + 1 ) < n_pre)) (PreH6 : (0 <= y)) (PreH7 : (y < (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))))) (PreH8 : (0 <= n_pre)) (PreH9 : (n_pre <= 100)) (PreH10 : (1 <= k_pre)) (PreH11 : (k_pre < INT_MAX)) (PreH12 : ((Zlength (rows)) = n_pre)) (PreH13 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH14 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  ((( &( "min" ) )) # Int  |-> (Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0))
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  (IntPtrArray2.missing_i grid_pre n_pre (x + 1 ) row_ptr rows )
  **  (((grid_pre + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition minPath_safety_wit_26 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) >= min)) (PreH2 : (0 <= min)) (PreH3 : (min = (n_pre * n_pre ))) (PreH4 : (0 <= (x + 1 ))) (PreH5 : ((x + 1 ) < n_pre)) (PreH6 : (0 <= y)) (PreH7 : (y < (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))))) (PreH8 : (0 <= n_pre)) (PreH9 : (n_pre <= 100)) (PreH10 : (1 <= k_pre)) (PreH11 : (k_pre < INT_MAX)) (PreH12 : ((Zlength (rows)) = n_pre)) (PreH13 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH14 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  (IntPtrArray2.missing_i grid_pre n_pre (x + 1 ) row_ptr rows )
  **  (((grid_pre + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition minPath_safety_wit_27 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (x >= (n_pre - 1 ))) (PreH2 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) < min)) (PreH3 : (0 <= min)) (PreH4 : (min = (n_pre * n_pre ))) (PreH5 : (0 <= x)) (PreH6 : ((x - 1 ) < n_pre)) (PreH7 : (0 <= y)) (PreH8 : (y < (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))))) (PreH9 : (0 <= n_pre)) (PreH10 : (n_pre <= 100)) (PreH11 : (1 <= k_pre)) (PreH12 : (k_pre < INT_MAX)) (PreH13 : ((Zlength (rows)) = n_pre)) (PreH14 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH15 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  ((( &( "min" ) )) # Int  |-> (Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0))
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  (IntPtrArray2.missing_i grid_pre n_pre (x - 1 ) row_ptr rows )
  **  (((grid_pre + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition minPath_safety_wit_28 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (x >= (n_pre - 1 ))) (PreH2 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) >= min)) (PreH3 : (0 <= min)) (PreH4 : (min = (n_pre * n_pre ))) (PreH5 : (0 <= x)) (PreH6 : ((x - 1 ) < n_pre)) (PreH7 : (0 <= y)) (PreH8 : (y < (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))))) (PreH9 : (0 <= n_pre)) (PreH10 : (n_pre <= 100)) (PreH11 : (1 <= k_pre)) (PreH12 : (k_pre < INT_MAX)) (PreH13 : ((Zlength (rows)) = n_pre)) (PreH14 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH15 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  (IntPtrArray2.missing_i grid_pre n_pre (x - 1 ) row_ptr rows )
  **  (((grid_pre + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition minPath_safety_wit_29 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (x: Z) (y: Z) (data: Z)  __default__List_Z (PreH1 : (x >= (n_pre - 1 ))) (PreH2 : (x <= 0)) (PreH3 : (0 <= (n_pre * n_pre ))) (PreH4 : ((n_pre * n_pre ) = (n_pre * n_pre ))) (PreH5 : (y <= INT_MAX)) (PreH6 : (x <= INT_MAX)) (PreH7 : (k_pre <= INT_MAX)) (PreH8 : (y >= INT_MIN)) (PreH9 : (x >= INT_MIN)) (PreH10 : (k_pre >= INT_MIN)) (PreH11 : (0 <= n_pre)) (PreH12 : (n_pre <= 100)) (PreH13 : (1 <= k_pre)) (PreH14 : (k_pre < INT_MAX)) (PreH15 : (0 <= x)) (PreH16 : (x < n_pre)) (PreH17 : (0 <= y)) (PreH18 : (y < n_pre)) (PreH19 : ((Zlength (rows)) = n_pre)) (PreH20 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH21 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  ((( &( "min" ) )) # Int  |-> (n_pre * n_pre ))
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  (IntPtrArray2.full grid_pre n_pre rows )
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (IntArray.undef_full data k_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition minPath_safety_wit_30 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (x: Z) (y: Z) (data: Z)  __default__List_Z (PreH1 : (y > 0)) (PreH2 : (x >= (n_pre - 1 ))) (PreH3 : (x <= 0)) (PreH4 : (0 <= (n_pre * n_pre ))) (PreH5 : ((n_pre * n_pre ) = (n_pre * n_pre ))) (PreH6 : (y <= INT_MAX)) (PreH7 : (x <= INT_MAX)) (PreH8 : (k_pre <= INT_MAX)) (PreH9 : (y >= INT_MIN)) (PreH10 : (x >= INT_MIN)) (PreH11 : (k_pre >= INT_MIN)) (PreH12 : (0 <= n_pre)) (PreH13 : (n_pre <= 100)) (PreH14 : (1 <= k_pre)) (PreH15 : (k_pre < INT_MAX)) (PreH16 : (0 <= x)) (PreH17 : (x < n_pre)) (PreH18 : (0 <= y)) (PreH19 : (y < n_pre)) (PreH20 : ((Zlength (rows)) = n_pre)) (PreH21 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH22 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  ((( &( "min" ) )) # Int  |-> (n_pre * n_pre ))
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  (IntPtrArray2.full grid_pre n_pre rows )
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (IntArray.undef_full data k_pre )
|--
  “ False ”
.

Definition minPath_safety_wit_31 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (0 <= min)) (PreH2 : (min = (n_pre * n_pre ))) (PreH3 : (0 <= x)) (PreH4 : (x < n_pre)) (PreH5 : (0 <= (y - 1 ))) (PreH6 : ((y - 1 ) < (Zlength ((Znth (x) (rows) ((@nil Z))))))) (PreH7 : (0 <= n_pre)) (PreH8 : (n_pre <= 100)) (PreH9 : (1 <= k_pre)) (PreH10 : (k_pre < INT_MAX)) (PreH11 : ((Zlength (rows)) = n_pre)) (PreH12 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH13 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
|--
  “ ((y - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (y - 1 )) ”
.

Definition minPath_safety_wit_32 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (0 <= min)) (PreH2 : (min = (n_pre * n_pre ))) (PreH3 : (0 <= x)) (PreH4 : (x < n_pre)) (PreH5 : (0 <= (y - 1 ))) (PreH6 : ((y - 1 ) < (Zlength ((Znth (x) (rows) ((@nil Z))))))) (PreH7 : (0 <= n_pre)) (PreH8 : (n_pre <= 100)) (PreH9 : (1 <= k_pre)) (PreH10 : (k_pre < INT_MAX)) (PreH11 : ((Zlength (rows)) = n_pre)) (PreH12 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH13 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_33 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH2 : (0 <= min)) (PreH3 : (min = (n_pre * n_pre ))) (PreH4 : (0 <= x)) (PreH5 : (x < n_pre)) (PreH6 : (0 <= (y - 1 ))) (PreH7 : ((y - 1 ) < (Zlength ((Znth (x) (rows) ((@nil Z))))))) (PreH8 : (0 <= n_pre)) (PreH9 : (n_pre <= 100)) (PreH10 : (1 <= k_pre)) (PreH11 : (k_pre < INT_MAX)) (PreH12 : ((Zlength (rows)) = n_pre)) (PreH13 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH14 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((y - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (y - 1 )) ”
.

Definition minPath_safety_wit_34 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH2 : (0 <= min)) (PreH3 : (min = (n_pre * n_pre ))) (PreH4 : (0 <= x)) (PreH5 : (x < n_pre)) (PreH6 : (0 <= (y - 1 ))) (PreH7 : ((y - 1 ) < (Zlength ((Znth (x) (rows) ((@nil Z))))))) (PreH8 : (0 <= n_pre)) (PreH9 : (n_pre <= 100)) (PreH10 : (1 <= k_pre)) (PreH11 : (k_pre < INT_MAX)) (PreH12 : ((Zlength (rows)) = n_pre)) (PreH13 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH14 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_35 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (x: Z) (y: Z) (data: Z)  __default__List_Z (PreH1 : (y <= 0)) (PreH2 : (x >= (n_pre - 1 ))) (PreH3 : (x <= 0)) (PreH4 : (0 <= (n_pre * n_pre ))) (PreH5 : ((n_pre * n_pre ) = (n_pre * n_pre ))) (PreH6 : (y <= INT_MAX)) (PreH7 : (x <= INT_MAX)) (PreH8 : (k_pre <= INT_MAX)) (PreH9 : (y >= INT_MIN)) (PreH10 : (x >= INT_MIN)) (PreH11 : (k_pre >= INT_MIN)) (PreH12 : (0 <= n_pre)) (PreH13 : (n_pre <= 100)) (PreH14 : (1 <= k_pre)) (PreH15 : (k_pre < INT_MAX)) (PreH16 : (0 <= x)) (PreH17 : (x < n_pre)) (PreH18 : (0 <= y)) (PreH19 : (y < n_pre)) (PreH20 : ((Zlength (rows)) = n_pre)) (PreH21 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH22 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  ((( &( "min" ) )) # Int  |-> (n_pre * n_pre ))
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  (IntPtrArray2.full grid_pre n_pre rows )
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (IntArray.undef_full data k_pre )
|--
  “ ((n_pre - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n_pre - 1 )) ”
.

Definition minPath_safety_wit_36 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (y <= 0)) (PreH2 : (x >= (n_pre - 1 ))) (PreH3 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) >= min)) (PreH4 : (0 <= min)) (PreH5 : (min = (n_pre * n_pre ))) (PreH6 : (0 <= x)) (PreH7 : ((x - 1 ) < n_pre)) (PreH8 : (0 <= y)) (PreH9 : (y < (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))))) (PreH10 : (0 <= n_pre)) (PreH11 : (n_pre <= 100)) (PreH12 : (1 <= k_pre)) (PreH13 : (k_pre < INT_MAX)) (PreH14 : ((Zlength (rows)) = n_pre)) (PreH15 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH16 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  (IntPtrArray2.missing_i grid_pre n_pre (x - 1 ) row_ptr rows )
  **  (((grid_pre + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((n_pre - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n_pre - 1 )) ”
.

Definition minPath_safety_wit_37 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (y <= 0)) (PreH2 : (x >= (n_pre - 1 ))) (PreH3 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) < min)) (PreH4 : (0 <= min)) (PreH5 : (min = (n_pre * n_pre ))) (PreH6 : (0 <= x)) (PreH7 : ((x - 1 ) < n_pre)) (PreH8 : (0 <= y)) (PreH9 : (y < (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))))) (PreH10 : (0 <= n_pre)) (PreH11 : (n_pre <= 100)) (PreH12 : (1 <= k_pre)) (PreH13 : (k_pre < INT_MAX)) (PreH14 : ((Zlength (rows)) = n_pre)) (PreH15 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH16 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  ((( &( "min" ) )) # Int  |-> (Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0))
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  (IntPtrArray2.missing_i grid_pre n_pre (x - 1 ) row_ptr rows )
  **  (((grid_pre + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((n_pre - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n_pre - 1 )) ”
.

Definition minPath_safety_wit_38 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (y <= 0)) (PreH2 : ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) >= min)) (PreH3 : (0 <= min)) (PreH4 : (min = (n_pre * n_pre ))) (PreH5 : (0 <= (x + 1 ))) (PreH6 : ((x + 1 ) < n_pre)) (PreH7 : (0 <= y)) (PreH8 : (y < (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))))) (PreH9 : (0 <= n_pre)) (PreH10 : (n_pre <= 100)) (PreH11 : (1 <= k_pre)) (PreH12 : (k_pre < INT_MAX)) (PreH13 : ((Zlength (rows)) = n_pre)) (PreH14 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH15 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  (IntPtrArray2.missing_i grid_pre n_pre (x + 1 ) row_ptr rows )
  **  (((grid_pre + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((n_pre - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n_pre - 1 )) ”
.

Definition minPath_safety_wit_39 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (y <= 0)) (PreH2 : ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) < min)) (PreH3 : (0 <= min)) (PreH4 : (min = (n_pre * n_pre ))) (PreH5 : (0 <= (x + 1 ))) (PreH6 : ((x + 1 ) < n_pre)) (PreH7 : (0 <= y)) (PreH8 : (y < (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))))) (PreH9 : (0 <= n_pre)) (PreH10 : (n_pre <= 100)) (PreH11 : (1 <= k_pre)) (PreH12 : (k_pre < INT_MAX)) (PreH13 : ((Zlength (rows)) = n_pre)) (PreH14 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH15 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  ((( &( "min" ) )) # Int  |-> (Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0))
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  (IntPtrArray2.missing_i grid_pre n_pre (x + 1 ) row_ptr rows )
  **  (((grid_pre + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((n_pre - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n_pre - 1 )) ”
.

Definition minPath_safety_wit_40 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) >= min)) (PreH2 : (0 <= min)) (PreH3 : (min = (n_pre * n_pre ))) (PreH4 : (0 <= x)) (PreH5 : (x < n_pre)) (PreH6 : (0 <= (y - 1 ))) (PreH7 : ((y - 1 ) < (Zlength ((Znth (x) (rows) ((@nil Z))))))) (PreH8 : (0 <= n_pre)) (PreH9 : (n_pre <= 100)) (PreH10 : (1 <= k_pre)) (PreH11 : (k_pre < INT_MAX)) (PreH12 : ((Zlength (rows)) = n_pre)) (PreH13 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH14 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((n_pre - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n_pre - 1 )) ”
.

Definition minPath_safety_wit_41 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH2 : (0 <= min)) (PreH3 : (min = (n_pre * n_pre ))) (PreH4 : (0 <= x)) (PreH5 : (x < n_pre)) (PreH6 : (0 <= (y - 1 ))) (PreH7 : ((y - 1 ) < (Zlength ((Znth (x) (rows) ((@nil Z))))))) (PreH8 : (0 <= n_pre)) (PreH9 : (n_pre <= 100)) (PreH10 : (1 <= k_pre)) (PreH11 : (k_pre < INT_MAX)) (PreH12 : ((Zlength (rows)) = n_pre)) (PreH13 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH14 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  ((( &( "min" ) )) # Int  |-> (Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0))
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((n_pre - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n_pre - 1 )) ”
.

Definition minPath_safety_wit_42 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH2 : (0 <= min)) (PreH3 : (min = (n_pre * n_pre ))) (PreH4 : (0 <= x)) (PreH5 : (x < n_pre)) (PreH6 : (0 <= (y - 1 ))) (PreH7 : ((y - 1 ) < (Zlength ((Znth (x) (rows) ((@nil Z))))))) (PreH8 : (0 <= n_pre)) (PreH9 : (n_pre <= 100)) (PreH10 : (1 <= k_pre)) (PreH11 : (k_pre < INT_MAX)) (PreH12 : ((Zlength (rows)) = n_pre)) (PreH13 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH14 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  ((( &( "min" ) )) # Int  |-> (Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0))
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_43 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) >= min)) (PreH2 : (0 <= min)) (PreH3 : (min = (n_pre * n_pre ))) (PreH4 : (0 <= x)) (PreH5 : (x < n_pre)) (PreH6 : (0 <= (y - 1 ))) (PreH7 : ((y - 1 ) < (Zlength ((Znth (x) (rows) ((@nil Z))))))) (PreH8 : (0 <= n_pre)) (PreH9 : (n_pre <= 100)) (PreH10 : (1 <= k_pre)) (PreH11 : (k_pre < INT_MAX)) (PreH12 : ((Zlength (rows)) = n_pre)) (PreH13 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH14 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_44 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (y <= 0)) (PreH2 : ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) < min)) (PreH3 : (0 <= min)) (PreH4 : (min = (n_pre * n_pre ))) (PreH5 : (0 <= (x + 1 ))) (PreH6 : ((x + 1 ) < n_pre)) (PreH7 : (0 <= y)) (PreH8 : (y < (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))))) (PreH9 : (0 <= n_pre)) (PreH10 : (n_pre <= 100)) (PreH11 : (1 <= k_pre)) (PreH12 : (k_pre < INT_MAX)) (PreH13 : ((Zlength (rows)) = n_pre)) (PreH14 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH15 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  ((( &( "min" ) )) # Int  |-> (Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0))
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  (IntPtrArray2.missing_i grid_pre n_pre (x + 1 ) row_ptr rows )
  **  (((grid_pre + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_45 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (y <= 0)) (PreH2 : ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) >= min)) (PreH3 : (0 <= min)) (PreH4 : (min = (n_pre * n_pre ))) (PreH5 : (0 <= (x + 1 ))) (PreH6 : ((x + 1 ) < n_pre)) (PreH7 : (0 <= y)) (PreH8 : (y < (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))))) (PreH9 : (0 <= n_pre)) (PreH10 : (n_pre <= 100)) (PreH11 : (1 <= k_pre)) (PreH12 : (k_pre < INT_MAX)) (PreH13 : ((Zlength (rows)) = n_pre)) (PreH14 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH15 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  (IntPtrArray2.missing_i grid_pre n_pre (x + 1 ) row_ptr rows )
  **  (((grid_pre + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_46 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (y <= 0)) (PreH2 : (x >= (n_pre - 1 ))) (PreH3 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) < min)) (PreH4 : (0 <= min)) (PreH5 : (min = (n_pre * n_pre ))) (PreH6 : (0 <= x)) (PreH7 : ((x - 1 ) < n_pre)) (PreH8 : (0 <= y)) (PreH9 : (y < (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))))) (PreH10 : (0 <= n_pre)) (PreH11 : (n_pre <= 100)) (PreH12 : (1 <= k_pre)) (PreH13 : (k_pre < INT_MAX)) (PreH14 : ((Zlength (rows)) = n_pre)) (PreH15 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH16 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  ((( &( "min" ) )) # Int  |-> (Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0))
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  (IntPtrArray2.missing_i grid_pre n_pre (x - 1 ) row_ptr rows )
  **  (((grid_pre + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_47 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (y <= 0)) (PreH2 : (x >= (n_pre - 1 ))) (PreH3 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) >= min)) (PreH4 : (0 <= min)) (PreH5 : (min = (n_pre * n_pre ))) (PreH6 : (0 <= x)) (PreH7 : ((x - 1 ) < n_pre)) (PreH8 : (0 <= y)) (PreH9 : (y < (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))))) (PreH10 : (0 <= n_pre)) (PreH11 : (n_pre <= 100)) (PreH12 : (1 <= k_pre)) (PreH13 : (k_pre < INT_MAX)) (PreH14 : ((Zlength (rows)) = n_pre)) (PreH15 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH16 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  (IntPtrArray2.missing_i grid_pre n_pre (x - 1 ) row_ptr rows )
  **  (((grid_pre + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_48 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (x: Z) (y: Z) (data: Z)  __default__List_Z (PreH1 : (y <= 0)) (PreH2 : (x >= (n_pre - 1 ))) (PreH3 : (x <= 0)) (PreH4 : (0 <= (n_pre * n_pre ))) (PreH5 : ((n_pre * n_pre ) = (n_pre * n_pre ))) (PreH6 : (y <= INT_MAX)) (PreH7 : (x <= INT_MAX)) (PreH8 : (k_pre <= INT_MAX)) (PreH9 : (y >= INT_MIN)) (PreH10 : (x >= INT_MIN)) (PreH11 : (k_pre >= INT_MIN)) (PreH12 : (0 <= n_pre)) (PreH13 : (n_pre <= 100)) (PreH14 : (1 <= k_pre)) (PreH15 : (k_pre < INT_MAX)) (PreH16 : (0 <= x)) (PreH17 : (x < n_pre)) (PreH18 : (0 <= y)) (PreH19 : (y < n_pre)) (PreH20 : ((Zlength (rows)) = n_pre)) (PreH21 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH22 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  ((( &( "min" ) )) # Int  |-> (n_pre * n_pre ))
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  (IntPtrArray2.full grid_pre n_pre rows )
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (IntArray.undef_full data k_pre )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_49 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (x: Z) (y: Z) (data: Z)  __default__List_Z (PreH1 : (y < (n_pre - 1 ))) (PreH2 : (y <= 0)) (PreH3 : (x >= (n_pre - 1 ))) (PreH4 : (x <= 0)) (PreH5 : (0 <= (n_pre * n_pre ))) (PreH6 : ((n_pre * n_pre ) = (n_pre * n_pre ))) (PreH7 : (y <= INT_MAX)) (PreH8 : (x <= INT_MAX)) (PreH9 : (k_pre <= INT_MAX)) (PreH10 : (y >= INT_MIN)) (PreH11 : (x >= INT_MIN)) (PreH12 : (k_pre >= INT_MIN)) (PreH13 : (0 <= n_pre)) (PreH14 : (n_pre <= 100)) (PreH15 : (1 <= k_pre)) (PreH16 : (k_pre < INT_MAX)) (PreH17 : (0 <= x)) (PreH18 : (x < n_pre)) (PreH19 : (0 <= y)) (PreH20 : (y < n_pre)) (PreH21 : ((Zlength (rows)) = n_pre)) (PreH22 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH23 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  ((( &( "min" ) )) # Int  |-> (n_pre * n_pre ))
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  (IntPtrArray2.full grid_pre n_pre rows )
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (IntArray.undef_full data k_pre )
|--
  “ False ”
.

Definition minPath_safety_wit_50 := 
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (0 <= min)) (PreH2 : (min = (n_pre * n_pre ))) (PreH3 : (0 <= x)) (PreH4 : (x < n_pre)) (PreH5 : (0 <= (y + 1 ))) (PreH6 : ((y + 1 ) < (Zlength ((Znth (x) (rows) ((@nil Z))))))) (PreH7 : (0 <= n_pre)) (PreH8 : (n_pre <= 100)) (PreH9 : (1 <= k_pre)) (PreH10 : (k_pre < INT_MAX)) (PreH11 : ((Zlength (rows)) = n_pre)) (PreH12 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH13 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
|--
  “ ((y + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (y + 1 )) ”
) \/
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (0 <= min)) (PreH2 : (min = (n_pre * n_pre ))) (PreH3 : (0 <= x)) (PreH4 : (x < n_pre)) (PreH5 : (0 <= (y + 1 ))) (PreH6 : ((y + 1 ) < (Zlength ((Znth (x) (rows) ((@nil Z))))))) (PreH7 : (0 <= n_pre)) (PreH8 : (n_pre <= 100)) (PreH9 : (1 <= k_pre)) (PreH10 : (k_pre < INT_MAX)) (PreH11 : ((Zlength (rows)) = n_pre)) (PreH12 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH13 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
|--
  “ ((y + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (y + 1 )) ”
).

Definition minPath_safety_wit_50_split_goal_1 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (0 <= min)) (PreH2 : (min = (n_pre * n_pre ))) (PreH3 : (0 <= x)) (PreH4 : (x < n_pre)) (PreH5 : (0 <= (y + 1 ))) (PreH6 : ((y + 1 ) < (Zlength ((Znth (x) (rows) ((@nil Z))))))) (PreH7 : (0 <= n_pre)) (PreH8 : (n_pre <= 100)) (PreH9 : (1 <= k_pre)) (PreH10 : (k_pre < INT_MAX)) (PreH11 : ((Zlength (rows)) = n_pre)) (PreH12 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH13 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
|--
  “ ((y + 1 ) <= INT_MAX) ”
.

Definition minPath_safety_wit_50_split_goal_2 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (0 <= min)) (PreH2 : (min = (n_pre * n_pre ))) (PreH3 : (0 <= x)) (PreH4 : (x < n_pre)) (PreH5 : (0 <= (y + 1 ))) (PreH6 : ((y + 1 ) < (Zlength ((Znth (x) (rows) ((@nil Z))))))) (PreH7 : (0 <= n_pre)) (PreH8 : (n_pre <= 100)) (PreH9 : (1 <= k_pre)) (PreH10 : (k_pre < INT_MAX)) (PreH11 : ((Zlength (rows)) = n_pre)) (PreH12 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH13 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
|--
  “ ((INT_MIN) <= (y + 1 )) ”
.

Definition minPath_safety_wit_51 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (0 <= min)) (PreH2 : (min = (n_pre * n_pre ))) (PreH3 : (0 <= x)) (PreH4 : (x < n_pre)) (PreH5 : (0 <= (y + 1 ))) (PreH6 : ((y + 1 ) < (Zlength ((Znth (x) (rows) ((@nil Z))))))) (PreH7 : (0 <= n_pre)) (PreH8 : (n_pre <= 100)) (PreH9 : (1 <= k_pre)) (PreH10 : (k_pre < INT_MAX)) (PreH11 : ((Zlength (rows)) = n_pre)) (PreH12 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH13 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_52 := 
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : ((Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH2 : (0 <= min)) (PreH3 : (min = (n_pre * n_pre ))) (PreH4 : (0 <= x)) (PreH5 : (x < n_pre)) (PreH6 : (0 <= (y + 1 ))) (PreH7 : ((y + 1 ) < (Zlength ((Znth (x) (rows) ((@nil Z))))))) (PreH8 : (0 <= n_pre)) (PreH9 : (n_pre <= 100)) (PreH10 : (1 <= k_pre)) (PreH11 : (k_pre < INT_MAX)) (PreH12 : ((Zlength (rows)) = n_pre)) (PreH13 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH14 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((y + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (y + 1 )) ”
) \/
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : ((Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH2 : (0 <= min)) (PreH3 : (min = (n_pre * n_pre ))) (PreH4 : (0 <= x)) (PreH5 : (x < n_pre)) (PreH6 : (0 <= (y + 1 ))) (PreH7 : ((y + 1 ) < (Zlength ((Znth (x) (rows) ((@nil Z))))))) (PreH8 : (0 <= n_pre)) (PreH9 : (n_pre <= 100)) (PreH10 : (1 <= k_pre)) (PreH11 : (k_pre < INT_MAX)) (PreH12 : ((Zlength (rows)) = n_pre)) (PreH13 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH14 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((y + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (y + 1 )) ”
).

Definition minPath_safety_wit_52_split_goal_1 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : ((Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH2 : (0 <= min)) (PreH3 : (min = (n_pre * n_pre ))) (PreH4 : (0 <= x)) (PreH5 : (x < n_pre)) (PreH6 : (0 <= (y + 1 ))) (PreH7 : ((y + 1 ) < (Zlength ((Znth (x) (rows) ((@nil Z))))))) (PreH8 : (0 <= n_pre)) (PreH9 : (n_pre <= 100)) (PreH10 : (1 <= k_pre)) (PreH11 : (k_pre < INT_MAX)) (PreH12 : ((Zlength (rows)) = n_pre)) (PreH13 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH14 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((y + 1 ) <= INT_MAX) ”
.

Definition minPath_safety_wit_52_split_goal_2 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : ((Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH2 : (0 <= min)) (PreH3 : (min = (n_pre * n_pre ))) (PreH4 : (0 <= x)) (PreH5 : (x < n_pre)) (PreH6 : (0 <= (y + 1 ))) (PreH7 : ((y + 1 ) < (Zlength ((Znth (x) (rows) ((@nil Z))))))) (PreH8 : (0 <= n_pre)) (PreH9 : (n_pre <= 100)) (PreH10 : (1 <= k_pre)) (PreH11 : (k_pre < INT_MAX)) (PreH12 : ((Zlength (rows)) = n_pre)) (PreH13 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH14 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((INT_MIN) <= (y + 1 )) ”
.

Definition minPath_safety_wit_53 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : ((Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH2 : (0 <= min)) (PreH3 : (min = (n_pre * n_pre ))) (PreH4 : (0 <= x)) (PreH5 : (x < n_pre)) (PreH6 : (0 <= (y + 1 ))) (PreH7 : ((y + 1 ) < (Zlength ((Znth (x) (rows) ((@nil Z))))))) (PreH8 : (0 <= n_pre)) (PreH9 : (n_pre <= 100)) (PreH10 : (1 <= k_pre)) (PreH11 : (k_pre < INT_MAX)) (PreH12 : ((Zlength (rows)) = n_pre)) (PreH13 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH14 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_54 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : ((Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH2 : (0 <= min)) (PreH3 : (min = (n_pre * n_pre ))) (PreH4 : (0 <= x)) (PreH5 : (x < n_pre)) (PreH6 : (0 <= (y + 1 ))) (PreH7 : ((y + 1 ) < (Zlength ((Znth (x) (rows) ((@nil Z))))))) (PreH8 : (0 <= n_pre)) (PreH9 : (n_pre <= 100)) (PreH10 : (1 <= k_pre)) (PreH11 : (k_pre < INT_MAX)) (PreH12 : ((Zlength (rows)) = n_pre)) (PreH13 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH14 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  ((( &( "t" ) )) # Int  |->_)
  **  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  ((( &( "min" ) )) # Int  |-> (Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0))
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition minPath_safety_wit_55 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : ((Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0) >= min)) (PreH2 : (0 <= min)) (PreH3 : (min = (n_pre * n_pre ))) (PreH4 : (0 <= x)) (PreH5 : (x < n_pre)) (PreH6 : (0 <= (y + 1 ))) (PreH7 : ((y + 1 ) < (Zlength ((Znth (x) (rows) ((@nil Z))))))) (PreH8 : (0 <= n_pre)) (PreH9 : (n_pre <= 100)) (PreH10 : (1 <= k_pre)) (PreH11 : (k_pre < INT_MAX)) (PreH12 : ((Zlength (rows)) = n_pre)) (PreH13 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH14 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  ((( &( "t" ) )) # Int  |->_)
  **  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition minPath_safety_wit_56 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (y >= (n_pre - 1 ))) (PreH2 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH3 : (0 <= min)) (PreH4 : (min = (n_pre * n_pre ))) (PreH5 : (0 <= x)) (PreH6 : (x < n_pre)) (PreH7 : (0 <= (y - 1 ))) (PreH8 : ((y - 1 ) < (Zlength ((Znth (x) (rows) ((@nil Z))))))) (PreH9 : (0 <= n_pre)) (PreH10 : (n_pre <= 100)) (PreH11 : (1 <= k_pre)) (PreH12 : (k_pre < INT_MAX)) (PreH13 : ((Zlength (rows)) = n_pre)) (PreH14 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH15 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  ((( &( "t" ) )) # Int  |->_)
  **  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  ((( &( "min" ) )) # Int  |-> (Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0))
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition minPath_safety_wit_57 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (y >= (n_pre - 1 ))) (PreH2 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) >= min)) (PreH3 : (0 <= min)) (PreH4 : (min = (n_pre * n_pre ))) (PreH5 : (0 <= x)) (PreH6 : (x < n_pre)) (PreH7 : (0 <= (y - 1 ))) (PreH8 : ((y - 1 ) < (Zlength ((Znth (x) (rows) ((@nil Z))))))) (PreH9 : (0 <= n_pre)) (PreH10 : (n_pre <= 100)) (PreH11 : (1 <= k_pre)) (PreH12 : (k_pre < INT_MAX)) (PreH13 : ((Zlength (rows)) = n_pre)) (PreH14 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH15 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  ((( &( "t" ) )) # Int  |->_)
  **  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition minPath_safety_wit_58 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (y >= (n_pre - 1 ))) (PreH2 : (y <= 0)) (PreH3 : ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) < min)) (PreH4 : (0 <= min)) (PreH5 : (min = (n_pre * n_pre ))) (PreH6 : (0 <= (x + 1 ))) (PreH7 : ((x + 1 ) < n_pre)) (PreH8 : (0 <= y)) (PreH9 : (y < (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))))) (PreH10 : (0 <= n_pre)) (PreH11 : (n_pre <= 100)) (PreH12 : (1 <= k_pre)) (PreH13 : (k_pre < INT_MAX)) (PreH14 : ((Zlength (rows)) = n_pre)) (PreH15 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH16 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  ((( &( "t" ) )) # Int  |->_)
  **  (IntArray.full row_ptr (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  ((( &( "min" ) )) # Int  |-> (Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0))
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  (IntPtrArray2.missing_i grid_pre n_pre (x + 1 ) row_ptr rows )
  **  (((grid_pre + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition minPath_safety_wit_59 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (y >= (n_pre - 1 ))) (PreH2 : (y <= 0)) (PreH3 : ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) >= min)) (PreH4 : (0 <= min)) (PreH5 : (min = (n_pre * n_pre ))) (PreH6 : (0 <= (x + 1 ))) (PreH7 : ((x + 1 ) < n_pre)) (PreH8 : (0 <= y)) (PreH9 : (y < (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))))) (PreH10 : (0 <= n_pre)) (PreH11 : (n_pre <= 100)) (PreH12 : (1 <= k_pre)) (PreH13 : (k_pre < INT_MAX)) (PreH14 : ((Zlength (rows)) = n_pre)) (PreH15 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH16 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  ((( &( "t" ) )) # Int  |->_)
  **  (IntArray.full row_ptr (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  (IntPtrArray2.missing_i grid_pre n_pre (x + 1 ) row_ptr rows )
  **  (((grid_pre + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition minPath_safety_wit_60 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (y >= (n_pre - 1 ))) (PreH2 : (y <= 0)) (PreH3 : (x >= (n_pre - 1 ))) (PreH4 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) < min)) (PreH5 : (0 <= min)) (PreH6 : (min = (n_pre * n_pre ))) (PreH7 : (0 <= x)) (PreH8 : ((x - 1 ) < n_pre)) (PreH9 : (0 <= y)) (PreH10 : (y < (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))))) (PreH11 : (0 <= n_pre)) (PreH12 : (n_pre <= 100)) (PreH13 : (1 <= k_pre)) (PreH14 : (k_pre < INT_MAX)) (PreH15 : ((Zlength (rows)) = n_pre)) (PreH16 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH17 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  ((( &( "t" ) )) # Int  |->_)
  **  (IntArray.full row_ptr (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  ((( &( "min" ) )) # Int  |-> (Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0))
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  (IntPtrArray2.missing_i grid_pre n_pre (x - 1 ) row_ptr rows )
  **  (((grid_pre + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition minPath_safety_wit_61 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (y >= (n_pre - 1 ))) (PreH2 : (y <= 0)) (PreH3 : (x >= (n_pre - 1 ))) (PreH4 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) >= min)) (PreH5 : (0 <= min)) (PreH6 : (min = (n_pre * n_pre ))) (PreH7 : (0 <= x)) (PreH8 : ((x - 1 ) < n_pre)) (PreH9 : (0 <= y)) (PreH10 : (y < (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))))) (PreH11 : (0 <= n_pre)) (PreH12 : (n_pre <= 100)) (PreH13 : (1 <= k_pre)) (PreH14 : (k_pre < INT_MAX)) (PreH15 : ((Zlength (rows)) = n_pre)) (PreH16 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH17 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  ((( &( "t" ) )) # Int  |->_)
  **  (IntArray.full row_ptr (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  (IntPtrArray2.missing_i grid_pre n_pre (x - 1 ) row_ptr rows )
  **  (((grid_pre + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition minPath_safety_wit_62 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (x: Z) (y: Z) (data: Z)  __default__List_Z (PreH1 : (y >= (n_pre - 1 ))) (PreH2 : (y <= 0)) (PreH3 : (x >= (n_pre - 1 ))) (PreH4 : (x <= 0)) (PreH5 : (0 <= (n_pre * n_pre ))) (PreH6 : ((n_pre * n_pre ) = (n_pre * n_pre ))) (PreH7 : (y <= INT_MAX)) (PreH8 : (x <= INT_MAX)) (PreH9 : (k_pre <= INT_MAX)) (PreH10 : (y >= INT_MIN)) (PreH11 : (x >= INT_MIN)) (PreH12 : (k_pre >= INT_MIN)) (PreH13 : (0 <= n_pre)) (PreH14 : (n_pre <= 100)) (PreH15 : (1 <= k_pre)) (PreH16 : (k_pre < INT_MAX)) (PreH17 : (0 <= x)) (PreH18 : (x < n_pre)) (PreH19 : (0 <= y)) (PreH20 : (y < n_pre)) (PreH21 : ((Zlength (rows)) = n_pre)) (PreH22 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH23 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  ((( &( "t" ) )) # Int  |->_)
  **  ((( &( "min" ) )) # Int  |-> (n_pre * n_pre ))
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  (IntPtrArray2.full grid_pre n_pre rows )
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (IntArray.undef_full data k_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition minPath_safety_wit_63 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (data: Z) (min: Z) (output_l: (@list Z)) (y: Z) (x: Z) (out: Z) (t: Z)  __default__List_Z (PreH1 : (t < k_pre)) (PreH2 : (0 <= t)) (PreH3 : (t <= k_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre <= 100)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (0 <= x)) (PreH10 : (x < n_pre)) (PreH11 : (0 <= y)) (PreH12 : (y < n_pre)) (PreH13 : ((Zlength (rows)) = n_pre)) (PreH14 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH15 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH16 : (output_prefix_129 k_pre min t output_l )) ,
  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (IntArray.seg data 0 t (sublist (0) (t) (output_l)) )
  **  (IntArray.undef_seg data t k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
|--
  “ ((t <> (INT_MIN)) \/ (2 <> (-1))) ” 
  &&  “ (2 <> 0) ”
.

Definition minPath_safety_wit_64 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (data: Z) (min: Z) (output_l: (@list Z)) (y: Z) (x: Z) (out: Z) (t: Z)  __default__List_Z (PreH1 : (t < k_pre)) (PreH2 : (0 <= t)) (PreH3 : (t <= k_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre <= 100)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (0 <= x)) (PreH10 : (x < n_pre)) (PreH11 : (0 <= y)) (PreH12 : (y < n_pre)) (PreH13 : ((Zlength (rows)) = n_pre)) (PreH14 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH15 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH16 : (output_prefix_129 k_pre min t output_l )) ,
  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (IntArray.seg data 0 t (sublist (0) (t) (output_l)) )
  **  (IntArray.undef_seg data t k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition minPath_safety_wit_65 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (data: Z) (min: Z) (output_l: (@list Z)) (y: Z) (x: Z) (out: Z) (t: Z)  __default__List_Z (PreH1 : (t < k_pre)) (PreH2 : (0 <= t)) (PreH3 : (t <= k_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre <= 100)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (0 <= x)) (PreH10 : (x < n_pre)) (PreH11 : (0 <= y)) (PreH12 : (y < n_pre)) (PreH13 : ((Zlength (rows)) = n_pre)) (PreH14 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH15 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH16 : (output_prefix_129 k_pre min t output_l )) ,
  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (IntArray.seg data 0 t (sublist (0) (t) (output_l)) )
  **  (IntArray.undef_seg data t k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition minPath_safety_wit_66 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (data: Z) (min: Z) (output_l: (@list Z)) (y: Z) (x: Z) (out: Z) (t: Z)  __default__List_Z (PreH1 : ((t % ( 2 ) ) = 0)) (PreH2 : (t < k_pre)) (PreH3 : (0 <= t)) (PreH4 : (t <= k_pre)) (PreH5 : (0 <= n_pre)) (PreH6 : (n_pre <= 100)) (PreH7 : (1 <= k_pre)) (PreH8 : (k_pre < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (0 <= x)) (PreH11 : (x < n_pre)) (PreH12 : (0 <= y)) (PreH13 : (y < n_pre)) (PreH14 : ((Zlength (rows)) = n_pre)) (PreH15 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH16 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH17 : (output_prefix_129 k_pre min t output_l )) ,
  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (IntArray.seg data 0 t (sublist (0) (t) (output_l)) )
  **  (IntArray.undef_seg data t k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_67 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (data: Z) (min: Z) (output_l: (@list Z)) (y: Z) (x: Z) (out: Z) (t: Z)  __default__List_Z (PreH1 : ((t % ( 2 ) ) = 0)) (PreH2 : (t < k_pre)) (PreH3 : (0 <= t)) (PreH4 : (t <= k_pre)) (PreH5 : (0 <= n_pre)) (PreH6 : (n_pre <= 100)) (PreH7 : (1 <= k_pre)) (PreH8 : (k_pre < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (0 <= x)) (PreH11 : (x < n_pre)) (PreH12 : (0 <= y)) (PreH13 : (y < n_pre)) (PreH14 : ((Zlength (rows)) = n_pre)) (PreH15 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH16 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH17 : (output_prefix_129 k_pre min t output_l )) ,
  (IntArray.seg data 0 (t + 1 ) (app ((sublist (0) (t) (output_l))) ((cons (1) ((@nil Z))))) )
  **  (IntArray.undef_seg data (t + 1 ) k_pre )
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (IntPtrArray2.full grid_pre n_pre rows )
|--
  “ ((t + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (t + 1 )) ”
.

Definition minPath_safety_wit_68 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (data: Z) (min: Z) (output_l: (@list Z)) (y: Z) (x: Z) (out: Z) (t: Z)  __default__List_Z (PreH1 : ((t % ( 2 ) ) <> 0)) (PreH2 : (t < k_pre)) (PreH3 : (0 <= t)) (PreH4 : (t <= k_pre)) (PreH5 : (0 <= n_pre)) (PreH6 : (n_pre <= 100)) (PreH7 : (1 <= k_pre)) (PreH8 : (k_pre < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (0 <= x)) (PreH11 : (x < n_pre)) (PreH12 : (0 <= y)) (PreH13 : (y < n_pre)) (PreH14 : ((Zlength (rows)) = n_pre)) (PreH15 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH16 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH17 : (output_prefix_129 k_pre min t output_l )) ,
  (IntArray.seg data 0 (t + 1 ) (app ((sublist (0) (t) (output_l))) ((cons (min) ((@nil Z))))) )
  **  (IntArray.undef_seg data (t + 1 ) k_pre )
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (IntPtrArray2.full grid_pre n_pre rows )
|--
  “ ((t + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (t + 1 )) ”
.

Definition minPath_entail_wit_1 := 
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (retval_2: Z) (retval: Z)  __default__List_Z (PreH1 : (retval <> 0)) (PreH2 : (retval_2 <> 0)) (PreH3 : (2 <= n_pre)) (PreH4 : (n_pre <= 100)) (PreH5 : (1 <= k_pre)) (PreH6 : (k_pre < INT_MAX)) (PreH7 : ((n_pre * n_pre ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n_pre)) (PreH9 : (problem_129_pre_z rows k_pre )) (PreH10 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH11 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH12 : (0 <= one_x)) (PreH13 : (one_x < n_pre)) (PreH14 : (0 <= one_y)) (PreH15 : (one_y < n_pre)) (PreH16 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) ,
  (IntArray.undef_full retval k_pre )
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval_2)
  **  (IntPtrArray2.full grid_pre n_pre rows )
|--
  “ (0 <= 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
  &&  (IntPtrArray2.full grid_pre n_pre rows )
  **  (IntArray.undef_full retval k_pre )
) \/
(
forall (k_pre: Z) (n_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (retval_2: Z) (retval: Z)  __default__List_Z (PreH1 : (k_pre <= INT_MAX)) (PreH2 : (k_pre >= INT_MIN)) (PreH3 : (retval <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (2 <= n_pre)) (PreH6 : (n_pre <= 100)) (PreH7 : (1 <= k_pre)) (PreH8 : (k_pre < INT_MAX)) (PreH9 : ((n_pre * n_pre ) < INT_MAX)) (PreH10 : ((Zlength (rows)) = n_pre)) (PreH11 : (problem_129_pre_z rows k_pre )) (PreH12 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH13 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH14 : (0 <= one_x)) (PreH15 : (one_x < n_pre)) (PreH16 : (0 <= one_y)) (PreH17 : (one_y < n_pre)) (PreH18 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) ,
  (IntArray.undef_full retval k_pre )
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval_2)
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
  &&  (IntArray.undef_full retval k_pre )
).

Definition minPath_entail_wit_1_split_goal_1 := 
forall (k_pre: Z) (n_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (retval_2: Z) (retval: Z)  __default__List_Z (PreH1 : (k_pre <= INT_MAX)) (PreH2 : (k_pre >= INT_MIN)) (PreH3 : (retval <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (2 <= n_pre)) (PreH6 : (n_pre <= 100)) (PreH7 : (1 <= k_pre)) (PreH8 : (k_pre < INT_MAX)) (PreH9 : ((n_pre * n_pre ) < INT_MAX)) (PreH10 : ((Zlength (rows)) = n_pre)) (PreH11 : (problem_129_pre_z rows k_pre )) (PreH12 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH13 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH14 : (0 <= one_x)) (PreH15 : (one_x < n_pre)) (PreH16 : (0 <= one_y)) (PreH17 : (one_y < n_pre)) (PreH18 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) ,
  (IntArray.undef_full retval k_pre )
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval_2)
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
.

Definition minPath_entail_wit_1_split_goal_spatial := 
forall (k_pre: Z) (n_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (retval_2: Z) (retval: Z)  __default__List_Z (PreH1 : (k_pre <= INT_MAX)) (PreH2 : (k_pre >= INT_MIN)) (PreH3 : (retval <> 0)) (PreH4 : (retval_2 <> 0)) (PreH5 : (2 <= n_pre)) (PreH6 : (n_pre <= 100)) (PreH7 : (1 <= k_pre)) (PreH8 : (k_pre < INT_MAX)) (PreH9 : ((n_pre * n_pre ) < INT_MAX)) (PreH10 : ((Zlength (rows)) = n_pre)) (PreH11 : (problem_129_pre_z rows k_pre )) (PreH12 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH13 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH14 : (0 <= one_x)) (PreH15 : (one_x < n_pre)) (PreH16 : (0 <= one_y)) (PreH17 : (one_y < n_pre)) (PreH18 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) ,
  (IntArray.undef_full retval k_pre )
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval)
  **  ((&((retval_2)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval_2)
|--
  (IntArray.undef_full retval k_pre )
.

Definition minPath_entail_wit_2 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (data: Z) (y: Z) (x: Z) (i: Z)  __default__List_Z (PreH1 : (i < n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre <= 100)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre < INT_MAX)) (PreH8 : (0 <= x)) (PreH9 : (x < n_pre)) (PreH10 : (0 <= y)) (PreH11 : (y < n_pre)) (PreH12 : ((Zlength (rows)) = n_pre)) (PreH13 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH14 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntPtrArray2.full grid_pre n_pre rows )
  **  (IntArray.undef_full data k_pre )
|--
  “ (0 <= 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
  &&  (IntPtrArray2.full grid_pre n_pre rows )
  **  (IntArray.undef_full data k_pre )
.

Definition minPath_entail_wit_3 := 
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (data: Z) (y: Z) (x: Z) (i: Z) (j: Z)  __default__List_Z (PreH1 : (j < n_pre)) (PreH2 : (0 <= j)) (PreH3 : (j <= n_pre)) (PreH4 : (0 <= i)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= n_pre)) (PreH7 : (n_pre <= 100)) (PreH8 : (1 <= k_pre)) (PreH9 : (k_pre < INT_MAX)) (PreH10 : (0 <= x)) (PreH11 : (x < n_pre)) (PreH12 : (0 <= y)) (PreH13 : (y < n_pre)) (PreH14 : ((Zlength (rows)) = n_pre)) (PreH15 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH16 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntPtrArray2.full grid_pre n_pre rows )
  **  (IntArray.undef_full data k_pre )
|--
  EX (row_ptr: Z) ,
  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < (Zlength ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ” 
  &&  “ ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre) ”
  &&  (IntPtrArray2.missing_i grid_pre n_pre i row_ptr rows )
  **  (((grid_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (IntArray.undef_full data k_pre )
) \/
(
forall (k_pre: Z) (n_pre: Z) (rows: (@list (@list Z))) (data: Z) (y: Z) (x: Z) (i: Z) (j: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (j < n_pre)) (PreH2 : (0 <= j)) (PreH3 : (j <= n_pre)) (PreH4 : (0 <= i)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= n_pre)) (PreH7 : (n_pre <= 100)) (PreH8 : (1 <= k_pre)) (PreH9 : (k_pre < INT_MAX)) (PreH10 : (0 <= x)) (PreH11 : (x < n_pre)) (PreH12 : (0 <= y)) (PreH13 : (y < n_pre)) (PreH14 : ((Zlength (rows)) = n_pre)) (PreH15 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH16 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (IntArray.undef_full data k_pre )
|--
  “ ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ” 
  &&  “ (j < (Zlength ((Znth (i) (rows) ((@nil Z)))))) ”
  &&  (IntArray.full row_ptr_2 (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (IntArray.undef_full data k_pre )
).

Definition minPath_entail_wit_3_split_goal_1 := 
forall (k_pre: Z) (n_pre: Z) (rows: (@list (@list Z))) (data: Z) (y: Z) (x: Z) (i: Z) (j: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (j < n_pre)) (PreH2 : (0 <= j)) (PreH3 : (j <= n_pre)) (PreH4 : (0 <= i)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= n_pre)) (PreH7 : (n_pre <= 100)) (PreH8 : (1 <= k_pre)) (PreH9 : (k_pre < INT_MAX)) (PreH10 : (0 <= x)) (PreH11 : (x < n_pre)) (PreH12 : (0 <= y)) (PreH13 : (y < n_pre)) (PreH14 : ((Zlength (rows)) = n_pre)) (PreH15 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH16 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (IntArray.undef_full data k_pre )
|--
  “ ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre) ”
.

Definition minPath_entail_wit_3_split_goal_2 := 
forall (k_pre: Z) (n_pre: Z) (rows: (@list (@list Z))) (data: Z) (y: Z) (x: Z) (i: Z) (j: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (j < n_pre)) (PreH2 : (0 <= j)) (PreH3 : (j <= n_pre)) (PreH4 : (0 <= i)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= n_pre)) (PreH7 : (n_pre <= 100)) (PreH8 : (1 <= k_pre)) (PreH9 : (k_pre < INT_MAX)) (PreH10 : (0 <= x)) (PreH11 : (x < n_pre)) (PreH12 : (0 <= y)) (PreH13 : (y < n_pre)) (PreH14 : ((Zlength (rows)) = n_pre)) (PreH15 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH16 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (IntArray.undef_full data k_pre )
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
.

Definition minPath_entail_wit_3_split_goal_3 := 
forall (k_pre: Z) (n_pre: Z) (rows: (@list (@list Z))) (data: Z) (y: Z) (x: Z) (i: Z) (j: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (j < n_pre)) (PreH2 : (0 <= j)) (PreH3 : (j <= n_pre)) (PreH4 : (0 <= i)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= n_pre)) (PreH7 : (n_pre <= 100)) (PreH8 : (1 <= k_pre)) (PreH9 : (k_pre < INT_MAX)) (PreH10 : (0 <= x)) (PreH11 : (x < n_pre)) (PreH12 : (0 <= y)) (PreH13 : (y < n_pre)) (PreH14 : ((Zlength (rows)) = n_pre)) (PreH15 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH16 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (IntArray.undef_full data k_pre )
|--
  “ (j < (Zlength ((Znth (i) (rows) ((@nil Z)))))) ”
.

Definition minPath_entail_wit_3_split_goal_spatial := 
forall (k_pre: Z) (n_pre: Z) (rows: (@list (@list Z))) (data: Z) (y: Z) (x: Z) (i: Z) (j: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (j < n_pre)) (PreH2 : (0 <= j)) (PreH3 : (j <= n_pre)) (PreH4 : (0 <= i)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= n_pre)) (PreH7 : (n_pre <= 100)) (PreH8 : (1 <= k_pre)) (PreH9 : (k_pre < INT_MAX)) (PreH10 : (0 <= x)) (PreH11 : (x < n_pre)) (PreH12 : (0 <= y)) (PreH13 : (y < n_pre)) (PreH14 : ((Zlength (rows)) = n_pre)) (PreH15 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH16 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (IntArray.undef_full data k_pre )
|--
  (IntArray.full row_ptr_2 (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (IntArray.undef_full data k_pre )
.

Definition minPath_entail_wit_4_1 := 
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (j: Z) (x: Z) (y: Z) (data: Z)  __default__List_Z (PreH1 : ((Znth j (Znth (i) (rows) ((@nil Z))) 0) = 1)) (PreH2 : (0 <= i)) (PreH3 : (i < n_pre)) (PreH4 : (0 <= j)) (PreH5 : (j < (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH6 : (0 <= n_pre)) (PreH7 : (n_pre <= 100)) (PreH8 : (1 <= k_pre)) (PreH9 : (k_pre < INT_MAX)) (PreH10 : (0 <= x)) (PreH11 : (x < n_pre)) (PreH12 : (0 <= y)) (PreH13 : (y < n_pre)) (PreH14 : ((Zlength (rows)) = n_pre)) (PreH15 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH16 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH17 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre)) ,
  (IntArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid_pre n_pre i row_ptr rows )
  **  (((grid_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.undef_full data k_pre )
|--
  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= n_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < n_pre) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
  &&  (IntPtrArray2.full grid_pre n_pre rows )
  **  (IntArray.undef_full data k_pre )
) \/
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (j: Z) (x: Z) (y: Z) (data: Z)  __default__List_Z (PreH1 : ((Znth j (Znth (i) (rows) ((@nil Z))) 0) = 1)) (PreH2 : (0 <= i)) (PreH3 : (i < n_pre)) (PreH4 : (0 <= j)) (PreH5 : (j < (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH6 : (0 <= n_pre)) (PreH7 : (n_pre <= 100)) (PreH8 : (1 <= k_pre)) (PreH9 : (k_pre < INT_MAX)) (PreH10 : (0 <= x)) (PreH11 : (x < n_pre)) (PreH12 : (0 <= y)) (PreH13 : (y < n_pre)) (PreH14 : ((Zlength (rows)) = n_pre)) (PreH15 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH16 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH17 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre)) ,
  (IntArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid_pre n_pre i row_ptr rows )
  **  (((grid_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.undef_full data k_pre )
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
  &&  (IntPtrArray2.full grid_pre n_pre rows )
  **  (IntArray.undef_full data k_pre )
).

Definition minPath_entail_wit_4_1_split_goal_1 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (j: Z) (x: Z) (y: Z) (data: Z)  __default__List_Z (PreH1 : ((Znth j (Znth (i) (rows) ((@nil Z))) 0) = 1)) (PreH2 : (0 <= i)) (PreH3 : (i < n_pre)) (PreH4 : (0 <= j)) (PreH5 : (j < (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH6 : (0 <= n_pre)) (PreH7 : (n_pre <= 100)) (PreH8 : (1 <= k_pre)) (PreH9 : (k_pre < INT_MAX)) (PreH10 : (0 <= x)) (PreH11 : (x < n_pre)) (PreH12 : (0 <= y)) (PreH13 : (y < n_pre)) (PreH14 : ((Zlength (rows)) = n_pre)) (PreH15 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH16 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH17 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre)) ,
  (IntArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid_pre n_pre i row_ptr rows )
  **  (((grid_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.undef_full data k_pre )
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
.

Definition minPath_entail_wit_4_1_split_goal_spatial := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (j: Z) (x: Z) (y: Z) (data: Z)  __default__List_Z (PreH1 : ((Znth j (Znth (i) (rows) ((@nil Z))) 0) = 1)) (PreH2 : (0 <= i)) (PreH3 : (i < n_pre)) (PreH4 : (0 <= j)) (PreH5 : (j < (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH6 : (0 <= n_pre)) (PreH7 : (n_pre <= 100)) (PreH8 : (1 <= k_pre)) (PreH9 : (k_pre < INT_MAX)) (PreH10 : (0 <= x)) (PreH11 : (x < n_pre)) (PreH12 : (0 <= y)) (PreH13 : (y < n_pre)) (PreH14 : ((Zlength (rows)) = n_pre)) (PreH15 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH16 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH17 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre)) ,
  (IntArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid_pre n_pre i row_ptr rows )
  **  (((grid_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.undef_full data k_pre )
|--
  (IntPtrArray2.full grid_pre n_pre rows )
  **  (IntArray.undef_full data k_pre )
.

Definition minPath_entail_wit_4_2 := 
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (j: Z) (x: Z) (y: Z) (data: Z)  __default__List_Z (PreH1 : ((Znth j (Znth (i) (rows) ((@nil Z))) 0) <> 1)) (PreH2 : (0 <= i)) (PreH3 : (i < n_pre)) (PreH4 : (0 <= j)) (PreH5 : (j < (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH6 : (0 <= n_pre)) (PreH7 : (n_pre <= 100)) (PreH8 : (1 <= k_pre)) (PreH9 : (k_pre < INT_MAX)) (PreH10 : (0 <= x)) (PreH11 : (x < n_pre)) (PreH12 : (0 <= y)) (PreH13 : (y < n_pre)) (PreH14 : ((Zlength (rows)) = n_pre)) (PreH15 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH16 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH17 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre)) ,
  (IntArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid_pre n_pre i row_ptr rows )
  **  (((grid_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.undef_full data k_pre )
|--
  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= n_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
  &&  (IntPtrArray2.full grid_pre n_pre rows )
  **  (IntArray.undef_full data k_pre )
) \/
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (j: Z) (x: Z) (y: Z) (data: Z)  __default__List_Z (PreH1 : ((Znth j (Znth (i) (rows) ((@nil Z))) 0) <> 1)) (PreH2 : (0 <= i)) (PreH3 : (i < n_pre)) (PreH4 : (0 <= j)) (PreH5 : (j < (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH6 : (0 <= n_pre)) (PreH7 : (n_pre <= 100)) (PreH8 : (1 <= k_pre)) (PreH9 : (k_pre < INT_MAX)) (PreH10 : (0 <= x)) (PreH11 : (x < n_pre)) (PreH12 : (0 <= y)) (PreH13 : (y < n_pre)) (PreH14 : ((Zlength (rows)) = n_pre)) (PreH15 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH16 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH17 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre)) ,
  (IntArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid_pre n_pre i row_ptr rows )
  **  (((grid_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.undef_full data k_pre )
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
  &&  (IntPtrArray2.full grid_pre n_pre rows )
  **  (IntArray.undef_full data k_pre )
).

Definition minPath_entail_wit_4_2_split_goal_1 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (j: Z) (x: Z) (y: Z) (data: Z)  __default__List_Z (PreH1 : ((Znth j (Znth (i) (rows) ((@nil Z))) 0) <> 1)) (PreH2 : (0 <= i)) (PreH3 : (i < n_pre)) (PreH4 : (0 <= j)) (PreH5 : (j < (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH6 : (0 <= n_pre)) (PreH7 : (n_pre <= 100)) (PreH8 : (1 <= k_pre)) (PreH9 : (k_pre < INT_MAX)) (PreH10 : (0 <= x)) (PreH11 : (x < n_pre)) (PreH12 : (0 <= y)) (PreH13 : (y < n_pre)) (PreH14 : ((Zlength (rows)) = n_pre)) (PreH15 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH16 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH17 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre)) ,
  (IntArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid_pre n_pre i row_ptr rows )
  **  (((grid_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.undef_full data k_pre )
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
.

Definition minPath_entail_wit_4_2_split_goal_spatial := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (j: Z) (x: Z) (y: Z) (data: Z)  __default__List_Z (PreH1 : ((Znth j (Znth (i) (rows) ((@nil Z))) 0) <> 1)) (PreH2 : (0 <= i)) (PreH3 : (i < n_pre)) (PreH4 : (0 <= j)) (PreH5 : (j < (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH6 : (0 <= n_pre)) (PreH7 : (n_pre <= 100)) (PreH8 : (1 <= k_pre)) (PreH9 : (k_pre < INT_MAX)) (PreH10 : (0 <= x)) (PreH11 : (x < n_pre)) (PreH12 : (0 <= y)) (PreH13 : (y < n_pre)) (PreH14 : ((Zlength (rows)) = n_pre)) (PreH15 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH16 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH17 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre)) ,
  (IntArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid_pre n_pre i row_ptr rows )
  **  (((grid_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.undef_full data k_pre )
|--
  (IntPtrArray2.full grid_pre n_pre rows )
  **  (IntArray.undef_full data k_pre )
.

Definition minPath_entail_wit_5 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (data: Z) (y: Z) (x: Z) (i: Z) (j: Z)  __default__List_Z (PreH1 : (j >= n_pre)) (PreH2 : (0 <= j)) (PreH3 : (j <= n_pre)) (PreH4 : (0 <= i)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= n_pre)) (PreH7 : (n_pre <= 100)) (PreH8 : (1 <= k_pre)) (PreH9 : (k_pre < INT_MAX)) (PreH10 : (0 <= x)) (PreH11 : (x < n_pre)) (PreH12 : (0 <= y)) (PreH13 : (y < n_pre)) (PreH14 : ((Zlength (rows)) = n_pre)) (PreH15 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH16 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntPtrArray2.full grid_pre n_pre rows )
  **  (IntArray.undef_full data k_pre )
|--
  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
  &&  (IntPtrArray2.full grid_pre n_pre rows )
  **  (IntArray.undef_full data k_pre )
.

Definition minPath_entail_wit_6 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (i: Z) (x: Z) (y: Z) (data: Z)  __default__List_Z (PreH1 : (0 <= i)) (PreH2 : (i < n_pre)) (PreH3 : (0 <= n_pre)) (PreH4 : (n_pre <= 100)) (PreH5 : (1 <= k_pre)) (PreH6 : (k_pre < INT_MAX)) (PreH7 : (0 <= x)) (PreH8 : (x < n_pre)) (PreH9 : (0 <= y)) (PreH10 : (y < n_pre)) (PreH11 : ((Zlength (rows)) = n_pre)) (PreH12 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH13 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntPtrArray2.full grid_pre n_pre rows )
  **  (IntArray.undef_full data k_pre )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
  &&  (IntPtrArray2.full grid_pre n_pre rows )
  **  (IntArray.undef_full data k_pre )
.

Definition minPath_entail_wit_7 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (data: Z) (y: Z) (x: Z) (i: Z)  __default__List_Z (PreH1 : (i >= n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre <= 100)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre < INT_MAX)) (PreH8 : (0 <= x)) (PreH9 : (x < n_pre)) (PreH10 : (0 <= y)) (PreH11 : (y < n_pre)) (PreH12 : ((Zlength (rows)) = n_pre)) (PreH13 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH14 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntPtrArray2.full grid_pre n_pre rows )
  **  (IntArray.undef_full data k_pre )
|--
  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
  &&  (IntPtrArray2.full grid_pre n_pre rows )
  **  (IntArray.undef_full data k_pre )
.

Definition minPath_entail_wit_8 := 
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (x: Z) (y: Z) (data: Z)  __default__List_Z (PreH1 : (0 <= n_pre)) (PreH2 : (n_pre <= 100)) (PreH3 : (1 <= k_pre)) (PreH4 : (k_pre < INT_MAX)) (PreH5 : (0 <= x)) (PreH6 : (x < n_pre)) (PreH7 : (0 <= y)) (PreH8 : (y < n_pre)) (PreH9 : ((Zlength (rows)) = n_pre)) (PreH10 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH11 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  ((( &( "min" ) )) # Int  |-> (n_pre * n_pre ))
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  (IntPtrArray2.full grid_pre n_pre rows )
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (IntArray.undef_full data k_pre )
|--
  “ (0 <= (n_pre * n_pre )) ” 
  &&  “ ((n_pre * n_pre ) = (n_pre * n_pre )) ” 
  &&  “ (y <= INT_MAX) ” 
  &&  “ (x <= INT_MAX) ” 
  &&  “ (k_pre <= INT_MAX) ” 
  &&  “ (y >= INT_MIN) ” 
  &&  “ (x >= INT_MIN) ” 
  &&  “ (k_pre >= INT_MIN) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
  &&  ((( &( "min" ) )) # Int  |-> (n_pre * n_pre ))
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  (IntPtrArray2.full grid_pre n_pre rows )
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (IntArray.undef_full data k_pre )
) \/
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (x: Z) (y: Z) (data: Z)  __default__List_Z (PreH1 : (y <= INT_MAX)) (PreH2 : (x <= INT_MAX)) (PreH3 : (k_pre <= INT_MAX)) (PreH4 : (n_pre <= INT_MAX)) (PreH5 : ((n_pre * n_pre ) <= INT_MAX)) (PreH6 : (y >= INT_MIN)) (PreH7 : (x >= INT_MIN)) (PreH8 : (k_pre >= INT_MIN)) (PreH9 : (n_pre >= INT_MIN)) (PreH10 : ((n_pre * n_pre ) >= INT_MIN)) (PreH11 : (0 <= n_pre)) (PreH12 : (n_pre <= 100)) (PreH13 : (1 <= k_pre)) (PreH14 : (k_pre < INT_MAX)) (PreH15 : (0 <= x)) (PreH16 : (x < n_pre)) (PreH17 : (0 <= y)) (PreH18 : (y < n_pre)) (PreH19 : ((Zlength (rows)) = n_pre)) (PreH20 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH21 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  ((( &( "min" ) )) # Int  |-> (n_pre * n_pre ))
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  (IntPtrArray2.full grid_pre n_pre rows )
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (IntArray.undef_full data k_pre )
|--
  “ (0 <= (n_pre * n_pre )) ”
  &&  ((( &( "min" ) )) # Int  |-> (n_pre * n_pre ))
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  (IntPtrArray2.full grid_pre n_pre rows )
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (IntArray.undef_full data k_pre )
).

Definition minPath_entail_wit_8_split_goal_1 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (x: Z) (y: Z) (data: Z)  __default__List_Z (PreH1 : (y <= INT_MAX)) (PreH2 : (x <= INT_MAX)) (PreH3 : (k_pre <= INT_MAX)) (PreH4 : (n_pre <= INT_MAX)) (PreH5 : ((n_pre * n_pre ) <= INT_MAX)) (PreH6 : (y >= INT_MIN)) (PreH7 : (x >= INT_MIN)) (PreH8 : (k_pre >= INT_MIN)) (PreH9 : (n_pre >= INT_MIN)) (PreH10 : ((n_pre * n_pre ) >= INT_MIN)) (PreH11 : (0 <= n_pre)) (PreH12 : (n_pre <= 100)) (PreH13 : (1 <= k_pre)) (PreH14 : (k_pre < INT_MAX)) (PreH15 : (0 <= x)) (PreH16 : (x < n_pre)) (PreH17 : (0 <= y)) (PreH18 : (y < n_pre)) (PreH19 : ((Zlength (rows)) = n_pre)) (PreH20 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH21 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  ((( &( "min" ) )) # Int  |-> (n_pre * n_pre ))
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  (IntPtrArray2.full grid_pre n_pre rows )
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (IntArray.undef_full data k_pre )
|--
  “ (0 <= (n_pre * n_pre )) ”
.

Definition minPath_entail_wit_8_split_goal_spatial := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (x: Z) (y: Z) (data: Z)  __default__List_Z (PreH1 : (y <= INT_MAX)) (PreH2 : (x <= INT_MAX)) (PreH3 : (k_pre <= INT_MAX)) (PreH4 : (n_pre <= INT_MAX)) (PreH5 : ((n_pre * n_pre ) <= INT_MAX)) (PreH6 : (y >= INT_MIN)) (PreH7 : (x >= INT_MIN)) (PreH8 : (k_pre >= INT_MIN)) (PreH9 : (n_pre >= INT_MIN)) (PreH10 : ((n_pre * n_pre ) >= INT_MIN)) (PreH11 : (0 <= n_pre)) (PreH12 : (n_pre <= 100)) (PreH13 : (1 <= k_pre)) (PreH14 : (k_pre < INT_MAX)) (PreH15 : (0 <= x)) (PreH16 : (x < n_pre)) (PreH17 : (0 <= y)) (PreH18 : (y < n_pre)) (PreH19 : ((Zlength (rows)) = n_pre)) (PreH20 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH21 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  ((( &( "min" ) )) # Int  |-> (n_pre * n_pre ))
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  (IntPtrArray2.full grid_pre n_pre rows )
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (IntArray.undef_full data k_pre )
|--
  ((( &( "min" ) )) # Int  |-> (n_pre * n_pre ))
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  (IntPtrArray2.full grid_pre n_pre rows )
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (IntArray.undef_full data k_pre )
.

Definition minPath_entail_wit_9 := 
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (x: Z) (y: Z) (data: Z)  __default__List_Z (PreH1 : (x > 0)) (PreH2 : (0 <= (n_pre * n_pre ))) (PreH3 : ((n_pre * n_pre ) = (n_pre * n_pre ))) (PreH4 : (y <= INT_MAX)) (PreH5 : (x <= INT_MAX)) (PreH6 : (k_pre <= INT_MAX)) (PreH7 : (y >= INT_MIN)) (PreH8 : (x >= INT_MIN)) (PreH9 : (k_pre >= INT_MIN)) (PreH10 : (0 <= n_pre)) (PreH11 : (n_pre <= 100)) (PreH12 : (1 <= k_pre)) (PreH13 : (k_pre < INT_MAX)) (PreH14 : (0 <= x)) (PreH15 : (x < n_pre)) (PreH16 : (0 <= y)) (PreH17 : (y < n_pre)) (PreH18 : ((Zlength (rows)) = n_pre)) (PreH19 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH20 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntPtrArray2.full grid_pre n_pre rows )
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (IntArray.undef_full data k_pre )
|--
  EX (row_ptr: Z) ,
  “ (0 <= (n_pre * n_pre )) ” 
  &&  “ ((n_pre * n_pre ) = (n_pre * n_pre )) ” 
  &&  “ (0 <= x) ” 
  &&  “ ((x - 1 ) < n_pre) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z)))))) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
  &&  (IntPtrArray2.missing_i grid_pre n_pre (x - 1 ) row_ptr rows )
  **  (((grid_pre + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
) \/
(
forall (k_pre: Z) (n_pre: Z) (rows: (@list (@list Z))) (x: Z) (y: Z) (data: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (x > 0)) (PreH2 : (0 <= (n_pre * n_pre ))) (PreH3 : (y <= INT_MAX)) (PreH4 : (x <= INT_MAX)) (PreH5 : (k_pre <= INT_MAX)) (PreH6 : (y >= INT_MIN)) (PreH7 : (x >= INT_MIN)) (PreH8 : (k_pre >= INT_MIN)) (PreH9 : (0 <= n_pre)) (PreH10 : (n_pre <= 100)) (PreH11 : (1 <= k_pre)) (PreH12 : (k_pre < INT_MAX)) (PreH13 : (0 <= x)) (PreH14 : (x < n_pre)) (PreH15 : (0 <= y)) (PreH16 : (y < n_pre)) (PreH17 : ((Zlength (rows)) = n_pre)) (PreH18 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH19 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth (x - 1 ) rows __default__List_Z))) (Znth (x - 1 ) rows __default__List_Z) )
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (IntArray.undef_full data k_pre )
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ” 
  &&  “ (y < (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z)))))) ”
  &&  (IntArray.full row_ptr_2 (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
).

Definition minPath_entail_wit_9_split_goal_1 := 
forall (k_pre: Z) (n_pre: Z) (rows: (@list (@list Z))) (x: Z) (y: Z) (data: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (x > 0)) (PreH2 : (0 <= (n_pre * n_pre ))) (PreH3 : (y <= INT_MAX)) (PreH4 : (x <= INT_MAX)) (PreH5 : (k_pre <= INT_MAX)) (PreH6 : (y >= INT_MIN)) (PreH7 : (x >= INT_MIN)) (PreH8 : (k_pre >= INT_MIN)) (PreH9 : (0 <= n_pre)) (PreH10 : (n_pre <= 100)) (PreH11 : (1 <= k_pre)) (PreH12 : (k_pre < INT_MAX)) (PreH13 : (0 <= x)) (PreH14 : (x < n_pre)) (PreH15 : (0 <= y)) (PreH16 : (y < n_pre)) (PreH17 : ((Zlength (rows)) = n_pre)) (PreH18 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH19 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth (x - 1 ) rows __default__List_Z))) (Znth (x - 1 ) rows __default__List_Z) )
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (IntArray.undef_full data k_pre )
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
.

Definition minPath_entail_wit_9_split_goal_2 := 
forall (k_pre: Z) (n_pre: Z) (rows: (@list (@list Z))) (x: Z) (y: Z) (data: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (x > 0)) (PreH2 : (0 <= (n_pre * n_pre ))) (PreH3 : (y <= INT_MAX)) (PreH4 : (x <= INT_MAX)) (PreH5 : (k_pre <= INT_MAX)) (PreH6 : (y >= INT_MIN)) (PreH7 : (x >= INT_MIN)) (PreH8 : (k_pre >= INT_MIN)) (PreH9 : (0 <= n_pre)) (PreH10 : (n_pre <= 100)) (PreH11 : (1 <= k_pre)) (PreH12 : (k_pre < INT_MAX)) (PreH13 : (0 <= x)) (PreH14 : (x < n_pre)) (PreH15 : (0 <= y)) (PreH16 : (y < n_pre)) (PreH17 : ((Zlength (rows)) = n_pre)) (PreH18 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH19 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth (x - 1 ) rows __default__List_Z))) (Znth (x - 1 ) rows __default__List_Z) )
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (IntArray.undef_full data k_pre )
|--
  “ (y < (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z)))))) ”
.

Definition minPath_entail_wit_9_split_goal_spatial := 
forall (k_pre: Z) (n_pre: Z) (rows: (@list (@list Z))) (x: Z) (y: Z) (data: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (x > 0)) (PreH2 : (0 <= (n_pre * n_pre ))) (PreH3 : (y <= INT_MAX)) (PreH4 : (x <= INT_MAX)) (PreH5 : (k_pre <= INT_MAX)) (PreH6 : (y >= INT_MIN)) (PreH7 : (x >= INT_MIN)) (PreH8 : (k_pre >= INT_MIN)) (PreH9 : (0 <= n_pre)) (PreH10 : (n_pre <= 100)) (PreH11 : (1 <= k_pre)) (PreH12 : (k_pre < INT_MAX)) (PreH13 : (0 <= x)) (PreH14 : (x < n_pre)) (PreH15 : (0 <= y)) (PreH16 : (y < n_pre)) (PreH17 : ((Zlength (rows)) = n_pre)) (PreH18 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH19 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth (x - 1 ) rows __default__List_Z))) (Znth (x - 1 ) rows __default__List_Z) )
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (IntArray.undef_full data k_pre )
|--
  (IntArray.full row_ptr_2 (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
.

Definition minPath_entail_wit_10_1 := 
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (x: Z) (y: Z) (data: Z)  __default__List_Z (PreH1 : (x < (n_pre - 1 ))) (PreH2 : (x <= 0)) (PreH3 : (0 <= (n_pre * n_pre ))) (PreH4 : ((n_pre * n_pre ) = (n_pre * n_pre ))) (PreH5 : (y <= INT_MAX)) (PreH6 : (x <= INT_MAX)) (PreH7 : (k_pre <= INT_MAX)) (PreH8 : (y >= INT_MIN)) (PreH9 : (x >= INT_MIN)) (PreH10 : (k_pre >= INT_MIN)) (PreH11 : (0 <= n_pre)) (PreH12 : (n_pre <= 100)) (PreH13 : (1 <= k_pre)) (PreH14 : (k_pre < INT_MAX)) (PreH15 : (0 <= x)) (PreH16 : (x < n_pre)) (PreH17 : (0 <= y)) (PreH18 : (y < n_pre)) (PreH19 : ((Zlength (rows)) = n_pre)) (PreH20 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH21 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntPtrArray2.full grid_pre n_pre rows )
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (IntArray.undef_full data k_pre )
|--
  EX (row_ptr: Z) ,
  “ (0 <= (n_pre * n_pre )) ” 
  &&  “ ((n_pre * n_pre ) = (n_pre * n_pre )) ” 
  &&  “ (0 <= (x + 1 )) ” 
  &&  “ ((x + 1 ) < n_pre) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z)))))) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
  &&  (IntPtrArray2.missing_i grid_pre n_pre (x + 1 ) row_ptr rows )
  **  (((grid_pre + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
) \/
(
forall (k_pre: Z) (n_pre: Z) (rows: (@list (@list Z))) (x: Z) (y: Z) (data: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (x < (n_pre - 1 ))) (PreH2 : (x <= 0)) (PreH3 : (0 <= (n_pre * n_pre ))) (PreH4 : (y <= INT_MAX)) (PreH5 : (x <= INT_MAX)) (PreH6 : (k_pre <= INT_MAX)) (PreH7 : (y >= INT_MIN)) (PreH8 : (x >= INT_MIN)) (PreH9 : (k_pre >= INT_MIN)) (PreH10 : (0 <= n_pre)) (PreH11 : (n_pre <= 100)) (PreH12 : (1 <= k_pre)) (PreH13 : (k_pre < INT_MAX)) (PreH14 : (0 <= x)) (PreH15 : (x < n_pre)) (PreH16 : (0 <= y)) (PreH17 : (y < n_pre)) (PreH18 : ((Zlength (rows)) = n_pre)) (PreH19 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH20 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth (x + 1 ) rows __default__List_Z))) (Znth (x + 1 ) rows __default__List_Z) )
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (IntArray.undef_full data k_pre )
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ” 
  &&  “ (y < (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z)))))) ”
  &&  (IntArray.full row_ptr_2 (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
).

Definition minPath_entail_wit_10_1_split_goal_1 := 
forall (k_pre: Z) (n_pre: Z) (rows: (@list (@list Z))) (x: Z) (y: Z) (data: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (x < (n_pre - 1 ))) (PreH2 : (x <= 0)) (PreH3 : (0 <= (n_pre * n_pre ))) (PreH4 : (y <= INT_MAX)) (PreH5 : (x <= INT_MAX)) (PreH6 : (k_pre <= INT_MAX)) (PreH7 : (y >= INT_MIN)) (PreH8 : (x >= INT_MIN)) (PreH9 : (k_pre >= INT_MIN)) (PreH10 : (0 <= n_pre)) (PreH11 : (n_pre <= 100)) (PreH12 : (1 <= k_pre)) (PreH13 : (k_pre < INT_MAX)) (PreH14 : (0 <= x)) (PreH15 : (x < n_pre)) (PreH16 : (0 <= y)) (PreH17 : (y < n_pre)) (PreH18 : ((Zlength (rows)) = n_pre)) (PreH19 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH20 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth (x + 1 ) rows __default__List_Z))) (Znth (x + 1 ) rows __default__List_Z) )
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (IntArray.undef_full data k_pre )
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
.

Definition minPath_entail_wit_10_1_split_goal_2 := 
forall (k_pre: Z) (n_pre: Z) (rows: (@list (@list Z))) (x: Z) (y: Z) (data: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (x < (n_pre - 1 ))) (PreH2 : (x <= 0)) (PreH3 : (0 <= (n_pre * n_pre ))) (PreH4 : (y <= INT_MAX)) (PreH5 : (x <= INT_MAX)) (PreH6 : (k_pre <= INT_MAX)) (PreH7 : (y >= INT_MIN)) (PreH8 : (x >= INT_MIN)) (PreH9 : (k_pre >= INT_MIN)) (PreH10 : (0 <= n_pre)) (PreH11 : (n_pre <= 100)) (PreH12 : (1 <= k_pre)) (PreH13 : (k_pre < INT_MAX)) (PreH14 : (0 <= x)) (PreH15 : (x < n_pre)) (PreH16 : (0 <= y)) (PreH17 : (y < n_pre)) (PreH18 : ((Zlength (rows)) = n_pre)) (PreH19 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH20 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth (x + 1 ) rows __default__List_Z))) (Znth (x + 1 ) rows __default__List_Z) )
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (IntArray.undef_full data k_pre )
|--
  “ (y < (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z)))))) ”
.

Definition minPath_entail_wit_10_1_split_goal_spatial := 
forall (k_pre: Z) (n_pre: Z) (rows: (@list (@list Z))) (x: Z) (y: Z) (data: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (x < (n_pre - 1 ))) (PreH2 : (x <= 0)) (PreH3 : (0 <= (n_pre * n_pre ))) (PreH4 : (y <= INT_MAX)) (PreH5 : (x <= INT_MAX)) (PreH6 : (k_pre <= INT_MAX)) (PreH7 : (y >= INT_MIN)) (PreH8 : (x >= INT_MIN)) (PreH9 : (k_pre >= INT_MIN)) (PreH10 : (0 <= n_pre)) (PreH11 : (n_pre <= 100)) (PreH12 : (1 <= k_pre)) (PreH13 : (k_pre < INT_MAX)) (PreH14 : (0 <= x)) (PreH15 : (x < n_pre)) (PreH16 : (0 <= y)) (PreH17 : (y < n_pre)) (PreH18 : ((Zlength (rows)) = n_pre)) (PreH19 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH20 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth (x + 1 ) rows __default__List_Z))) (Znth (x + 1 ) rows __default__List_Z) )
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (IntArray.undef_full data k_pre )
|--
  (IntArray.full row_ptr_2 (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
.

Definition minPath_entail_wit_10_2 := 
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr_2: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (x < (n_pre - 1 ))) (PreH2 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) >= min)) (PreH3 : (0 <= min)) (PreH4 : (min = (n_pre * n_pre ))) (PreH5 : (0 <= x)) (PreH6 : ((x - 1 ) < n_pre)) (PreH7 : (0 <= y)) (PreH8 : (y < (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))))) (PreH9 : (0 <= n_pre)) (PreH10 : (n_pre <= 100)) (PreH11 : (1 <= k_pre)) (PreH12 : (k_pre < INT_MAX)) (PreH13 : ((Zlength (rows)) = n_pre)) (PreH14 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH15 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid_pre n_pre (x - 1 ) row_ptr_2 rows )
  **  (((grid_pre + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr_2)
|--
  EX (row_ptr: Z) ,
  “ (0 <= min) ” 
  &&  “ (min = (n_pre * n_pre )) ” 
  &&  “ (0 <= (x + 1 )) ” 
  &&  “ ((x + 1 ) < n_pre) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z)))))) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
  &&  (IntPtrArray2.missing_i grid_pre n_pre (x + 1 ) row_ptr rows )
  **  (((grid_pre + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
) \/
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr_2: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (x < (n_pre - 1 ))) (PreH2 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) >= min)) (PreH3 : (0 <= min)) (PreH4 : (min = (n_pre * n_pre ))) (PreH5 : (0 <= x)) (PreH6 : ((x - 1 ) < n_pre)) (PreH7 : (0 <= y)) (PreH8 : (y < (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))))) (PreH9 : (0 <= n_pre)) (PreH10 : (n_pre <= 100)) (PreH11 : (1 <= k_pre)) (PreH12 : (k_pre < INT_MAX)) (PreH13 : ((Zlength (rows)) = n_pre)) (PreH14 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH15 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid_pre n_pre (x - 1 ) row_ptr_2 rows )
  **  (((grid_pre + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr_2)
|--
  EX (row_ptr: Z) ,
  “ (0 <= min) ” 
  &&  “ (min = (n_pre * n_pre )) ” 
  &&  “ (0 <= (x + 1 )) ” 
  &&  “ ((x + 1 ) < n_pre) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z)))))) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
  &&  (IntPtrArray2.missing_i grid_pre n_pre (x + 1 ) row_ptr rows )
  **  (((grid_pre + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
).

Definition minPath_entail_wit_10_3 := 
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr_2: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (x < (n_pre - 1 ))) (PreH2 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) < min)) (PreH3 : (0 <= min)) (PreH4 : (min = (n_pre * n_pre ))) (PreH5 : (0 <= x)) (PreH6 : ((x - 1 ) < n_pre)) (PreH7 : (0 <= y)) (PreH8 : (y < (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))))) (PreH9 : (0 <= n_pre)) (PreH10 : (n_pre <= 100)) (PreH11 : (1 <= k_pre)) (PreH12 : (k_pre < INT_MAX)) (PreH13 : ((Zlength (rows)) = n_pre)) (PreH14 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH15 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid_pre n_pre (x - 1 ) row_ptr_2 rows )
  **  (((grid_pre + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr_2)
|--
  EX (row_ptr: Z) ,
  “ (0 <= (Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0)) ” 
  &&  “ ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) = (n_pre * n_pre )) ” 
  &&  “ (0 <= (x + 1 )) ” 
  &&  “ ((x + 1 ) < n_pre) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z)))))) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
  &&  (IntPtrArray2.missing_i grid_pre n_pre (x + 1 ) row_ptr rows )
  **  (((grid_pre + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
) \/
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr_2: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (x < (n_pre - 1 ))) (PreH2 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) < min)) (PreH3 : (0 <= min)) (PreH4 : (min = (n_pre * n_pre ))) (PreH5 : (0 <= x)) (PreH6 : ((x - 1 ) < n_pre)) (PreH7 : (0 <= y)) (PreH8 : (y < (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))))) (PreH9 : (0 <= n_pre)) (PreH10 : (n_pre <= 100)) (PreH11 : (1 <= k_pre)) (PreH12 : (k_pre < INT_MAX)) (PreH13 : ((Zlength (rows)) = n_pre)) (PreH14 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH15 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid_pre n_pre (x - 1 ) row_ptr_2 rows )
  **  (((grid_pre + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr_2)
|--
  EX (row_ptr: Z) ,
  “ (0 <= (Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0)) ” 
  &&  “ ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) = (n_pre * n_pre )) ” 
  &&  “ (0 <= (x + 1 )) ” 
  &&  “ ((x + 1 ) < n_pre) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z)))))) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
  &&  (IntPtrArray2.missing_i grid_pre n_pre (x + 1 ) row_ptr rows )
  **  (((grid_pre + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
).

Definition minPath_entail_wit_11_1 := 
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr_2: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (y > 0)) (PreH2 : (x >= (n_pre - 1 ))) (PreH3 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) >= min)) (PreH4 : (0 <= min)) (PreH5 : (min = (n_pre * n_pre ))) (PreH6 : (0 <= x)) (PreH7 : ((x - 1 ) < n_pre)) (PreH8 : (0 <= y)) (PreH9 : (y < (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))))) (PreH10 : (0 <= n_pre)) (PreH11 : (n_pre <= 100)) (PreH12 : (1 <= k_pre)) (PreH13 : (k_pre < INT_MAX)) (PreH14 : ((Zlength (rows)) = n_pre)) (PreH15 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH16 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid_pre n_pre (x - 1 ) row_ptr_2 rows )
  **  (((grid_pre + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr_2)
|--
  EX (row_ptr: Z) ,
  “ (0 <= min) ” 
  &&  “ (min = (n_pre * n_pre )) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= (y - 1 )) ” 
  &&  “ ((y - 1 ) < (Zlength ((Znth (x) (rows) ((@nil Z)))))) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
  &&  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
) \/
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr_2: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (y > 0)) (PreH2 : (x >= (n_pre - 1 ))) (PreH3 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) >= min)) (PreH4 : (0 <= min)) (PreH5 : (min = (n_pre * n_pre ))) (PreH6 : (0 <= x)) (PreH7 : ((x - 1 ) < n_pre)) (PreH8 : (0 <= y)) (PreH9 : (y < (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))))) (PreH10 : (0 <= n_pre)) (PreH11 : (n_pre <= 100)) (PreH12 : (1 <= k_pre)) (PreH13 : (k_pre < INT_MAX)) (PreH14 : ((Zlength (rows)) = n_pre)) (PreH15 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH16 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid_pre n_pre (x - 1 ) row_ptr_2 rows )
  **  (((grid_pre + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr_2)
|--
  EX (row_ptr: Z) ,
  “ (0 <= min) ” 
  &&  “ (min = (n_pre * n_pre )) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= (y - 1 )) ” 
  &&  “ ((y - 1 ) < (Zlength ((Znth (x) (rows) ((@nil Z)))))) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
  &&  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
).

Definition minPath_entail_wit_11_2 := 
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr_2: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (y > 0)) (PreH2 : (x >= (n_pre - 1 ))) (PreH3 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) < min)) (PreH4 : (0 <= min)) (PreH5 : (min = (n_pre * n_pre ))) (PreH6 : (0 <= x)) (PreH7 : ((x - 1 ) < n_pre)) (PreH8 : (0 <= y)) (PreH9 : (y < (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))))) (PreH10 : (0 <= n_pre)) (PreH11 : (n_pre <= 100)) (PreH12 : (1 <= k_pre)) (PreH13 : (k_pre < INT_MAX)) (PreH14 : ((Zlength (rows)) = n_pre)) (PreH15 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH16 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid_pre n_pre (x - 1 ) row_ptr_2 rows )
  **  (((grid_pre + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr_2)
|--
  EX (row_ptr: Z) ,
  “ (0 <= (Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0)) ” 
  &&  “ ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) = (n_pre * n_pre )) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= (y - 1 )) ” 
  &&  “ ((y - 1 ) < (Zlength ((Znth (x) (rows) ((@nil Z)))))) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
  &&  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
) \/
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr_2: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (y > 0)) (PreH2 : (x >= (n_pre - 1 ))) (PreH3 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) < min)) (PreH4 : (0 <= min)) (PreH5 : (min = (n_pre * n_pre ))) (PreH6 : (0 <= x)) (PreH7 : ((x - 1 ) < n_pre)) (PreH8 : (0 <= y)) (PreH9 : (y < (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))))) (PreH10 : (0 <= n_pre)) (PreH11 : (n_pre <= 100)) (PreH12 : (1 <= k_pre)) (PreH13 : (k_pre < INT_MAX)) (PreH14 : ((Zlength (rows)) = n_pre)) (PreH15 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH16 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid_pre n_pre (x - 1 ) row_ptr_2 rows )
  **  (((grid_pre + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr_2)
|--
  EX (row_ptr: Z) ,
  “ (0 <= (Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0)) ” 
  &&  “ ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) = (n_pre * n_pre )) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= (y - 1 )) ” 
  &&  “ ((y - 1 ) < (Zlength ((Znth (x) (rows) ((@nil Z)))))) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
  &&  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
).

Definition minPath_entail_wit_11_3 := 
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr_2: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (y > 0)) (PreH2 : ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) >= min)) (PreH3 : (0 <= min)) (PreH4 : (min = (n_pre * n_pre ))) (PreH5 : (0 <= (x + 1 ))) (PreH6 : ((x + 1 ) < n_pre)) (PreH7 : (0 <= y)) (PreH8 : (y < (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))))) (PreH9 : (0 <= n_pre)) (PreH10 : (n_pre <= 100)) (PreH11 : (1 <= k_pre)) (PreH12 : (k_pre < INT_MAX)) (PreH13 : ((Zlength (rows)) = n_pre)) (PreH14 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH15 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid_pre n_pre (x + 1 ) row_ptr_2 rows )
  **  (((grid_pre + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr_2)
|--
  EX (row_ptr: Z) ,
  “ (0 <= min) ” 
  &&  “ (min = (n_pre * n_pre )) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= (y - 1 )) ” 
  &&  “ ((y - 1 ) < (Zlength ((Znth (x) (rows) ((@nil Z)))))) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
  &&  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
) \/
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr_2: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (y > 0)) (PreH2 : ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) >= min)) (PreH3 : (0 <= min)) (PreH4 : (min = (n_pre * n_pre ))) (PreH5 : (0 <= (x + 1 ))) (PreH6 : ((x + 1 ) < n_pre)) (PreH7 : (0 <= y)) (PreH8 : (y < (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))))) (PreH9 : (0 <= n_pre)) (PreH10 : (n_pre <= 100)) (PreH11 : (1 <= k_pre)) (PreH12 : (k_pre < INT_MAX)) (PreH13 : ((Zlength (rows)) = n_pre)) (PreH14 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH15 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid_pre n_pre (x + 1 ) row_ptr_2 rows )
  **  (((grid_pre + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr_2)
|--
  EX (row_ptr: Z) ,
  “ (0 <= min) ” 
  &&  “ (min = (n_pre * n_pre )) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= (y - 1 )) ” 
  &&  “ ((y - 1 ) < (Zlength ((Znth (x) (rows) ((@nil Z)))))) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
  &&  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
).

Definition minPath_entail_wit_11_4 := 
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr_2: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (y > 0)) (PreH2 : ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) < min)) (PreH3 : (0 <= min)) (PreH4 : (min = (n_pre * n_pre ))) (PreH5 : (0 <= (x + 1 ))) (PreH6 : ((x + 1 ) < n_pre)) (PreH7 : (0 <= y)) (PreH8 : (y < (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))))) (PreH9 : (0 <= n_pre)) (PreH10 : (n_pre <= 100)) (PreH11 : (1 <= k_pre)) (PreH12 : (k_pre < INT_MAX)) (PreH13 : ((Zlength (rows)) = n_pre)) (PreH14 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH15 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid_pre n_pre (x + 1 ) row_ptr_2 rows )
  **  (((grid_pre + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr_2)
|--
  EX (row_ptr: Z) ,
  “ (0 <= (Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0)) ” 
  &&  “ ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) = (n_pre * n_pre )) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= (y - 1 )) ” 
  &&  “ ((y - 1 ) < (Zlength ((Znth (x) (rows) ((@nil Z)))))) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
  &&  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
) \/
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr_2: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (y > 0)) (PreH2 : ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) < min)) (PreH3 : (0 <= min)) (PreH4 : (min = (n_pre * n_pre ))) (PreH5 : (0 <= (x + 1 ))) (PreH6 : ((x + 1 ) < n_pre)) (PreH7 : (0 <= y)) (PreH8 : (y < (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))))) (PreH9 : (0 <= n_pre)) (PreH10 : (n_pre <= 100)) (PreH11 : (1 <= k_pre)) (PreH12 : (k_pre < INT_MAX)) (PreH13 : ((Zlength (rows)) = n_pre)) (PreH14 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH15 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid_pre n_pre (x + 1 ) row_ptr_2 rows )
  **  (((grid_pre + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr_2)
|--
  EX (row_ptr: Z) ,
  “ (0 <= (Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0)) ” 
  &&  “ ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) = (n_pre * n_pre )) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= (y - 1 )) ” 
  &&  “ ((y - 1 ) < (Zlength ((Znth (x) (rows) ((@nil Z)))))) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
  &&  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
).

Definition minPath_entail_wit_12_1 := 
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr_2: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (y < (n_pre - 1 ))) (PreH2 : (y <= 0)) (PreH3 : (x >= (n_pre - 1 ))) (PreH4 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) >= min)) (PreH5 : (0 <= min)) (PreH6 : (min = (n_pre * n_pre ))) (PreH7 : (0 <= x)) (PreH8 : ((x - 1 ) < n_pre)) (PreH9 : (0 <= y)) (PreH10 : (y < (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))))) (PreH11 : (0 <= n_pre)) (PreH12 : (n_pre <= 100)) (PreH13 : (1 <= k_pre)) (PreH14 : (k_pre < INT_MAX)) (PreH15 : ((Zlength (rows)) = n_pre)) (PreH16 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH17 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid_pre n_pre (x - 1 ) row_ptr_2 rows )
  **  (((grid_pre + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr_2)
|--
  EX (row_ptr: Z) ,
  “ (0 <= min) ” 
  &&  “ (min = (n_pre * n_pre )) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= (y + 1 )) ” 
  &&  “ ((y + 1 ) < (Zlength ((Znth (x) (rows) ((@nil Z)))))) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
  &&  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
) \/
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr_2: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (y < (n_pre - 1 ))) (PreH2 : (y <= 0)) (PreH3 : (x >= (n_pre - 1 ))) (PreH4 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) >= min)) (PreH5 : (0 <= min)) (PreH6 : (min = (n_pre * n_pre ))) (PreH7 : (0 <= x)) (PreH8 : ((x - 1 ) < n_pre)) (PreH9 : (0 <= y)) (PreH10 : (y < (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))))) (PreH11 : (0 <= n_pre)) (PreH12 : (n_pre <= 100)) (PreH13 : (1 <= k_pre)) (PreH14 : (k_pre < INT_MAX)) (PreH15 : ((Zlength (rows)) = n_pre)) (PreH16 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH17 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid_pre n_pre (x - 1 ) row_ptr_2 rows )
  **  (((grid_pre + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr_2)
|--
  EX (row_ptr: Z) ,
  “ (0 <= min) ” 
  &&  “ (min = (n_pre * n_pre )) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= (y + 1 )) ” 
  &&  “ ((y + 1 ) < (Zlength ((Znth (x) (rows) ((@nil Z)))))) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
  &&  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
).

Definition minPath_entail_wit_12_2 := 
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr_2: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (y < (n_pre - 1 ))) (PreH2 : (y <= 0)) (PreH3 : (x >= (n_pre - 1 ))) (PreH4 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) < min)) (PreH5 : (0 <= min)) (PreH6 : (min = (n_pre * n_pre ))) (PreH7 : (0 <= x)) (PreH8 : ((x - 1 ) < n_pre)) (PreH9 : (0 <= y)) (PreH10 : (y < (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))))) (PreH11 : (0 <= n_pre)) (PreH12 : (n_pre <= 100)) (PreH13 : (1 <= k_pre)) (PreH14 : (k_pre < INT_MAX)) (PreH15 : ((Zlength (rows)) = n_pre)) (PreH16 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH17 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid_pre n_pre (x - 1 ) row_ptr_2 rows )
  **  (((grid_pre + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr_2)
|--
  EX (row_ptr: Z) ,
  “ (0 <= (Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0)) ” 
  &&  “ ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) = (n_pre * n_pre )) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= (y + 1 )) ” 
  &&  “ ((y + 1 ) < (Zlength ((Znth (x) (rows) ((@nil Z)))))) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
  &&  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
) \/
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr_2: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (y < (n_pre - 1 ))) (PreH2 : (y <= 0)) (PreH3 : (x >= (n_pre - 1 ))) (PreH4 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) < min)) (PreH5 : (0 <= min)) (PreH6 : (min = (n_pre * n_pre ))) (PreH7 : (0 <= x)) (PreH8 : ((x - 1 ) < n_pre)) (PreH9 : (0 <= y)) (PreH10 : (y < (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))))) (PreH11 : (0 <= n_pre)) (PreH12 : (n_pre <= 100)) (PreH13 : (1 <= k_pre)) (PreH14 : (k_pre < INT_MAX)) (PreH15 : ((Zlength (rows)) = n_pre)) (PreH16 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH17 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid_pre n_pre (x - 1 ) row_ptr_2 rows )
  **  (((grid_pre + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr_2)
|--
  EX (row_ptr: Z) ,
  “ (0 <= (Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0)) ” 
  &&  “ ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) = (n_pre * n_pre )) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= (y + 1 )) ” 
  &&  “ ((y + 1 ) < (Zlength ((Znth (x) (rows) ((@nil Z)))))) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
  &&  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
).

Definition minPath_entail_wit_12_3 := 
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr_2: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (y < (n_pre - 1 ))) (PreH2 : (y <= 0)) (PreH3 : ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) >= min)) (PreH4 : (0 <= min)) (PreH5 : (min = (n_pre * n_pre ))) (PreH6 : (0 <= (x + 1 ))) (PreH7 : ((x + 1 ) < n_pre)) (PreH8 : (0 <= y)) (PreH9 : (y < (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))))) (PreH10 : (0 <= n_pre)) (PreH11 : (n_pre <= 100)) (PreH12 : (1 <= k_pre)) (PreH13 : (k_pre < INT_MAX)) (PreH14 : ((Zlength (rows)) = n_pre)) (PreH15 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH16 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid_pre n_pre (x + 1 ) row_ptr_2 rows )
  **  (((grid_pre + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr_2)
|--
  EX (row_ptr: Z) ,
  “ (0 <= min) ” 
  &&  “ (min = (n_pre * n_pre )) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= (y + 1 )) ” 
  &&  “ ((y + 1 ) < (Zlength ((Znth (x) (rows) ((@nil Z)))))) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
  &&  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
) \/
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr_2: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (y < (n_pre - 1 ))) (PreH2 : (y <= 0)) (PreH3 : ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) >= min)) (PreH4 : (0 <= min)) (PreH5 : (min = (n_pre * n_pre ))) (PreH6 : (0 <= (x + 1 ))) (PreH7 : ((x + 1 ) < n_pre)) (PreH8 : (0 <= y)) (PreH9 : (y < (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))))) (PreH10 : (0 <= n_pre)) (PreH11 : (n_pre <= 100)) (PreH12 : (1 <= k_pre)) (PreH13 : (k_pre < INT_MAX)) (PreH14 : ((Zlength (rows)) = n_pre)) (PreH15 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH16 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid_pre n_pre (x + 1 ) row_ptr_2 rows )
  **  (((grid_pre + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr_2)
|--
  EX (row_ptr: Z) ,
  “ (0 <= min) ” 
  &&  “ (min = (n_pre * n_pre )) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= (y + 1 )) ” 
  &&  “ ((y + 1 ) < (Zlength ((Znth (x) (rows) ((@nil Z)))))) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
  &&  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
).

Definition minPath_entail_wit_12_4 := 
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr_2: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (y < (n_pre - 1 ))) (PreH2 : (y <= 0)) (PreH3 : ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) < min)) (PreH4 : (0 <= min)) (PreH5 : (min = (n_pre * n_pre ))) (PreH6 : (0 <= (x + 1 ))) (PreH7 : ((x + 1 ) < n_pre)) (PreH8 : (0 <= y)) (PreH9 : (y < (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))))) (PreH10 : (0 <= n_pre)) (PreH11 : (n_pre <= 100)) (PreH12 : (1 <= k_pre)) (PreH13 : (k_pre < INT_MAX)) (PreH14 : ((Zlength (rows)) = n_pre)) (PreH15 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH16 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid_pre n_pre (x + 1 ) row_ptr_2 rows )
  **  (((grid_pre + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr_2)
|--
  EX (row_ptr: Z) ,
  “ (0 <= (Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0)) ” 
  &&  “ ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) = (n_pre * n_pre )) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= (y + 1 )) ” 
  &&  “ ((y + 1 ) < (Zlength ((Znth (x) (rows) ((@nil Z)))))) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
  &&  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
) \/
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr_2: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (y < (n_pre - 1 ))) (PreH2 : (y <= 0)) (PreH3 : ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) < min)) (PreH4 : (0 <= min)) (PreH5 : (min = (n_pre * n_pre ))) (PreH6 : (0 <= (x + 1 ))) (PreH7 : ((x + 1 ) < n_pre)) (PreH8 : (0 <= y)) (PreH9 : (y < (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))))) (PreH10 : (0 <= n_pre)) (PreH11 : (n_pre <= 100)) (PreH12 : (1 <= k_pre)) (PreH13 : (k_pre < INT_MAX)) (PreH14 : ((Zlength (rows)) = n_pre)) (PreH15 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH16 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid_pre n_pre (x + 1 ) row_ptr_2 rows )
  **  (((grid_pre + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr_2)
|--
  EX (row_ptr: Z) ,
  “ (0 <= (Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0)) ” 
  &&  “ ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) = (n_pre * n_pre )) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= (y + 1 )) ” 
  &&  “ ((y + 1 ) < (Zlength ((Znth (x) (rows) ((@nil Z)))))) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
  &&  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
).

Definition minPath_entail_wit_12_5 := 
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr_2: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (y < (n_pre - 1 ))) (PreH2 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) >= min)) (PreH3 : (0 <= min)) (PreH4 : (min = (n_pre * n_pre ))) (PreH5 : (0 <= x)) (PreH6 : (x < n_pre)) (PreH7 : (0 <= (y - 1 ))) (PreH8 : ((y - 1 ) < (Zlength ((Znth (x) (rows) ((@nil Z))))))) (PreH9 : (0 <= n_pre)) (PreH10 : (n_pre <= 100)) (PreH11 : (1 <= k_pre)) (PreH12 : (k_pre < INT_MAX)) (PreH13 : ((Zlength (rows)) = n_pre)) (PreH14 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH15 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr_2 rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr_2)
|--
  EX (row_ptr: Z) ,
  “ (0 <= min) ” 
  &&  “ (min = (n_pre * n_pre )) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= (y + 1 )) ” 
  &&  “ ((y + 1 ) < (Zlength ((Znth (x) (rows) ((@nil Z)))))) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
  &&  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
) \/
(
forall (k_pre: Z) (n_pre: Z) (rows: (@list (@list Z))) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (y < (n_pre - 1 ))) (PreH2 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) >= min)) (PreH3 : (0 <= min)) (PreH4 : (min = (n_pre * n_pre ))) (PreH5 : (0 <= x)) (PreH6 : (x < n_pre)) (PreH7 : (0 <= (y - 1 ))) (PreH8 : ((y - 1 ) < (Zlength ((Znth (x) (rows) ((@nil Z))))))) (PreH9 : (0 <= n_pre)) (PreH10 : (n_pre <= 100)) (PreH11 : (1 <= k_pre)) (PreH12 : (k_pre < INT_MAX)) (PreH13 : ((Zlength (rows)) = n_pre)) (PreH14 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH15 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  TT && emp 
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ” 
  &&  “ ((y + 1 ) < (Zlength ((Znth (x) (rows) ((@nil Z)))))) ”
  &&  emp
).

Definition minPath_entail_wit_12_5_split_goal_1 := 
forall (k_pre: Z) (n_pre: Z) (rows: (@list (@list Z))) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (y < (n_pre - 1 ))) (PreH2 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) >= min)) (PreH3 : (0 <= min)) (PreH4 : (min = (n_pre * n_pre ))) (PreH5 : (0 <= x)) (PreH6 : (x < n_pre)) (PreH7 : (0 <= (y - 1 ))) (PreH8 : ((y - 1 ) < (Zlength ((Znth (x) (rows) ((@nil Z))))))) (PreH9 : (0 <= n_pre)) (PreH10 : (n_pre <= 100)) (PreH11 : (1 <= k_pre)) (PreH12 : (k_pre < INT_MAX)) (PreH13 : ((Zlength (rows)) = n_pre)) (PreH14 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH15 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  TT && emp 
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
.

Definition minPath_entail_wit_12_5_split_goal_2 := 
forall (k_pre: Z) (n_pre: Z) (rows: (@list (@list Z))) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (y < (n_pre - 1 ))) (PreH2 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) >= min)) (PreH3 : (0 <= min)) (PreH4 : (min = (n_pre * n_pre ))) (PreH5 : (0 <= x)) (PreH6 : (x < n_pre)) (PreH7 : (0 <= (y - 1 ))) (PreH8 : ((y - 1 ) < (Zlength ((Znth (x) (rows) ((@nil Z))))))) (PreH9 : (0 <= n_pre)) (PreH10 : (n_pre <= 100)) (PreH11 : (1 <= k_pre)) (PreH12 : (k_pre < INT_MAX)) (PreH13 : ((Zlength (rows)) = n_pre)) (PreH14 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH15 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  TT && emp 
|--
  “ ((y + 1 ) < (Zlength ((Znth (x) (rows) ((@nil Z)))))) ”
.

Definition minPath_entail_wit_12_6 := 
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr_2: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (y < (n_pre - 1 ))) (PreH2 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH3 : (0 <= min)) (PreH4 : (min = (n_pre * n_pre ))) (PreH5 : (0 <= x)) (PreH6 : (x < n_pre)) (PreH7 : (0 <= (y - 1 ))) (PreH8 : ((y - 1 ) < (Zlength ((Znth (x) (rows) ((@nil Z))))))) (PreH9 : (0 <= n_pre)) (PreH10 : (n_pre <= 100)) (PreH11 : (1 <= k_pre)) (PreH12 : (k_pre < INT_MAX)) (PreH13 : ((Zlength (rows)) = n_pre)) (PreH14 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH15 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr_2 rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr_2)
|--
  EX (row_ptr: Z) ,
  “ (0 <= (Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0)) ” 
  &&  “ ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) = (n_pre * n_pre )) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= (y + 1 )) ” 
  &&  “ ((y + 1 ) < (Zlength ((Znth (x) (rows) ((@nil Z)))))) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
  &&  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
) \/
(
forall (k_pre: Z) (n_pre: Z) (rows: (@list (@list Z))) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (y < (n_pre - 1 ))) (PreH2 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH3 : (0 <= min)) (PreH4 : (min = (n_pre * n_pre ))) (PreH5 : (0 <= x)) (PreH6 : (x < n_pre)) (PreH7 : (0 <= (y - 1 ))) (PreH8 : ((y - 1 ) < (Zlength ((Znth (x) (rows) ((@nil Z))))))) (PreH9 : (0 <= n_pre)) (PreH10 : (n_pre <= 100)) (PreH11 : (1 <= k_pre)) (PreH12 : (k_pre < INT_MAX)) (PreH13 : ((Zlength (rows)) = n_pre)) (PreH14 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH15 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  TT && emp 
|--
  “ (0 <= (Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0)) ” 
  &&  “ ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) = (n_pre * n_pre )) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= (y + 1 )) ” 
  &&  “ ((y + 1 ) < (Zlength ((Znth (x) (rows) ((@nil Z)))))) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
  &&  emp
).

Definition minPath_entail_wit_12_6_split_goal_1 := 
forall (k_pre: Z) (n_pre: Z) (rows: (@list (@list Z))) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (y < (n_pre - 1 ))) (PreH2 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH3 : (0 <= min)) (PreH4 : (min = (n_pre * n_pre ))) (PreH5 : (0 <= x)) (PreH6 : (x < n_pre)) (PreH7 : (0 <= (y - 1 ))) (PreH8 : ((y - 1 ) < (Zlength ((Znth (x) (rows) ((@nil Z))))))) (PreH9 : (0 <= n_pre)) (PreH10 : (n_pre <= 100)) (PreH11 : (1 <= k_pre)) (PreH12 : (k_pre < INT_MAX)) (PreH13 : ((Zlength (rows)) = n_pre)) (PreH14 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH15 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  TT && emp 
|--
  “ (0 <= (Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0)) ”
.

Definition minPath_entail_wit_12_6_split_goal_2 := 
forall (k_pre: Z) (n_pre: Z) (rows: (@list (@list Z))) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (y < (n_pre - 1 ))) (PreH2 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH3 : (0 <= min)) (PreH4 : (min = (n_pre * n_pre ))) (PreH5 : (0 <= x)) (PreH6 : (x < n_pre)) (PreH7 : (0 <= (y - 1 ))) (PreH8 : ((y - 1 ) < (Zlength ((Znth (x) (rows) ((@nil Z))))))) (PreH9 : (0 <= n_pre)) (PreH10 : (n_pre <= 100)) (PreH11 : (1 <= k_pre)) (PreH12 : (k_pre < INT_MAX)) (PreH13 : ((Zlength (rows)) = n_pre)) (PreH14 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH15 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  TT && emp 
|--
  “ ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) = (n_pre * n_pre )) ”
.

Definition minPath_entail_wit_12_6_split_goal_3 := 
forall (k_pre: Z) (n_pre: Z) (rows: (@list (@list Z))) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (y < (n_pre - 1 ))) (PreH2 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH3 : (0 <= min)) (PreH4 : (min = (n_pre * n_pre ))) (PreH5 : (0 <= x)) (PreH6 : (x < n_pre)) (PreH7 : (0 <= (y - 1 ))) (PreH8 : ((y - 1 ) < (Zlength ((Znth (x) (rows) ((@nil Z))))))) (PreH9 : (0 <= n_pre)) (PreH10 : (n_pre <= 100)) (PreH11 : (1 <= k_pre)) (PreH12 : (k_pre < INT_MAX)) (PreH13 : ((Zlength (rows)) = n_pre)) (PreH14 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH15 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  TT && emp 
|--
  “ (0 <= x) ”
.

Definition minPath_entail_wit_12_6_split_goal_4 := 
forall (k_pre: Z) (n_pre: Z) (rows: (@list (@list Z))) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (y < (n_pre - 1 ))) (PreH2 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH3 : (0 <= min)) (PreH4 : (min = (n_pre * n_pre ))) (PreH5 : (0 <= x)) (PreH6 : (x < n_pre)) (PreH7 : (0 <= (y - 1 ))) (PreH8 : ((y - 1 ) < (Zlength ((Znth (x) (rows) ((@nil Z))))))) (PreH9 : (0 <= n_pre)) (PreH10 : (n_pre <= 100)) (PreH11 : (1 <= k_pre)) (PreH12 : (k_pre < INT_MAX)) (PreH13 : ((Zlength (rows)) = n_pre)) (PreH14 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH15 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  TT && emp 
|--
  “ (x < n_pre) ”
.

Definition minPath_entail_wit_12_6_split_goal_5 := 
forall (k_pre: Z) (n_pre: Z) (rows: (@list (@list Z))) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (y < (n_pre - 1 ))) (PreH2 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH3 : (0 <= min)) (PreH4 : (min = (n_pre * n_pre ))) (PreH5 : (0 <= x)) (PreH6 : (x < n_pre)) (PreH7 : (0 <= (y - 1 ))) (PreH8 : ((y - 1 ) < (Zlength ((Znth (x) (rows) ((@nil Z))))))) (PreH9 : (0 <= n_pre)) (PreH10 : (n_pre <= 100)) (PreH11 : (1 <= k_pre)) (PreH12 : (k_pre < INT_MAX)) (PreH13 : ((Zlength (rows)) = n_pre)) (PreH14 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH15 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  TT && emp 
|--
  “ (0 <= (y + 1 )) ”
.

Definition minPath_entail_wit_12_6_split_goal_6 := 
forall (k_pre: Z) (n_pre: Z) (rows: (@list (@list Z))) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (y < (n_pre - 1 ))) (PreH2 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH3 : (0 <= min)) (PreH4 : (min = (n_pre * n_pre ))) (PreH5 : (0 <= x)) (PreH6 : (x < n_pre)) (PreH7 : (0 <= (y - 1 ))) (PreH8 : ((y - 1 ) < (Zlength ((Znth (x) (rows) ((@nil Z))))))) (PreH9 : (0 <= n_pre)) (PreH10 : (n_pre <= 100)) (PreH11 : (1 <= k_pre)) (PreH12 : (k_pre < INT_MAX)) (PreH13 : ((Zlength (rows)) = n_pre)) (PreH14 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH15 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  TT && emp 
|--
  “ ((y + 1 ) < (Zlength ((Znth (x) (rows) ((@nil Z)))))) ”
.

Definition minPath_entail_wit_12_6_split_goal_7 := 
forall (k_pre: Z) (n_pre: Z) (rows: (@list (@list Z))) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (y < (n_pre - 1 ))) (PreH2 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH3 : (0 <= min)) (PreH4 : (min = (n_pre * n_pre ))) (PreH5 : (0 <= x)) (PreH6 : (x < n_pre)) (PreH7 : (0 <= (y - 1 ))) (PreH8 : ((y - 1 ) < (Zlength ((Znth (x) (rows) ((@nil Z))))))) (PreH9 : (0 <= n_pre)) (PreH10 : (n_pre <= 100)) (PreH11 : (1 <= k_pre)) (PreH12 : (k_pre < INT_MAX)) (PreH13 : ((Zlength (rows)) = n_pre)) (PreH14 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH15 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  TT && emp 
|--
  “ (0 <= n_pre) ”
.

Definition minPath_entail_wit_12_6_split_goal_8 := 
forall (k_pre: Z) (n_pre: Z) (rows: (@list (@list Z))) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (y < (n_pre - 1 ))) (PreH2 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH3 : (0 <= min)) (PreH4 : (min = (n_pre * n_pre ))) (PreH5 : (0 <= x)) (PreH6 : (x < n_pre)) (PreH7 : (0 <= (y - 1 ))) (PreH8 : ((y - 1 ) < (Zlength ((Znth (x) (rows) ((@nil Z))))))) (PreH9 : (0 <= n_pre)) (PreH10 : (n_pre <= 100)) (PreH11 : (1 <= k_pre)) (PreH12 : (k_pre < INT_MAX)) (PreH13 : ((Zlength (rows)) = n_pre)) (PreH14 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH15 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  TT && emp 
|--
  “ (n_pre <= 100) ”
.

Definition minPath_entail_wit_12_6_split_goal_9 := 
forall (k_pre: Z) (n_pre: Z) (rows: (@list (@list Z))) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (y < (n_pre - 1 ))) (PreH2 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH3 : (0 <= min)) (PreH4 : (min = (n_pre * n_pre ))) (PreH5 : (0 <= x)) (PreH6 : (x < n_pre)) (PreH7 : (0 <= (y - 1 ))) (PreH8 : ((y - 1 ) < (Zlength ((Znth (x) (rows) ((@nil Z))))))) (PreH9 : (0 <= n_pre)) (PreH10 : (n_pre <= 100)) (PreH11 : (1 <= k_pre)) (PreH12 : (k_pre < INT_MAX)) (PreH13 : ((Zlength (rows)) = n_pre)) (PreH14 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH15 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  TT && emp 
|--
  “ (1 <= k_pre) ”
.

Definition minPath_entail_wit_12_6_split_goal_10 := 
forall (k_pre: Z) (n_pre: Z) (rows: (@list (@list Z))) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (y < (n_pre - 1 ))) (PreH2 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH3 : (0 <= min)) (PreH4 : (min = (n_pre * n_pre ))) (PreH5 : (0 <= x)) (PreH6 : (x < n_pre)) (PreH7 : (0 <= (y - 1 ))) (PreH8 : ((y - 1 ) < (Zlength ((Znth (x) (rows) ((@nil Z))))))) (PreH9 : (0 <= n_pre)) (PreH10 : (n_pre <= 100)) (PreH11 : (1 <= k_pre)) (PreH12 : (k_pre < INT_MAX)) (PreH13 : ((Zlength (rows)) = n_pre)) (PreH14 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH15 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  TT && emp 
|--
  “ (k_pre < INT_MAX) ”
.

Definition minPath_entail_wit_12_6_split_goal_11 := 
forall (k_pre: Z) (n_pre: Z) (rows: (@list (@list Z))) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (y < (n_pre - 1 ))) (PreH2 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH3 : (0 <= min)) (PreH4 : (min = (n_pre * n_pre ))) (PreH5 : (0 <= x)) (PreH6 : (x < n_pre)) (PreH7 : (0 <= (y - 1 ))) (PreH8 : ((y - 1 ) < (Zlength ((Znth (x) (rows) ((@nil Z))))))) (PreH9 : (0 <= n_pre)) (PreH10 : (n_pre <= 100)) (PreH11 : (1 <= k_pre)) (PreH12 : (k_pre < INT_MAX)) (PreH13 : ((Zlength (rows)) = n_pre)) (PreH14 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH15 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  TT && emp 
|--
  “ ((Zlength (rows)) = n_pre) ”
.

Definition minPath_entail_wit_12_6_split_goal_12 := 
forall (k_pre: Z) (n_pre: Z) (rows: (@list (@list Z))) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (y < (n_pre - 1 ))) (PreH2 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH3 : (0 <= min)) (PreH4 : (min = (n_pre * n_pre ))) (PreH5 : (0 <= x)) (PreH6 : (x < n_pre)) (PreH7 : (0 <= (y - 1 ))) (PreH8 : ((y - 1 ) < (Zlength ((Znth (x) (rows) ((@nil Z))))))) (PreH9 : (0 <= n_pre)) (PreH10 : (n_pre <= 100)) (PreH11 : (1 <= k_pre)) (PreH12 : (k_pre < INT_MAX)) (PreH13 : ((Zlength (rows)) = n_pre)) (PreH14 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH15 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  TT && emp 
|--
  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ”
.

Definition minPath_entail_wit_12_6_split_goal_13 := 
forall (k_pre: Z) (n_pre: Z) (rows: (@list (@list Z))) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (y < (n_pre - 1 ))) (PreH2 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH3 : (0 <= min)) (PreH4 : (min = (n_pre * n_pre ))) (PreH5 : (0 <= x)) (PreH6 : (x < n_pre)) (PreH7 : (0 <= (y - 1 ))) (PreH8 : ((y - 1 ) < (Zlength ((Znth (x) (rows) ((@nil Z))))))) (PreH9 : (0 <= n_pre)) (PreH10 : (n_pre <= 100)) (PreH11 : (1 <= k_pre)) (PreH12 : (k_pre < INT_MAX)) (PreH13 : ((Zlength (rows)) = n_pre)) (PreH14 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH15 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  TT && emp 
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
.

Definition minPath_entail_wit_13_1 := 
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : ((Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH2 : (0 <= min)) (PreH3 : (min = (n_pre * n_pre ))) (PreH4 : (0 <= x)) (PreH5 : (x < n_pre)) (PreH6 : (0 <= (y + 1 ))) (PreH7 : ((y + 1 ) < (Zlength ((Znth (x) (rows) ((@nil Z))))))) (PreH8 : (0 <= n_pre)) (PreH9 : (n_pre <= 100)) (PreH10 : (1 <= k_pre)) (PreH11 : (k_pre < INT_MAX)) (PreH12 : ((Zlength (rows)) = n_pre)) (PreH13 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH14 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  EX (data: Z)  (output_l: (@list Z))  (out: Z) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= k_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ” 
  &&  “ (output_prefix_129 k_pre (Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0) 0 output_l ) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (IntArray.seg data 0 0 (sublist (0) (0) (output_l)) )
  **  (IntArray.undef_seg data 0 k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
) \/
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : ((Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH2 : (0 <= min)) (PreH3 : (min = (n_pre * n_pre ))) (PreH4 : (0 <= x)) (PreH5 : (x < n_pre)) (PreH6 : (0 <= (y + 1 ))) (PreH7 : ((y + 1 ) < (Zlength ((Znth (x) (rows) ((@nil Z))))))) (PreH8 : (0 <= n_pre)) (PreH9 : (n_pre <= 100)) (PreH10 : (1 <= k_pre)) (PreH11 : (k_pre < INT_MAX)) (PreH12 : ((Zlength (rows)) = n_pre)) (PreH13 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH14 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  EX (data: Z)  (output_l: (@list Z))  (out: Z) ,
  “ ((sublist (0) (0) (output_l)) = (@nil Z)) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= k_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ” 
  &&  “ (output_prefix_129 k_pre (Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0) 0 output_l ) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (IntArray.undef_seg data 0 k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
).

Definition minPath_entail_wit_13_2 := 
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : ((Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0) >= min)) (PreH2 : (0 <= min)) (PreH3 : (min = (n_pre * n_pre ))) (PreH4 : (0 <= x)) (PreH5 : (x < n_pre)) (PreH6 : (0 <= (y + 1 ))) (PreH7 : ((y + 1 ) < (Zlength ((Znth (x) (rows) ((@nil Z))))))) (PreH8 : (0 <= n_pre)) (PreH9 : (n_pre <= 100)) (PreH10 : (1 <= k_pre)) (PreH11 : (k_pre < INT_MAX)) (PreH12 : ((Zlength (rows)) = n_pre)) (PreH13 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH14 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  EX (data: Z)  (output_l: (@list Z))  (out: Z) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= k_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ” 
  &&  “ (output_prefix_129 k_pre min 0 output_l ) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (IntArray.seg data 0 0 (sublist (0) (0) (output_l)) )
  **  (IntArray.undef_seg data 0 k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
) \/
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : ((Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0) >= min)) (PreH2 : (0 <= min)) (PreH3 : (min = (n_pre * n_pre ))) (PreH4 : (0 <= x)) (PreH5 : (x < n_pre)) (PreH6 : (0 <= (y + 1 ))) (PreH7 : ((y + 1 ) < (Zlength ((Znth (x) (rows) ((@nil Z))))))) (PreH8 : (0 <= n_pre)) (PreH9 : (n_pre <= 100)) (PreH10 : (1 <= k_pre)) (PreH11 : (k_pre < INT_MAX)) (PreH12 : ((Zlength (rows)) = n_pre)) (PreH13 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH14 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  EX (data: Z)  (output_l: (@list Z))  (out: Z) ,
  “ ((sublist (0) (0) (output_l)) = (@nil Z)) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= k_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ” 
  &&  “ (output_prefix_129 k_pre min 0 output_l ) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (IntArray.undef_seg data 0 k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
).

Definition minPath_entail_wit_13_3 := 
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (y >= (n_pre - 1 ))) (PreH2 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH3 : (0 <= min)) (PreH4 : (min = (n_pre * n_pre ))) (PreH5 : (0 <= x)) (PreH6 : (x < n_pre)) (PreH7 : (0 <= (y - 1 ))) (PreH8 : ((y - 1 ) < (Zlength ((Znth (x) (rows) ((@nil Z))))))) (PreH9 : (0 <= n_pre)) (PreH10 : (n_pre <= 100)) (PreH11 : (1 <= k_pre)) (PreH12 : (k_pre < INT_MAX)) (PreH13 : ((Zlength (rows)) = n_pre)) (PreH14 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH15 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  EX (data: Z)  (output_l: (@list Z))  (out: Z) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= k_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ” 
  &&  “ (output_prefix_129 k_pre (Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) 0 output_l ) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (IntArray.seg data 0 0 (sublist (0) (0) (output_l)) )
  **  (IntArray.undef_seg data 0 k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
) \/
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (y >= (n_pre - 1 ))) (PreH2 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH3 : (0 <= min)) (PreH4 : (min = (n_pre * n_pre ))) (PreH5 : (0 <= x)) (PreH6 : (x < n_pre)) (PreH7 : (0 <= (y - 1 ))) (PreH8 : ((y - 1 ) < (Zlength ((Znth (x) (rows) ((@nil Z))))))) (PreH9 : (0 <= n_pre)) (PreH10 : (n_pre <= 100)) (PreH11 : (1 <= k_pre)) (PreH12 : (k_pre < INT_MAX)) (PreH13 : ((Zlength (rows)) = n_pre)) (PreH14 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH15 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  EX (data: Z)  (output_l: (@list Z))  (out: Z) ,
  “ ((sublist (0) (0) (output_l)) = (@nil Z)) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= k_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ” 
  &&  “ (output_prefix_129 k_pre (Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) 0 output_l ) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (IntArray.undef_seg data 0 k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
).

Definition minPath_entail_wit_13_4 := 
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (y >= (n_pre - 1 ))) (PreH2 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) >= min)) (PreH3 : (0 <= min)) (PreH4 : (min = (n_pre * n_pre ))) (PreH5 : (0 <= x)) (PreH6 : (x < n_pre)) (PreH7 : (0 <= (y - 1 ))) (PreH8 : ((y - 1 ) < (Zlength ((Znth (x) (rows) ((@nil Z))))))) (PreH9 : (0 <= n_pre)) (PreH10 : (n_pre <= 100)) (PreH11 : (1 <= k_pre)) (PreH12 : (k_pre < INT_MAX)) (PreH13 : ((Zlength (rows)) = n_pre)) (PreH14 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH15 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  EX (data: Z)  (output_l: (@list Z))  (out: Z) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= k_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ” 
  &&  “ (output_prefix_129 k_pre min 0 output_l ) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (IntArray.seg data 0 0 (sublist (0) (0) (output_l)) )
  **  (IntArray.undef_seg data 0 k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
) \/
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (y >= (n_pre - 1 ))) (PreH2 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) >= min)) (PreH3 : (0 <= min)) (PreH4 : (min = (n_pre * n_pre ))) (PreH5 : (0 <= x)) (PreH6 : (x < n_pre)) (PreH7 : (0 <= (y - 1 ))) (PreH8 : ((y - 1 ) < (Zlength ((Znth (x) (rows) ((@nil Z))))))) (PreH9 : (0 <= n_pre)) (PreH10 : (n_pre <= 100)) (PreH11 : (1 <= k_pre)) (PreH12 : (k_pre < INT_MAX)) (PreH13 : ((Zlength (rows)) = n_pre)) (PreH14 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH15 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  EX (data: Z)  (output_l: (@list Z))  (out: Z) ,
  “ ((sublist (0) (0) (output_l)) = (@nil Z)) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= k_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ” 
  &&  “ (output_prefix_129 k_pre min 0 output_l ) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (IntArray.undef_seg data 0 k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
).

Definition minPath_entail_wit_13_5 := 
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (y >= (n_pre - 1 ))) (PreH2 : (y <= 0)) (PreH3 : ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) < min)) (PreH4 : (0 <= min)) (PreH5 : (min = (n_pre * n_pre ))) (PreH6 : (0 <= (x + 1 ))) (PreH7 : ((x + 1 ) < n_pre)) (PreH8 : (0 <= y)) (PreH9 : (y < (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))))) (PreH10 : (0 <= n_pre)) (PreH11 : (n_pre <= 100)) (PreH12 : (1 <= k_pre)) (PreH13 : (k_pre < INT_MAX)) (PreH14 : ((Zlength (rows)) = n_pre)) (PreH15 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH16 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid_pre n_pre (x + 1 ) row_ptr rows )
  **  (((grid_pre + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  EX (data: Z)  (output_l: (@list Z))  (out: Z) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= k_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ” 
  &&  “ (output_prefix_129 k_pre (Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) 0 output_l ) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (IntArray.seg data 0 0 (sublist (0) (0) (output_l)) )
  **  (IntArray.undef_seg data 0 k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
) \/
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (y >= (n_pre - 1 ))) (PreH2 : (y <= 0)) (PreH3 : ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) < min)) (PreH4 : (0 <= min)) (PreH5 : (min = (n_pre * n_pre ))) (PreH6 : (0 <= (x + 1 ))) (PreH7 : ((x + 1 ) < n_pre)) (PreH8 : (0 <= y)) (PreH9 : (y < (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))))) (PreH10 : (0 <= n_pre)) (PreH11 : (n_pre <= 100)) (PreH12 : (1 <= k_pre)) (PreH13 : (k_pre < INT_MAX)) (PreH14 : ((Zlength (rows)) = n_pre)) (PreH15 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH16 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid_pre n_pre (x + 1 ) row_ptr rows )
  **  (((grid_pre + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  EX (data: Z)  (output_l: (@list Z))  (out: Z) ,
  “ ((sublist (0) (0) (output_l)) = (@nil Z)) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= k_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ” 
  &&  “ (output_prefix_129 k_pre (Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) 0 output_l ) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (IntArray.undef_seg data 0 k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
).

Definition minPath_entail_wit_13_6 := 
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (y >= (n_pre - 1 ))) (PreH2 : (y <= 0)) (PreH3 : ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) >= min)) (PreH4 : (0 <= min)) (PreH5 : (min = (n_pre * n_pre ))) (PreH6 : (0 <= (x + 1 ))) (PreH7 : ((x + 1 ) < n_pre)) (PreH8 : (0 <= y)) (PreH9 : (y < (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))))) (PreH10 : (0 <= n_pre)) (PreH11 : (n_pre <= 100)) (PreH12 : (1 <= k_pre)) (PreH13 : (k_pre < INT_MAX)) (PreH14 : ((Zlength (rows)) = n_pre)) (PreH15 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH16 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid_pre n_pre (x + 1 ) row_ptr rows )
  **  (((grid_pre + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  EX (data: Z)  (output_l: (@list Z))  (out: Z) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= k_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ” 
  &&  “ (output_prefix_129 k_pre min 0 output_l ) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (IntArray.seg data 0 0 (sublist (0) (0) (output_l)) )
  **  (IntArray.undef_seg data 0 k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
) \/
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (y >= (n_pre - 1 ))) (PreH2 : (y <= 0)) (PreH3 : ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) >= min)) (PreH4 : (0 <= min)) (PreH5 : (min = (n_pre * n_pre ))) (PreH6 : (0 <= (x + 1 ))) (PreH7 : ((x + 1 ) < n_pre)) (PreH8 : (0 <= y)) (PreH9 : (y < (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))))) (PreH10 : (0 <= n_pre)) (PreH11 : (n_pre <= 100)) (PreH12 : (1 <= k_pre)) (PreH13 : (k_pre < INT_MAX)) (PreH14 : ((Zlength (rows)) = n_pre)) (PreH15 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH16 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid_pre n_pre (x + 1 ) row_ptr rows )
  **  (((grid_pre + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  EX (data: Z)  (output_l: (@list Z))  (out: Z) ,
  “ ((sublist (0) (0) (output_l)) = (@nil Z)) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= k_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ” 
  &&  “ (output_prefix_129 k_pre min 0 output_l ) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (IntArray.undef_seg data 0 k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
).

Definition minPath_entail_wit_13_7 := 
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (y >= (n_pre - 1 ))) (PreH2 : (y <= 0)) (PreH3 : (x >= (n_pre - 1 ))) (PreH4 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) < min)) (PreH5 : (0 <= min)) (PreH6 : (min = (n_pre * n_pre ))) (PreH7 : (0 <= x)) (PreH8 : ((x - 1 ) < n_pre)) (PreH9 : (0 <= y)) (PreH10 : (y < (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))))) (PreH11 : (0 <= n_pre)) (PreH12 : (n_pre <= 100)) (PreH13 : (1 <= k_pre)) (PreH14 : (k_pre < INT_MAX)) (PreH15 : ((Zlength (rows)) = n_pre)) (PreH16 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH17 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid_pre n_pre (x - 1 ) row_ptr rows )
  **  (((grid_pre + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  EX (data: Z)  (output_l: (@list Z))  (out: Z) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= k_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ” 
  &&  “ (output_prefix_129 k_pre (Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) 0 output_l ) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (IntArray.seg data 0 0 (sublist (0) (0) (output_l)) )
  **  (IntArray.undef_seg data 0 k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
) \/
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (y >= (n_pre - 1 ))) (PreH2 : (y <= 0)) (PreH3 : (x >= (n_pre - 1 ))) (PreH4 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) < min)) (PreH5 : (0 <= min)) (PreH6 : (min = (n_pre * n_pre ))) (PreH7 : (0 <= x)) (PreH8 : ((x - 1 ) < n_pre)) (PreH9 : (0 <= y)) (PreH10 : (y < (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))))) (PreH11 : (0 <= n_pre)) (PreH12 : (n_pre <= 100)) (PreH13 : (1 <= k_pre)) (PreH14 : (k_pre < INT_MAX)) (PreH15 : ((Zlength (rows)) = n_pre)) (PreH16 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH17 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid_pre n_pre (x - 1 ) row_ptr rows )
  **  (((grid_pre + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  EX (data: Z)  (output_l: (@list Z))  (out: Z) ,
  “ ((sublist (0) (0) (output_l)) = (@nil Z)) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= k_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ” 
  &&  “ (output_prefix_129 k_pre (Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) 0 output_l ) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (IntArray.undef_seg data 0 k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
).

Definition minPath_entail_wit_13_8 := 
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (y >= (n_pre - 1 ))) (PreH2 : (y <= 0)) (PreH3 : (x >= (n_pre - 1 ))) (PreH4 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) >= min)) (PreH5 : (0 <= min)) (PreH6 : (min = (n_pre * n_pre ))) (PreH7 : (0 <= x)) (PreH8 : ((x - 1 ) < n_pre)) (PreH9 : (0 <= y)) (PreH10 : (y < (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))))) (PreH11 : (0 <= n_pre)) (PreH12 : (n_pre <= 100)) (PreH13 : (1 <= k_pre)) (PreH14 : (k_pre < INT_MAX)) (PreH15 : ((Zlength (rows)) = n_pre)) (PreH16 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH17 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid_pre n_pre (x - 1 ) row_ptr rows )
  **  (((grid_pre + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  EX (data: Z)  (output_l: (@list Z))  (out: Z) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= k_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ” 
  &&  “ (output_prefix_129 k_pre min 0 output_l ) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (IntArray.seg data 0 0 (sublist (0) (0) (output_l)) )
  **  (IntArray.undef_seg data 0 k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
) \/
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (y >= (n_pre - 1 ))) (PreH2 : (y <= 0)) (PreH3 : (x >= (n_pre - 1 ))) (PreH4 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) >= min)) (PreH5 : (0 <= min)) (PreH6 : (min = (n_pre * n_pre ))) (PreH7 : (0 <= x)) (PreH8 : ((x - 1 ) < n_pre)) (PreH9 : (0 <= y)) (PreH10 : (y < (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))))) (PreH11 : (0 <= n_pre)) (PreH12 : (n_pre <= 100)) (PreH13 : (1 <= k_pre)) (PreH14 : (k_pre < INT_MAX)) (PreH15 : ((Zlength (rows)) = n_pre)) (PreH16 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH17 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid_pre n_pre (x - 1 ) row_ptr rows )
  **  (((grid_pre + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  EX (data: Z)  (output_l: (@list Z))  (out: Z) ,
  “ ((sublist (0) (0) (output_l)) = (@nil Z)) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= k_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ” 
  &&  “ (output_prefix_129 k_pre min 0 output_l ) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (IntArray.undef_seg data 0 k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
).

Definition minPath_entail_wit_13_9 := 
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (x: Z) (y: Z) (data: Z)  __default__List_Z (PreH1 : (y >= (n_pre - 1 ))) (PreH2 : (y <= 0)) (PreH3 : (x >= (n_pre - 1 ))) (PreH4 : (x <= 0)) (PreH5 : (0 <= (n_pre * n_pre ))) (PreH6 : ((n_pre * n_pre ) = (n_pre * n_pre ))) (PreH7 : (y <= INT_MAX)) (PreH8 : (x <= INT_MAX)) (PreH9 : (k_pre <= INT_MAX)) (PreH10 : (y >= INT_MIN)) (PreH11 : (x >= INT_MIN)) (PreH12 : (k_pre >= INT_MIN)) (PreH13 : (0 <= n_pre)) (PreH14 : (n_pre <= 100)) (PreH15 : (1 <= k_pre)) (PreH16 : (k_pre < INT_MAX)) (PreH17 : (0 <= x)) (PreH18 : (x < n_pre)) (PreH19 : (0 <= y)) (PreH20 : (y < n_pre)) (PreH21 : ((Zlength (rows)) = n_pre)) (PreH22 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH23 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntPtrArray2.full grid_pre n_pre rows )
  **  (IntArray.undef_full data k_pre )
|--
  EX (output_l: (@list Z))  (out: Z) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= k_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ” 
  &&  “ (output_prefix_129 k_pre (n_pre * n_pre ) 0 output_l ) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
  **  (IntArray.seg data 0 0 (sublist (0) (0) (output_l)) )
  **  (IntArray.undef_seg data 0 k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
) \/
(
forall (k_pre: Z) (n_pre: Z) (rows: (@list (@list Z))) (x: Z) (y: Z)  __default__List_Z (PreH1 : (y >= (n_pre - 1 ))) (PreH2 : (y <= 0)) (PreH3 : (x >= (n_pre - 1 ))) (PreH4 : (x <= 0)) (PreH5 : (0 <= (n_pre * n_pre ))) (PreH6 : (y <= INT_MAX)) (PreH7 : (x <= INT_MAX)) (PreH8 : (k_pre <= INT_MAX)) (PreH9 : (y >= INT_MIN)) (PreH10 : (x >= INT_MIN)) (PreH11 : (k_pre >= INT_MIN)) (PreH12 : (0 <= n_pre)) (PreH13 : (n_pre <= 100)) (PreH14 : (1 <= k_pre)) (PreH15 : (k_pre < INT_MAX)) (PreH16 : (0 <= x)) (PreH17 : (x < n_pre)) (PreH18 : (0 <= y)) (PreH19 : (y < n_pre)) (PreH20 : ((Zlength (rows)) = n_pre)) (PreH21 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH22 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  TT && emp 
|--
  EX (output_l: (@list Z))  (out: Z) ,
  “ ((sublist (0) (0) (output_l)) = (@nil Z)) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= k_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ” 
  &&  “ (output_prefix_129 k_pre (n_pre * n_pre ) 0 output_l ) ”
  &&  ((( &( "out" ) )) # Ptr  |-> out)
).

Definition minPath_entail_wit_14_1 := 
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (data: Z) (min: Z) (output_l_2: (@list Z)) (y: Z) (x: Z) (out: Z) (t: Z)  __default__List_Z (PreH1 : ((t % ( 2 ) ) = 0)) (PreH2 : (t < k_pre)) (PreH3 : (0 <= t)) (PreH4 : (t <= k_pre)) (PreH5 : (0 <= n_pre)) (PreH6 : (n_pre <= 100)) (PreH7 : (1 <= k_pre)) (PreH8 : (k_pre < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (0 <= x)) (PreH11 : (x < n_pre)) (PreH12 : (0 <= y)) (PreH13 : (y < n_pre)) (PreH14 : ((Zlength (rows)) = n_pre)) (PreH15 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH16 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH17 : (output_prefix_129 k_pre min t output_l_2 )) ,
  (IntArray.seg data 0 (t + 1 ) (app ((sublist (0) (t) (output_l_2))) ((cons (1) ((@nil Z))))) )
  **  (IntArray.undef_seg data (t + 1 ) k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
|--
  EX (output_l: (@list Z)) ,
  “ (0 <= (t + 1 )) ” 
  &&  “ ((t + 1 ) <= k_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ” 
  &&  “ (output_prefix_129 k_pre min (t + 1 ) output_l ) ”
  &&  (IntArray.seg data 0 (t + 1 ) (sublist (0) ((t + 1 )) (output_l)) )
  **  (IntArray.undef_seg data (t + 1 ) k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
) \/
(
forall (k_pre: Z) (n_pre: Z) (rows: (@list (@list Z))) (min: Z) (output_l_2: (@list Z)) (y: Z) (x: Z) (out: Z) (t: Z)  __default__List_Z (PreH1 : ((t % ( 2 ) ) = 0)) (PreH2 : (t < k_pre)) (PreH3 : (0 <= t)) (PreH4 : (t <= k_pre)) (PreH5 : (0 <= n_pre)) (PreH6 : (n_pre <= 100)) (PreH7 : (1 <= k_pre)) (PreH8 : (k_pre < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (0 <= x)) (PreH11 : (x < n_pre)) (PreH12 : (0 <= y)) (PreH13 : (y < n_pre)) (PreH14 : ((Zlength (rows)) = n_pre)) (PreH15 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH16 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH17 : (output_prefix_129 k_pre min t output_l_2 )) ,
  TT && emp 
|--
  EX (output_l: (@list Z)) ,
  “ ((app ((sublist (0) (t) (output_l_2))) ((cons (1) ((@nil Z))))) = (sublist (0) ((t + 1 )) (output_l))) ” 
  &&  “ (0 <= (t + 1 )) ” 
  &&  “ ((t + 1 ) <= k_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ” 
  &&  “ (output_prefix_129 k_pre min (t + 1 ) output_l ) ”
  &&  emp
).

Definition minPath_entail_wit_14_2 := 
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (data: Z) (min: Z) (output_l_2: (@list Z)) (y: Z) (x: Z) (out: Z) (t: Z)  __default__List_Z (PreH1 : ((t % ( 2 ) ) <> 0)) (PreH2 : (t < k_pre)) (PreH3 : (0 <= t)) (PreH4 : (t <= k_pre)) (PreH5 : (0 <= n_pre)) (PreH6 : (n_pre <= 100)) (PreH7 : (1 <= k_pre)) (PreH8 : (k_pre < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (0 <= x)) (PreH11 : (x < n_pre)) (PreH12 : (0 <= y)) (PreH13 : (y < n_pre)) (PreH14 : ((Zlength (rows)) = n_pre)) (PreH15 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH16 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH17 : (output_prefix_129 k_pre min t output_l_2 )) ,
  (IntArray.seg data 0 (t + 1 ) (app ((sublist (0) (t) (output_l_2))) ((cons (min) ((@nil Z))))) )
  **  (IntArray.undef_seg data (t + 1 ) k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
|--
  EX (output_l: (@list Z)) ,
  “ (0 <= (t + 1 )) ” 
  &&  “ ((t + 1 ) <= k_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ” 
  &&  “ (output_prefix_129 k_pre min (t + 1 ) output_l ) ”
  &&  (IntArray.seg data 0 (t + 1 ) (sublist (0) ((t + 1 )) (output_l)) )
  **  (IntArray.undef_seg data (t + 1 ) k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
) \/
(
forall (k_pre: Z) (n_pre: Z) (rows: (@list (@list Z))) (min: Z) (output_l_2: (@list Z)) (y: Z) (x: Z) (out: Z) (t: Z)  __default__List_Z (PreH1 : ((t % ( 2 ) ) <> 0)) (PreH2 : (t < k_pre)) (PreH3 : (0 <= t)) (PreH4 : (t <= k_pre)) (PreH5 : (0 <= n_pre)) (PreH6 : (n_pre <= 100)) (PreH7 : (1 <= k_pre)) (PreH8 : (k_pre < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (0 <= x)) (PreH11 : (x < n_pre)) (PreH12 : (0 <= y)) (PreH13 : (y < n_pre)) (PreH14 : ((Zlength (rows)) = n_pre)) (PreH15 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH16 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH17 : (output_prefix_129 k_pre min t output_l_2 )) ,
  TT && emp 
|--
  EX (output_l: (@list Z)) ,
  “ ((app ((sublist (0) (t) (output_l_2))) ((cons (min) ((@nil Z))))) = (sublist (0) ((t + 1 )) (output_l))) ” 
  &&  “ (0 <= (t + 1 )) ” 
  &&  “ ((t + 1 ) <= k_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ” 
  &&  “ (output_prefix_129 k_pre min (t + 1 ) output_l ) ”
  &&  emp
).

Definition minPath_return_wit_1 := 
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (data_2: Z) (min: Z) (output_l_2: (@list Z)) (y: Z) (x: Z) (out: Z) (t: Z)  __default__List_Z (PreH1 : (t >= k_pre)) (PreH2 : (0 <= t)) (PreH3 : (t <= k_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre <= 100)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (0 <= x)) (PreH10 : (x < n_pre)) (PreH11 : (0 <= y)) (PreH12 : (y < n_pre)) (PreH13 : ((Zlength (rows)) = n_pre)) (PreH14 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH15 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH16 : (output_prefix_129 k_pre min t output_l_2 )) ,
  (IntArray.seg data_2 0 t (sublist (0) (t) (output_l_2)) )
  **  (IntArray.undef_seg data_2 t k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
|--
  EX (data: Z)  (output_l: (@list Z))  (minv: Z) ,
  “ (out <> 0) ” 
  &&  “ (1 <= minv) ” 
  &&  “ (minv <= (n_pre * n_pre )) ” 
  &&  “ (problem_129_spec_z rows k_pre output_l ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntPtrArray2.full grid_pre n_pre rows )
  **  (IntArray.full data k_pre output_l )
) \/
(
forall (k_pre: Z) (n_pre: Z) (rows: (@list (@list Z))) (data_2: Z) (min: Z) (output_l_2: (@list Z)) (y: Z) (x: Z) (out: Z) (t: Z)  __default__List_Z (PreH1 : (t >= k_pre)) (PreH2 : (0 <= t)) (PreH3 : (t <= k_pre)) (PreH4 : (0 <= n_pre)) (PreH5 : (n_pre <= 100)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (0 <= x)) (PreH10 : (x < n_pre)) (PreH11 : (0 <= y)) (PreH12 : (y < n_pre)) (PreH13 : ((Zlength (rows)) = n_pre)) (PreH14 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH15 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH16 : (output_prefix_129 k_pre min t output_l_2 )) ,
  (IntArray.seg data_2 0 t (sublist (0) (t) (output_l_2)) )
|--
  EX (data: Z)  (output_l: (@list Z))  (minv: Z) ,
  “ (out <> 0) ” 
  &&  “ (1 <= minv) ” 
  &&  “ (minv <= (n_pre * n_pre )) ” 
  &&  “ (problem_129_spec_z rows k_pre output_l ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntArray.full data k_pre output_l )
).

Definition minPath_partial_solve_wit_1 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z)))  __default__List_Z (PreH1 : (2 <= n_pre)) (PreH2 : (n_pre <= 100)) (PreH3 : (1 <= k_pre)) (PreH4 : (k_pre < INT_MAX)) (PreH5 : ((n_pre * n_pre ) < INT_MAX)) (PreH6 : ((Zlength (rows)) = n_pre)) (PreH7 : (problem_129_pre_z rows k_pre )) (PreH8 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH9 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH10 : (0 <= one_x)) (PreH11 : (one_x < n_pre)) (PreH12 : (0 <= one_y)) (PreH13 : (one_y < n_pre)) (PreH14 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) ,
  (IntPtrArray2.full grid_pre n_pre rows )
|--
  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ ((n_pre * n_pre ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ (problem_129_pre_z rows k_pre ) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ” 
  &&  “ (0 <= one_x) ” 
  &&  “ (one_x < n_pre) ” 
  &&  “ (0 <= one_y) ” 
  &&  “ (one_y < n_pre) ” 
  &&  “ ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1) ”
  &&  (IntPtrArray2.full grid_pre n_pre rows )
.

Definition minPath_partial_solve_wit_2_pure := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (retval: Z)  __default__List_Z (PreH1 : (retval <> 0)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 100)) (PreH4 : (1 <= k_pre)) (PreH5 : (k_pre < INT_MAX)) (PreH6 : ((n_pre * n_pre ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n_pre)) (PreH8 : (problem_129_pre_z rows k_pre )) (PreH9 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH10 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH11 : (0 <= one_x)) (PreH12 : (one_x < n_pre)) (PreH13 : (0 <= one_y)) (PreH14 : (one_y < n_pre)) (PreH15 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) ,
  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "y" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Int  |->_)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  (IntPtrArray2.full grid_pre n_pre rows )
|--
  “ (k_pre >= 0) ” 
  &&  “ (k_pre < INT_MAX) ”
.

Definition minPath_partial_solve_wit_2_aux := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (retval: Z)  __default__List_Z (PreH1 : (retval <> 0)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 100)) (PreH4 : (1 <= k_pre)) (PreH5 : (k_pre < INT_MAX)) (PreH6 : ((n_pre * n_pre ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n_pre)) (PreH8 : (problem_129_pre_z rows k_pre )) (PreH9 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH10 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH11 : (0 <= one_x)) (PreH12 : (one_x < n_pre)) (PreH13 : (0 <= one_y)) (PreH14 : (one_y < n_pre)) (PreH15 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) ,
  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntPtrArray2.full grid_pre n_pre rows )
|--
  “ (k_pre >= 0) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ ((n_pre * n_pre ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ (problem_129_pre_z rows k_pre ) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ” 
  &&  “ (0 <= one_x) ” 
  &&  “ (one_x < n_pre) ” 
  &&  “ (0 <= one_y) ” 
  &&  “ (one_y < n_pre) ” 
  &&  “ ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntPtrArray2.full grid_pre n_pre rows )
.

Definition minPath_partial_solve_wit_2 := minPath_partial_solve_wit_2_pure -> minPath_partial_solve_wit_2_aux.

Definition minPath_partial_solve_wit_3 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (j: Z) (x: Z) (y: Z) (data: Z)  __default__List_Z (PreH1 : (0 <= i)) (PreH2 : (i < n_pre)) (PreH3 : (0 <= j)) (PreH4 : (j < (Zlength ((Znth (i) (rows) ((@nil Z))))))) (PreH5 : (0 <= n_pre)) (PreH6 : (n_pre <= 100)) (PreH7 : (1 <= k_pre)) (PreH8 : (k_pre < INT_MAX)) (PreH9 : (0 <= x)) (PreH10 : (x < n_pre)) (PreH11 : (0 <= y)) (PreH12 : (y < n_pre)) (PreH13 : ((Zlength (rows)) = n_pre)) (PreH14 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH15 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH16 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre)) ,
  (IntPtrArray2.missing_i grid_pre n_pre i row_ptr rows )
  **  (((grid_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (IntArray.undef_full data k_pre )
|--
  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < (Zlength ((Znth (i) (rows) ((@nil Z)))))) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ” 
  &&  “ ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre) ”
  &&  (((row_ptr + (j * sizeof(INT) ) )) # Int  |-> (Znth j (Znth (i) (rows) ((@nil Z))) 0))
  **  (IntArray.missing_i row_ptr j 0 (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid_pre n_pre i row_ptr rows )
  **  (((grid_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.undef_full data k_pre )
.

Definition minPath_partial_solve_wit_4 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (0 <= min)) (PreH2 : (min = (n_pre * n_pre ))) (PreH3 : (0 <= x)) (PreH4 : ((x - 1 ) < n_pre)) (PreH5 : (0 <= y)) (PreH6 : (y < (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))))) (PreH7 : (0 <= n_pre)) (PreH8 : (n_pre <= 100)) (PreH9 : (1 <= k_pre)) (PreH10 : (k_pre < INT_MAX)) (PreH11 : ((Zlength (rows)) = n_pre)) (PreH12 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH13 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntPtrArray2.missing_i grid_pre n_pre (x - 1 ) row_ptr rows )
  **  (((grid_pre + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
|--
  “ (0 <= min) ” 
  &&  “ (min = (n_pre * n_pre )) ” 
  &&  “ (0 <= x) ” 
  &&  “ ((x - 1 ) < n_pre) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z)))))) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
  &&  (((row_ptr + (y * sizeof(INT) ) )) # Int  |-> (Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0))
  **  (IntArray.missing_i row_ptr y 0 (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid_pre n_pre (x - 1 ) row_ptr rows )
  **  (((grid_pre + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
.

Definition minPath_partial_solve_wit_5 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) < min)) (PreH2 : (0 <= min)) (PreH3 : (min = (n_pre * n_pre ))) (PreH4 : (0 <= x)) (PreH5 : ((x - 1 ) < n_pre)) (PreH6 : (0 <= y)) (PreH7 : (y < (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))))) (PreH8 : (0 <= n_pre)) (PreH9 : (n_pre <= 100)) (PreH10 : (1 <= k_pre)) (PreH11 : (k_pre < INT_MAX)) (PreH12 : ((Zlength (rows)) = n_pre)) (PreH13 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH14 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid_pre n_pre (x - 1 ) row_ptr rows )
  **  (((grid_pre + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) < min) ” 
  &&  “ (0 <= min) ” 
  &&  “ (min = (n_pre * n_pre )) ” 
  &&  “ (0 <= x) ” 
  &&  “ ((x - 1 ) < n_pre) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z)))))) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
  &&  (((row_ptr + (y * sizeof(INT) ) )) # Int  |-> (Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0))
  **  (IntArray.missing_i row_ptr y 0 (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid_pre n_pre (x - 1 ) row_ptr rows )
  **  (((grid_pre + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
.

Definition minPath_partial_solve_wit_6 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (0 <= min)) (PreH2 : (min = (n_pre * n_pre ))) (PreH3 : (0 <= (x + 1 ))) (PreH4 : ((x + 1 ) < n_pre)) (PreH5 : (0 <= y)) (PreH6 : (y < (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))))) (PreH7 : (0 <= n_pre)) (PreH8 : (n_pre <= 100)) (PreH9 : (1 <= k_pre)) (PreH10 : (k_pre < INT_MAX)) (PreH11 : ((Zlength (rows)) = n_pre)) (PreH12 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH13 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntPtrArray2.missing_i grid_pre n_pre (x + 1 ) row_ptr rows )
  **  (((grid_pre + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
|--
  “ (0 <= min) ” 
  &&  “ (min = (n_pre * n_pre )) ” 
  &&  “ (0 <= (x + 1 )) ” 
  &&  “ ((x + 1 ) < n_pre) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z)))))) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
  &&  (((row_ptr + (y * sizeof(INT) ) )) # Int  |-> (Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0))
  **  (IntArray.missing_i row_ptr y 0 (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid_pre n_pre (x + 1 ) row_ptr rows )
  **  (((grid_pre + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
.

Definition minPath_partial_solve_wit_7 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) < min)) (PreH2 : (0 <= min)) (PreH3 : (min = (n_pre * n_pre ))) (PreH4 : (0 <= (x + 1 ))) (PreH5 : ((x + 1 ) < n_pre)) (PreH6 : (0 <= y)) (PreH7 : (y < (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))))) (PreH8 : (0 <= n_pre)) (PreH9 : (n_pre <= 100)) (PreH10 : (1 <= k_pre)) (PreH11 : (k_pre < INT_MAX)) (PreH12 : ((Zlength (rows)) = n_pre)) (PreH13 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH14 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid_pre n_pre (x + 1 ) row_ptr rows )
  **  (((grid_pre + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) < min) ” 
  &&  “ (0 <= min) ” 
  &&  “ (min = (n_pre * n_pre )) ” 
  &&  “ (0 <= (x + 1 )) ” 
  &&  “ ((x + 1 ) < n_pre) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z)))))) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
  &&  (((row_ptr + (y * sizeof(INT) ) )) # Int  |-> (Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0))
  **  (IntArray.missing_i row_ptr y 0 (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid_pre n_pre (x + 1 ) row_ptr rows )
  **  (((grid_pre + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
.

Definition minPath_partial_solve_wit_8 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (0 <= min)) (PreH2 : (min = (n_pre * n_pre ))) (PreH3 : (0 <= x)) (PreH4 : (x < n_pre)) (PreH5 : (0 <= (y - 1 ))) (PreH6 : ((y - 1 ) < (Zlength ((Znth (x) (rows) ((@nil Z))))))) (PreH7 : (0 <= n_pre)) (PreH8 : (n_pre <= 100)) (PreH9 : (1 <= k_pre)) (PreH10 : (k_pre < INT_MAX)) (PreH11 : ((Zlength (rows)) = n_pre)) (PreH12 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH13 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
|--
  “ (0 <= min) ” 
  &&  “ (min = (n_pre * n_pre )) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= (y - 1 )) ” 
  &&  “ ((y - 1 ) < (Zlength ((Znth (x) (rows) ((@nil Z)))))) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
  &&  (((row_ptr + ((y - 1 ) * sizeof(INT) ) )) # Int  |-> (Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0))
  **  (IntArray.missing_i row_ptr (y - 1 ) 0 (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
.

Definition minPath_partial_solve_wit_9 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH2 : (0 <= min)) (PreH3 : (min = (n_pre * n_pre ))) (PreH4 : (0 <= x)) (PreH5 : (x < n_pre)) (PreH6 : (0 <= (y - 1 ))) (PreH7 : ((y - 1 ) < (Zlength ((Znth (x) (rows) ((@nil Z))))))) (PreH8 : (0 <= n_pre)) (PreH9 : (n_pre <= 100)) (PreH10 : (1 <= k_pre)) (PreH11 : (k_pre < INT_MAX)) (PreH12 : ((Zlength (rows)) = n_pre)) (PreH13 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH14 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min) ” 
  &&  “ (0 <= min) ” 
  &&  “ (min = (n_pre * n_pre )) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= (y - 1 )) ” 
  &&  “ ((y - 1 ) < (Zlength ((Znth (x) (rows) ((@nil Z)))))) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
  &&  (((row_ptr + ((y - 1 ) * sizeof(INT) ) )) # Int  |-> (Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0))
  **  (IntArray.missing_i row_ptr (y - 1 ) 0 (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
.

Definition minPath_partial_solve_wit_10 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (0 <= min)) (PreH2 : (min = (n_pre * n_pre ))) (PreH3 : (0 <= x)) (PreH4 : (x < n_pre)) (PreH5 : (0 <= (y + 1 ))) (PreH6 : ((y + 1 ) < (Zlength ((Znth (x) (rows) ((@nil Z))))))) (PreH7 : (0 <= n_pre)) (PreH8 : (n_pre <= 100)) (PreH9 : (1 <= k_pre)) (PreH10 : (k_pre < INT_MAX)) (PreH11 : ((Zlength (rows)) = n_pre)) (PreH12 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH13 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
|--
  “ (0 <= min) ” 
  &&  “ (min = (n_pre * n_pre )) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= (y + 1 )) ” 
  &&  “ ((y + 1 ) < (Zlength ((Znth (x) (rows) ((@nil Z)))))) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
  &&  (((row_ptr + ((y + 1 ) * sizeof(INT) ) )) # Int  |-> (Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0))
  **  (IntArray.missing_i row_ptr (y + 1 ) 0 (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
.

Definition minPath_partial_solve_wit_11 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (min: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : ((Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH2 : (0 <= min)) (PreH3 : (min = (n_pre * n_pre ))) (PreH4 : (0 <= x)) (PreH5 : (x < n_pre)) (PreH6 : (0 <= (y + 1 ))) (PreH7 : ((y + 1 ) < (Zlength ((Znth (x) (rows) ((@nil Z))))))) (PreH8 : (0 <= n_pre)) (PreH9 : (n_pre <= 100)) (PreH10 : (1 <= k_pre)) (PreH11 : (k_pre < INT_MAX)) (PreH12 : ((Zlength (rows)) = n_pre)) (PreH13 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH14 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) ,
  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min) ” 
  &&  “ (0 <= min) ” 
  &&  “ (min = (n_pre * n_pre )) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= (y + 1 )) ” 
  &&  “ ((y + 1 ) < (Zlength ((Znth (x) (rows) ((@nil Z)))))) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
  &&  (((row_ptr + ((y + 1 ) * sizeof(INT) ) )) # Int  |-> (Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0))
  **  (IntArray.missing_i row_ptr (y + 1 ) 0 (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
.

Definition minPath_partial_solve_wit_12 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (data: Z) (min: Z) (output_l: (@list Z)) (y: Z) (x: Z) (out: Z) (t: Z)  __default__List_Z (PreH1 : ((t % ( 2 ) ) = 0)) (PreH2 : (t < k_pre)) (PreH3 : (0 <= t)) (PreH4 : (t <= k_pre)) (PreH5 : (0 <= n_pre)) (PreH6 : (n_pre <= 100)) (PreH7 : (1 <= k_pre)) (PreH8 : (k_pre < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (0 <= x)) (PreH11 : (x < n_pre)) (PreH12 : (0 <= y)) (PreH13 : (y < n_pre)) (PreH14 : ((Zlength (rows)) = n_pre)) (PreH15 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH16 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH17 : (output_prefix_129 k_pre min t output_l )) ,
  (IntArray.seg data 0 t (sublist (0) (t) (output_l)) )
  **  (IntArray.undef_seg data t k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
|--
  “ ((t % ( 2 ) ) = 0) ” 
  &&  “ (t < k_pre) ” 
  &&  “ (0 <= t) ” 
  &&  “ (t <= k_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ” 
  &&  “ (output_prefix_129 k_pre min t output_l ) ”
  &&  (((data + (t * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg data (t + 1 ) k_pre )
  **  (IntArray.seg data 0 t (sublist (0) (t) (output_l)) )
  **  (IntPtrArray2.full grid_pre n_pre rows )
.

Definition minPath_partial_solve_wit_13 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (data: Z) (min: Z) (output_l: (@list Z)) (y: Z) (x: Z) (out: Z) (t: Z)  __default__List_Z (PreH1 : ((t % ( 2 ) ) <> 0)) (PreH2 : (t < k_pre)) (PreH3 : (0 <= t)) (PreH4 : (t <= k_pre)) (PreH5 : (0 <= n_pre)) (PreH6 : (n_pre <= 100)) (PreH7 : (1 <= k_pre)) (PreH8 : (k_pre < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (0 <= x)) (PreH11 : (x < n_pre)) (PreH12 : (0 <= y)) (PreH13 : (y < n_pre)) (PreH14 : ((Zlength (rows)) = n_pre)) (PreH15 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH16 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH17 : (output_prefix_129 k_pre min t output_l )) ,
  (IntArray.seg data 0 t (sublist (0) (t) (output_l)) )
  **  (IntArray.undef_seg data t k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
|--
  “ ((t % ( 2 ) ) <> 0) ” 
  &&  “ (t < k_pre) ” 
  &&  “ (0 <= t) ” 
  &&  “ (t <= k_pre) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ” 
  &&  “ (output_prefix_129 k_pre min t output_l ) ”
  &&  (((data + (t * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg data (t + 1 ) k_pre )
  **  (IntArray.seg data 0 t (sublist (0) (t) (output_l)) )
  **  (IntPtrArray2.full grid_pre n_pre rows )
.

Module Type VC_Correct.

Include int_ptr_array2_Strategy_Correct.
Include int_array_Strategy_Correct.

Axiom proof_of_minPath_safety_wit_1 : minPath_safety_wit_1.
Axiom proof_of_minPath_safety_wit_2 : minPath_safety_wit_2.
Axiom proof_of_minPath_safety_wit_3 : minPath_safety_wit_3.
Axiom proof_of_minPath_safety_wit_4 : minPath_safety_wit_4.
Axiom proof_of_minPath_safety_wit_5 : minPath_safety_wit_5.
Axiom proof_of_minPath_safety_wit_6 : minPath_safety_wit_6.
Axiom proof_of_minPath_safety_wit_7 : minPath_safety_wit_7.
Axiom proof_of_minPath_safety_wit_8 : minPath_safety_wit_8.
Axiom proof_of_minPath_safety_wit_9 : minPath_safety_wit_9.
Axiom proof_of_minPath_safety_wit_10 : minPath_safety_wit_10.
Axiom proof_of_minPath_safety_wit_11 : minPath_safety_wit_11.
Axiom proof_of_minPath_safety_wit_12 : minPath_safety_wit_12.
Axiom proof_of_minPath_safety_wit_13 : minPath_safety_wit_13.
Axiom proof_of_minPath_safety_wit_14 : minPath_safety_wit_14.
Axiom proof_of_minPath_safety_wit_15 : minPath_safety_wit_15.
Axiom proof_of_minPath_safety_wit_16 : minPath_safety_wit_16.
Axiom proof_of_minPath_safety_wit_17 : minPath_safety_wit_17.
Axiom proof_of_minPath_safety_wit_18 : minPath_safety_wit_18.
Axiom proof_of_minPath_safety_wit_19 : minPath_safety_wit_19.
Axiom proof_of_minPath_safety_wit_20 : minPath_safety_wit_20.
Axiom proof_of_minPath_safety_wit_21 : minPath_safety_wit_21.
Axiom proof_of_minPath_safety_wit_22 : minPath_safety_wit_22.
Axiom proof_of_minPath_safety_wit_23 : minPath_safety_wit_23.
Axiom proof_of_minPath_safety_wit_24 : minPath_safety_wit_24.
Axiom proof_of_minPath_safety_wit_25 : minPath_safety_wit_25.
Axiom proof_of_minPath_safety_wit_26 : minPath_safety_wit_26.
Axiom proof_of_minPath_safety_wit_27 : minPath_safety_wit_27.
Axiom proof_of_minPath_safety_wit_28 : minPath_safety_wit_28.
Axiom proof_of_minPath_safety_wit_29 : minPath_safety_wit_29.
Axiom proof_of_minPath_safety_wit_30 : minPath_safety_wit_30.
Axiom proof_of_minPath_safety_wit_31 : minPath_safety_wit_31.
Axiom proof_of_minPath_safety_wit_32 : minPath_safety_wit_32.
Axiom proof_of_minPath_safety_wit_33 : minPath_safety_wit_33.
Axiom proof_of_minPath_safety_wit_34 : minPath_safety_wit_34.
Axiom proof_of_minPath_safety_wit_35 : minPath_safety_wit_35.
Axiom proof_of_minPath_safety_wit_36 : minPath_safety_wit_36.
Axiom proof_of_minPath_safety_wit_37 : minPath_safety_wit_37.
Axiom proof_of_minPath_safety_wit_38 : minPath_safety_wit_38.
Axiom proof_of_minPath_safety_wit_39 : minPath_safety_wit_39.
Axiom proof_of_minPath_safety_wit_40 : minPath_safety_wit_40.
Axiom proof_of_minPath_safety_wit_41 : minPath_safety_wit_41.
Axiom proof_of_minPath_safety_wit_42 : minPath_safety_wit_42.
Axiom proof_of_minPath_safety_wit_43 : minPath_safety_wit_43.
Axiom proof_of_minPath_safety_wit_44 : minPath_safety_wit_44.
Axiom proof_of_minPath_safety_wit_45 : minPath_safety_wit_45.
Axiom proof_of_minPath_safety_wit_46 : minPath_safety_wit_46.
Axiom proof_of_minPath_safety_wit_47 : minPath_safety_wit_47.
Axiom proof_of_minPath_safety_wit_48 : minPath_safety_wit_48.
Axiom proof_of_minPath_safety_wit_49 : minPath_safety_wit_49.
Axiom proof_of_minPath_safety_wit_50 : minPath_safety_wit_50.
Axiom proof_of_minPath_safety_wit_51 : minPath_safety_wit_51.
Axiom proof_of_minPath_safety_wit_52 : minPath_safety_wit_52.
Axiom proof_of_minPath_safety_wit_53 : minPath_safety_wit_53.
Axiom proof_of_minPath_safety_wit_54 : minPath_safety_wit_54.
Axiom proof_of_minPath_safety_wit_55 : minPath_safety_wit_55.
Axiom proof_of_minPath_safety_wit_56 : minPath_safety_wit_56.
Axiom proof_of_minPath_safety_wit_57 : minPath_safety_wit_57.
Axiom proof_of_minPath_safety_wit_58 : minPath_safety_wit_58.
Axiom proof_of_minPath_safety_wit_59 : minPath_safety_wit_59.
Axiom proof_of_minPath_safety_wit_60 : minPath_safety_wit_60.
Axiom proof_of_minPath_safety_wit_61 : minPath_safety_wit_61.
Axiom proof_of_minPath_safety_wit_62 : minPath_safety_wit_62.
Axiom proof_of_minPath_safety_wit_63 : minPath_safety_wit_63.
Axiom proof_of_minPath_safety_wit_64 : minPath_safety_wit_64.
Axiom proof_of_minPath_safety_wit_65 : minPath_safety_wit_65.
Axiom proof_of_minPath_safety_wit_66 : minPath_safety_wit_66.
Axiom proof_of_minPath_safety_wit_67 : minPath_safety_wit_67.
Axiom proof_of_minPath_safety_wit_68 : minPath_safety_wit_68.
Axiom proof_of_minPath_entail_wit_1 : minPath_entail_wit_1.
Axiom proof_of_minPath_entail_wit_2 : minPath_entail_wit_2.
Axiom proof_of_minPath_entail_wit_3 : minPath_entail_wit_3.
Axiom proof_of_minPath_entail_wit_4_1 : minPath_entail_wit_4_1.
Axiom proof_of_minPath_entail_wit_4_2 : minPath_entail_wit_4_2.
Axiom proof_of_minPath_entail_wit_5 : minPath_entail_wit_5.
Axiom proof_of_minPath_entail_wit_6 : minPath_entail_wit_6.
Axiom proof_of_minPath_entail_wit_7 : minPath_entail_wit_7.
Axiom proof_of_minPath_entail_wit_8 : minPath_entail_wit_8.
Axiom proof_of_minPath_entail_wit_9 : minPath_entail_wit_9.
Axiom proof_of_minPath_entail_wit_10_1 : minPath_entail_wit_10_1.
Axiom proof_of_minPath_entail_wit_10_2 : minPath_entail_wit_10_2.
Axiom proof_of_minPath_entail_wit_10_3 : minPath_entail_wit_10_3.
Axiom proof_of_minPath_entail_wit_11_1 : minPath_entail_wit_11_1.
Axiom proof_of_minPath_entail_wit_11_2 : minPath_entail_wit_11_2.
Axiom proof_of_minPath_entail_wit_11_3 : minPath_entail_wit_11_3.
Axiom proof_of_minPath_entail_wit_11_4 : minPath_entail_wit_11_4.
Axiom proof_of_minPath_entail_wit_12_1 : minPath_entail_wit_12_1.
Axiom proof_of_minPath_entail_wit_12_2 : minPath_entail_wit_12_2.
Axiom proof_of_minPath_entail_wit_12_3 : minPath_entail_wit_12_3.
Axiom proof_of_minPath_entail_wit_12_4 : minPath_entail_wit_12_4.
Axiom proof_of_minPath_entail_wit_12_5 : minPath_entail_wit_12_5.
Axiom proof_of_minPath_entail_wit_12_6 : minPath_entail_wit_12_6.
Axiom proof_of_minPath_entail_wit_13_1 : minPath_entail_wit_13_1.
Axiom proof_of_minPath_entail_wit_13_2 : minPath_entail_wit_13_2.
Axiom proof_of_minPath_entail_wit_13_3 : minPath_entail_wit_13_3.
Axiom proof_of_minPath_entail_wit_13_4 : minPath_entail_wit_13_4.
Axiom proof_of_minPath_entail_wit_13_5 : minPath_entail_wit_13_5.
Axiom proof_of_minPath_entail_wit_13_6 : minPath_entail_wit_13_6.
Axiom proof_of_minPath_entail_wit_13_7 : minPath_entail_wit_13_7.
Axiom proof_of_minPath_entail_wit_13_8 : minPath_entail_wit_13_8.
Axiom proof_of_minPath_entail_wit_13_9 : minPath_entail_wit_13_9.
Axiom proof_of_minPath_entail_wit_14_1 : minPath_entail_wit_14_1.
Axiom proof_of_minPath_entail_wit_14_2 : minPath_entail_wit_14_2.
Axiom proof_of_minPath_return_wit_1 : minPath_return_wit_1.
Axiom proof_of_minPath_partial_solve_wit_1 : minPath_partial_solve_wit_1.
Axiom proof_of_minPath_partial_solve_wit_2_pure : minPath_partial_solve_wit_2_pure.
Axiom proof_of_minPath_partial_solve_wit_2 : minPath_partial_solve_wit_2.
Axiom proof_of_minPath_partial_solve_wit_3 : minPath_partial_solve_wit_3.
Axiom proof_of_minPath_partial_solve_wit_4 : minPath_partial_solve_wit_4.
Axiom proof_of_minPath_partial_solve_wit_5 : minPath_partial_solve_wit_5.
Axiom proof_of_minPath_partial_solve_wit_6 : minPath_partial_solve_wit_6.
Axiom proof_of_minPath_partial_solve_wit_7 : minPath_partial_solve_wit_7.
Axiom proof_of_minPath_partial_solve_wit_8 : minPath_partial_solve_wit_8.
Axiom proof_of_minPath_partial_solve_wit_9 : minPath_partial_solve_wit_9.
Axiom proof_of_minPath_partial_solve_wit_10 : minPath_partial_solve_wit_10.
Axiom proof_of_minPath_partial_solve_wit_11 : minPath_partial_solve_wit_11.
Axiom proof_of_minPath_partial_solve_wit_12 : minPath_partial_solve_wit_12.
Axiom proof_of_minPath_partial_solve_wit_13 : minPath_partial_solve_wit_13.

End VC_Correct.
