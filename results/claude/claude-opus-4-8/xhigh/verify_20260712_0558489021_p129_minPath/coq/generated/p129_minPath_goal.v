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
forall (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (row_ptr: Z) (out: Z) (n: Z) (k: Z) (i: Z) (y: Z) (x: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : (out <> 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : ((n * n ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n)) (PreH8 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH9 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH10 : (0 <= one_x)) (PreH11 : (one_x < n)) (PreH12 : (0 <= one_y)) (PreH13 : (one_y < n)) (PreH14 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (find_one_scan_state_129 rows n i 0 x y )) (PreH18 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n)) ,
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n i row_ptr rows )
  **  (((grid + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition minPath_safety_wit_5 := 
forall (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (grid: Z) (row_ptr: Z) (data: Z) (x: Z) (y: Z) (j: Z) (i: Z) (k: Z) (n: Z) (out: Z)  __default__List_Z (PreH1 : (j < n)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH10 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= one_x)) (PreH12 : (one_x < n)) (PreH13 : (0 <= one_y)) (PreH14 : (one_y < n)) (PreH15 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j <= n)) (PreH20 : (find_one_scan_state_129 rows n i j x y )) (PreH21 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n i row_ptr rows )
  **  (((grid + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_6 := 
forall (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (grid: Z) (row_ptr: Z) (data: Z) (x: Z) (y: Z) (j: Z) (i: Z) (k: Z) (n: Z) (out: Z)  __default__List_Z (PreH1 : ((Znth j (Znth (i) (rows) ((@nil Z))) 0) = 1)) (PreH2 : (j < n)) (PreH3 : (out <> 0)) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= k)) (PreH7 : (k < INT_MAX)) (PreH8 : ((n * n ) < INT_MAX)) (PreH9 : ((Zlength (rows)) = n)) (PreH10 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH11 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH12 : (0 <= one_x)) (PreH13 : (one_x < n)) (PreH14 : (0 <= one_y)) (PreH15 : (one_y < n)) (PreH16 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j <= n)) (PreH21 : (find_one_scan_state_129 rows n i j x y )) (PreH22 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "y" ) )) # Int  |-> j)
  **  ((( &( "x" ) )) # Int  |-> i)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n i row_ptr rows )
  **  (((grid + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition minPath_safety_wit_7 := 
forall (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (grid: Z) (row_ptr: Z) (data: Z) (x: Z) (y: Z) (j: Z) (i: Z) (k: Z) (n: Z) (out: Z)  __default__List_Z (PreH1 : ((Znth j (Znth (i) (rows) ((@nil Z))) 0) <> 1)) (PreH2 : (j < n)) (PreH3 : (out <> 0)) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= k)) (PreH7 : (k < INT_MAX)) (PreH8 : ((n * n ) < INT_MAX)) (PreH9 : ((Zlength (rows)) = n)) (PreH10 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH11 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH12 : (0 <= one_x)) (PreH13 : (one_x < n)) (PreH14 : (0 <= one_y)) (PreH15 : (one_y < n)) (PreH16 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j <= n)) (PreH21 : (find_one_scan_state_129 rows n i j x y )) (PreH22 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n i row_ptr rows )
  **  (((grid + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition minPath_safety_wit_8 := 
forall (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (out: Z) (n: Z) (k: Z) (i: Z) (y: Z) (x: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : (out <> 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : ((n * n ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n)) (PreH8 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH9 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH10 : (0 <= one_x)) (PreH11 : (one_x < n)) (PreH12 : (0 <= one_y)) (PreH13 : (one_y < n)) (PreH14 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (find_one_scan_state_129 rows n (i + 1 ) 0 x y )) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.full grid n rows )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition minPath_safety_wit_9 := 
(
forall (rows: (@list (@list Z))) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : (out <> 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : ((n * n ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n)) (PreH8 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH9 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH10 : (0 <= x)) (PreH11 : (x < n)) (PreH12 : (0 <= y)) (PreH13 : (y < n)) (PreH14 : (one_pos_z_129 rows x y )) ,
  ((( &( "min" ) )) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.full grid n rows )
|--
  “ ((n * n ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n * n )) ”
) \/
(
forall (rows: (@list (@list Z))) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : (out <> 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : ((n * n ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n)) (PreH8 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH9 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH10 : (0 <= x)) (PreH11 : (x < n)) (PreH12 : (0 <= y)) (PreH13 : (y < n)) (PreH14 : (one_pos_z_129 rows x y )) ,
  ((( &( "min" ) )) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.full grid n rows )
|--
  “ ((n * n ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n * n )) ”
).

Definition minPath_safety_wit_9_split_goal_1 := 
forall (rows: (@list (@list Z))) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : (out <> 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : ((n * n ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n)) (PreH8 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH9 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH10 : (0 <= x)) (PreH11 : (x < n)) (PreH12 : (0 <= y)) (PreH13 : (y < n)) (PreH14 : (one_pos_z_129 rows x y )) ,
  ((( &( "min" ) )) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.full grid n rows )
|--
  “ ((n * n ) <= INT_MAX) ”
.

Definition minPath_safety_wit_9_split_goal_2 := 
forall (rows: (@list (@list Z))) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : (out <> 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : ((n * n ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n)) (PreH8 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH9 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH10 : (0 <= x)) (PreH11 : (x < n)) (PreH12 : (0 <= y)) (PreH13 : (y < n)) (PreH14 : (one_pos_z_129 rows x y )) ,
  ((( &( "min" ) )) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.full grid n rows )
|--
  “ ((INT_MIN) <= (n * n )) ”
.

Definition minPath_safety_wit_10 := 
forall (rows: (@list (@list Z))) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : (out <> 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : ((n * n ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n)) (PreH8 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH9 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH10 : (0 <= x)) (PreH11 : (x < n)) (PreH12 : (0 <= y)) (PreH13 : (y < n)) (PreH14 : (one_pos_z_129 rows x y )) (PreH15 : (checked_neighbor_min_129 rows n x y 0 min )) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.full grid n rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition minPath_safety_wit_11 := 
forall (rows: (@list (@list Z))) (rp: Z) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : (out <> 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : ((n * n ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n)) (PreH8 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH9 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH10 : (0 <= x)) (PreH11 : (x < n)) (PreH12 : (0 <= y)) (PreH13 : (y < n)) (PreH14 : (0 <= (x - 1 ))) (PreH15 : ((x - 1 ) < n)) (PreH16 : (one_pos_z_129 rows x y )) (PreH17 : (checked_neighbor_min_129 rows n x y 0 min )) (PreH18 : ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n)) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n (x - 1 ) rp rows )
  **  (((grid + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> rp)
  **  (IntArray.full rp (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
|--
  “ ((x - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (x - 1 )) ”
.

Definition minPath_safety_wit_12 := 
forall (rows: (@list (@list Z))) (rp: Z) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : (out <> 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : ((n * n ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n)) (PreH8 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH9 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH10 : (0 <= x)) (PreH11 : (x < n)) (PreH12 : (0 <= y)) (PreH13 : (y < n)) (PreH14 : (0 <= (x - 1 ))) (PreH15 : ((x - 1 ) < n)) (PreH16 : (one_pos_z_129 rows x y )) (PreH17 : (checked_neighbor_min_129 rows n x y 0 min )) (PreH18 : ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n)) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n (x - 1 ) rp rows )
  **  (((grid + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> rp)
  **  (IntArray.full rp (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_13 := 
forall (rows: (@list (@list Z))) (rp: Z) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) < min)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH10 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (0 <= (x - 1 ))) (PreH16 : ((x - 1 ) < n)) (PreH17 : (one_pos_z_129 rows x y )) (PreH18 : (checked_neighbor_min_129 rows n x y 0 min )) (PreH19 : ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full rp (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n (x - 1 ) rp rows )
  **  (((grid + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> rp)
|--
  “ ((x - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (x - 1 )) ”
.

Definition minPath_safety_wit_14 := 
forall (rows: (@list (@list Z))) (rp: Z) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) < min)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH10 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (0 <= (x - 1 ))) (PreH16 : ((x - 1 ) < n)) (PreH17 : (one_pos_z_129 rows x y )) (PreH18 : (checked_neighbor_min_129 rows n x y 0 min )) (PreH19 : ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full rp (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n (x - 1 ) rp rows )
  **  (((grid + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> rp)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_15 := 
forall (rows: (@list (@list Z))) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : (out <> 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : ((n * n ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n)) (PreH8 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH9 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH10 : (0 <= x)) (PreH11 : (x < n)) (PreH12 : (0 <= y)) (PreH13 : (y < n)) (PreH14 : (one_pos_z_129 rows x y )) (PreH15 : (checked_neighbor_min_129 rows n x y 1 min )) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.full grid n rows )
|--
  “ ((n - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition minPath_safety_wit_16 := 
forall (rows: (@list (@list Z))) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : (out <> 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : ((n * n ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n)) (PreH8 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH9 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH10 : (0 <= x)) (PreH11 : (x < n)) (PreH12 : (0 <= y)) (PreH13 : (y < n)) (PreH14 : (one_pos_z_129 rows x y )) (PreH15 : (checked_neighbor_min_129 rows n x y 1 min )) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.full grid n rows )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_17 := 
forall (rows: (@list (@list Z))) (rp: Z) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : (out <> 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : ((n * n ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n)) (PreH8 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH9 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH10 : (0 <= x)) (PreH11 : (x < n)) (PreH12 : (0 <= y)) (PreH13 : (y < n)) (PreH14 : (0 <= (x + 1 ))) (PreH15 : ((x + 1 ) < n)) (PreH16 : (one_pos_z_129 rows x y )) (PreH17 : (checked_neighbor_min_129 rows n x y 1 min )) (PreH18 : ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n)) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n (x + 1 ) rp rows )
  **  (((grid + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> rp)
  **  (IntArray.full rp (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
|--
  “ ((x + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (x + 1 )) ”
.

Definition minPath_safety_wit_18 := 
forall (rows: (@list (@list Z))) (rp: Z) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : (out <> 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : ((n * n ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n)) (PreH8 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH9 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH10 : (0 <= x)) (PreH11 : (x < n)) (PreH12 : (0 <= y)) (PreH13 : (y < n)) (PreH14 : (0 <= (x + 1 ))) (PreH15 : ((x + 1 ) < n)) (PreH16 : (one_pos_z_129 rows x y )) (PreH17 : (checked_neighbor_min_129 rows n x y 1 min )) (PreH18 : ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n)) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n (x + 1 ) rp rows )
  **  (((grid + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> rp)
  **  (IntArray.full rp (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_19 := 
forall (rows: (@list (@list Z))) (rp: Z) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) < min)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH10 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (0 <= (x + 1 ))) (PreH16 : ((x + 1 ) < n)) (PreH17 : (one_pos_z_129 rows x y )) (PreH18 : (checked_neighbor_min_129 rows n x y 1 min )) (PreH19 : ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full rp (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n (x + 1 ) rp rows )
  **  (((grid + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> rp)
|--
  “ ((x + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (x + 1 )) ”
.

Definition minPath_safety_wit_20 := 
forall (rows: (@list (@list Z))) (rp: Z) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) < min)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH10 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (0 <= (x + 1 ))) (PreH16 : ((x + 1 ) < n)) (PreH17 : (one_pos_z_129 rows x y )) (PreH18 : (checked_neighbor_min_129 rows n x y 1 min )) (PreH19 : ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full rp (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n (x + 1 ) rp rows )
  **  (((grid + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> rp)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_21 := 
forall (rows: (@list (@list Z))) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : (out <> 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : ((n * n ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n)) (PreH8 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH9 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH10 : (0 <= x)) (PreH11 : (x < n)) (PreH12 : (0 <= y)) (PreH13 : (y < n)) (PreH14 : (one_pos_z_129 rows x y )) (PreH15 : (checked_neighbor_min_129 rows n x y 2 min )) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.full grid n rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition minPath_safety_wit_22 := 
forall (rows: (@list (@list Z))) (rp: Z) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : (out <> 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : ((n * n ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n)) (PreH8 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH9 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH10 : (0 <= x)) (PreH11 : (x < n)) (PreH12 : (0 <= y)) (PreH13 : (y < n)) (PreH14 : (0 < y)) (PreH15 : (one_pos_z_129 rows x y )) (PreH16 : (checked_neighbor_min_129 rows n x y 2 min )) (PreH17 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n x rp rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> rp)
  **  (IntArray.full rp (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
|--
  “ ((y - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (y - 1 )) ”
.

Definition minPath_safety_wit_23 := 
forall (rows: (@list (@list Z))) (rp: Z) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : (out <> 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : ((n * n ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n)) (PreH8 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH9 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH10 : (0 <= x)) (PreH11 : (x < n)) (PreH12 : (0 <= y)) (PreH13 : (y < n)) (PreH14 : (0 < y)) (PreH15 : (one_pos_z_129 rows x y )) (PreH16 : (checked_neighbor_min_129 rows n x y 2 min )) (PreH17 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n x rp rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> rp)
  **  (IntArray.full rp (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_24 := 
forall (rows: (@list (@list Z))) (rp: Z) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH10 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (0 < y)) (PreH16 : (one_pos_z_129 rows x y )) (PreH17 : (checked_neighbor_min_129 rows n x y 2 min )) (PreH18 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full rp (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n x rp rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> rp)
|--
  “ ((y - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (y - 1 )) ”
.

Definition minPath_safety_wit_25 := 
forall (rows: (@list (@list Z))) (rp: Z) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH10 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (0 < y)) (PreH16 : (one_pos_z_129 rows x y )) (PreH17 : (checked_neighbor_min_129 rows n x y 2 min )) (PreH18 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full rp (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n x rp rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> rp)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_26 := 
forall (rows: (@list (@list Z))) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : (out <> 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : ((n * n ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n)) (PreH8 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH9 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH10 : (0 <= x)) (PreH11 : (x < n)) (PreH12 : (0 <= y)) (PreH13 : (y < n)) (PreH14 : (one_pos_z_129 rows x y )) (PreH15 : (checked_neighbor_min_129 rows n x y 3 min )) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.full grid n rows )
|--
  “ ((n - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition minPath_safety_wit_27 := 
forall (rows: (@list (@list Z))) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : (out <> 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : ((n * n ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n)) (PreH8 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH9 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH10 : (0 <= x)) (PreH11 : (x < n)) (PreH12 : (0 <= y)) (PreH13 : (y < n)) (PreH14 : (one_pos_z_129 rows x y )) (PreH15 : (checked_neighbor_min_129 rows n x y 3 min )) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.full grid n rows )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_28 := 
forall (rows: (@list (@list Z))) (rp: Z) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : (out <> 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : ((n * n ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n)) (PreH8 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH9 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH10 : (0 <= x)) (PreH11 : (x < n)) (PreH12 : (0 <= y)) (PreH13 : (y < n)) (PreH14 : ((y + 1 ) < n)) (PreH15 : (one_pos_z_129 rows x y )) (PreH16 : (checked_neighbor_min_129 rows n x y 3 min )) (PreH17 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n x rp rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> rp)
  **  (IntArray.full rp (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
|--
  “ ((y + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (y + 1 )) ”
.

Definition minPath_safety_wit_29 := 
forall (rows: (@list (@list Z))) (rp: Z) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : (out <> 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : ((n * n ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n)) (PreH8 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH9 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH10 : (0 <= x)) (PreH11 : (x < n)) (PreH12 : (0 <= y)) (PreH13 : (y < n)) (PreH14 : ((y + 1 ) < n)) (PreH15 : (one_pos_z_129 rows x y )) (PreH16 : (checked_neighbor_min_129 rows n x y 3 min )) (PreH17 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n x rp rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> rp)
  **  (IntArray.full rp (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_30 := 
forall (rows: (@list (@list Z))) (rp: Z) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH10 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : ((y + 1 ) < n)) (PreH16 : (one_pos_z_129 rows x y )) (PreH17 : (checked_neighbor_min_129 rows n x y 3 min )) (PreH18 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full rp (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n x rp rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> rp)
|--
  “ ((y + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (y + 1 )) ”
.

Definition minPath_safety_wit_31 := 
forall (rows: (@list (@list Z))) (rp: Z) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH10 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : ((y + 1 ) < n)) (PreH16 : (one_pos_z_129 rows x y )) (PreH17 : (checked_neighbor_min_129 rows n x y 3 min )) (PreH18 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full rp (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n x rp rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> rp)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_32 := 
forall (rows: (@list (@list Z))) (out: Z) (min: Z) (n: Z) (k: Z) (y: Z) (x: Z) (data: Z) (grid: Z) (PreH1 : (out <> 0)) (PreH2 : (1 <= min)) (PreH3 : (min <= (n * n ))) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : (min_neighbor_state_129 rows n x y min )) ,
  ((( &( "t" ) )) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.full grid n rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition minPath_safety_wit_33 := 
forall (rows: (@list (@list Z))) (grid: Z) (data: Z) (output: (@list Z)) (t: Z) (x: Z) (y: Z) (k: Z) (n: Z) (min: Z) (out: Z) (PreH1 : (t < k)) (PreH2 : (out <> 0)) (PreH3 : (1 <= min)) (PreH4 : (min <= (n * n ))) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : (min_neighbor_state_129 rows n x y min )) (PreH8 : (0 <= t)) (PreH9 : (t <= k)) (PreH10 : (output_prefix_129 k min t output )) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.seg data 0 t output )
  **  (IntArray.undef_seg data t k )
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.full grid n rows )
|--
  “ ((t <> (INT_MIN)) \/ (2 <> (-1))) ” 
  &&  “ (2 <> 0) ”
.

Definition minPath_safety_wit_34 := 
forall (rows: (@list (@list Z))) (grid: Z) (data: Z) (output: (@list Z)) (t: Z) (x: Z) (y: Z) (k: Z) (n: Z) (min: Z) (out: Z) (PreH1 : (t < k)) (PreH2 : (out <> 0)) (PreH3 : (1 <= min)) (PreH4 : (min <= (n * n ))) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : (min_neighbor_state_129 rows n x y min )) (PreH8 : (0 <= t)) (PreH9 : (t <= k)) (PreH10 : (output_prefix_129 k min t output )) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.seg data 0 t output )
  **  (IntArray.undef_seg data t k )
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.full grid n rows )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition minPath_safety_wit_35 := 
forall (rows: (@list (@list Z))) (grid: Z) (data: Z) (output: (@list Z)) (t: Z) (x: Z) (y: Z) (k: Z) (n: Z) (min: Z) (out: Z) (PreH1 : (t < k)) (PreH2 : (out <> 0)) (PreH3 : (1 <= min)) (PreH4 : (min <= (n * n ))) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : (min_neighbor_state_129 rows n x y min )) (PreH8 : (0 <= t)) (PreH9 : (t <= k)) (PreH10 : (output_prefix_129 k min t output )) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.seg data 0 t output )
  **  (IntArray.undef_seg data t k )
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.full grid n rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition minPath_safety_wit_36 := 
forall (rows: (@list (@list Z))) (grid: Z) (data: Z) (output: (@list Z)) (t: Z) (x: Z) (y: Z) (k: Z) (n: Z) (min: Z) (out: Z) (PreH1 : ((t % ( 2 ) ) = 0)) (PreH2 : (t < k)) (PreH3 : (out <> 0)) (PreH4 : (1 <= min)) (PreH5 : (min <= (n * n ))) (PreH6 : (1 <= k)) (PreH7 : (k < INT_MAX)) (PreH8 : (min_neighbor_state_129 rows n x y min )) (PreH9 : (0 <= t)) (PreH10 : (t <= k)) (PreH11 : (output_prefix_129 k min t output )) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.seg data 0 t output )
  **  (IntArray.undef_seg data t k )
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.full grid n rows )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_37 := 
forall (rows: (@list (@list Z))) (grid: Z) (data: Z) (output: (@list Z)) (t: Z) (x: Z) (y: Z) (k: Z) (n: Z) (min: Z) (out: Z) (PreH1 : ((t % ( 2 ) ) = 0)) (PreH2 : (t < k)) (PreH3 : (out <> 0)) (PreH4 : (1 <= min)) (PreH5 : (min <= (n * n ))) (PreH6 : (1 <= k)) (PreH7 : (k < INT_MAX)) (PreH8 : (min_neighbor_state_129 rows n x y min )) (PreH9 : (0 <= t)) (PreH10 : (t <= k)) (PreH11 : (output_prefix_129 k min t output )) ,
  (IntArray.seg data 0 (t + 1 ) (app (output) ((cons (1) ((@nil Z))))) )
  **  (IntArray.undef_seg data (t + 1 ) k )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.full grid n rows )
|--
  “ ((t + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (t + 1 )) ”
.

Definition minPath_safety_wit_38 := 
forall (rows: (@list (@list Z))) (grid: Z) (data: Z) (output: (@list Z)) (t: Z) (x: Z) (y: Z) (k: Z) (n: Z) (min: Z) (out: Z) (PreH1 : ((t % ( 2 ) ) <> 0)) (PreH2 : (t < k)) (PreH3 : (out <> 0)) (PreH4 : (1 <= min)) (PreH5 : (min <= (n * n ))) (PreH6 : (1 <= k)) (PreH7 : (k < INT_MAX)) (PreH8 : (min_neighbor_state_129 rows n x y min )) (PreH9 : (0 <= t)) (PreH10 : (t <= k)) (PreH11 : (output_prefix_129 k min t output )) ,
  (IntArray.seg data 0 (t + 1 ) (app (output) ((cons (min) ((@nil Z))))) )
  **  (IntArray.undef_seg data (t + 1 ) k )
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.full grid n rows )
|--
  “ ((t + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (t + 1 )) ”
.

Definition minPath_entail_wit_1 := 
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (retval: Z) (retval_2: Z)  __default__List_Z (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (2 <= n_pre)) (PreH4 : (n_pre <= 100)) (PreH5 : (1 <= k_pre)) (PreH6 : (k_pre < INT_MAX)) (PreH7 : ((n_pre * n_pre ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n_pre)) (PreH9 : (problem_129_pre_z rows k_pre )) (PreH10 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH11 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH12 : (0 <= one_x)) (PreH13 : (one_x < n_pre)) (PreH14 : (0 <= one_y)) (PreH15 : (one_y < n_pre)) (PreH16 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) ,
  (IntArray.undef_full retval_2 k_pre )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntPtrArray2.full grid_pre n_pre rows )
|--
  “ (retval <> 0) ” 
  &&  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ ((n_pre * n_pre ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ” 
  &&  “ (0 <= one_x) ” 
  &&  “ (one_x < n_pre) ” 
  &&  “ (0 <= one_y) ” 
  &&  “ (one_y < n_pre) ” 
  &&  “ ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (find_one_scan_state_129 rows n_pre 0 0 0 0 ) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntArray.undef_full retval_2 k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
) \/
(
forall (k_pre: Z) (n_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (retval: Z) (retval_2: Z)  __default__List_Z (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (2 <= n_pre)) (PreH4 : (n_pre <= 100)) (PreH5 : (1 <= k_pre)) (PreH6 : (k_pre < INT_MAX)) (PreH7 : ((n_pre * n_pre ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n_pre)) (PreH9 : (problem_129_pre_z rows k_pre )) (PreH10 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH11 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH12 : (0 <= one_x)) (PreH13 : (one_x < n_pre)) (PreH14 : (0 <= one_y)) (PreH15 : (one_y < n_pre)) (PreH16 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) ,
  (IntArray.undef_full retval_2 k_pre )
|--
  “ (find_one_scan_state_129 rows n_pre 0 0 0 0 ) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
  &&  (IntArray.undef_full retval_2 k_pre )
).

Definition minPath_entail_wit_1_split_goal_1 := 
forall (k_pre: Z) (n_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (retval: Z) (retval_2: Z)  __default__List_Z (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (2 <= n_pre)) (PreH4 : (n_pre <= 100)) (PreH5 : (1 <= k_pre)) (PreH6 : (k_pre < INT_MAX)) (PreH7 : ((n_pre * n_pre ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n_pre)) (PreH9 : (problem_129_pre_z rows k_pre )) (PreH10 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH11 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH12 : (0 <= one_x)) (PreH13 : (one_x < n_pre)) (PreH14 : (0 <= one_y)) (PreH15 : (one_y < n_pre)) (PreH16 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) ,
  (IntArray.undef_full retval_2 k_pre )
|--
  “ (find_one_scan_state_129 rows n_pre 0 0 0 0 ) ”
.

Definition minPath_entail_wit_1_split_goal_2 := 
forall (k_pre: Z) (n_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (retval: Z) (retval_2: Z)  __default__List_Z (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (2 <= n_pre)) (PreH4 : (n_pre <= 100)) (PreH5 : (1 <= k_pre)) (PreH6 : (k_pre < INT_MAX)) (PreH7 : ((n_pre * n_pre ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n_pre)) (PreH9 : (problem_129_pre_z rows k_pre )) (PreH10 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH11 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH12 : (0 <= one_x)) (PreH13 : (one_x < n_pre)) (PreH14 : (0 <= one_y)) (PreH15 : (one_y < n_pre)) (PreH16 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) ,
  (IntArray.undef_full retval_2 k_pre )
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
.

Definition minPath_entail_wit_1_split_goal_spatial := 
forall (k_pre: Z) (n_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (retval: Z) (retval_2: Z)  __default__List_Z (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (2 <= n_pre)) (PreH4 : (n_pre <= 100)) (PreH5 : (1 <= k_pre)) (PreH6 : (k_pre < INT_MAX)) (PreH7 : ((n_pre * n_pre ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n_pre)) (PreH9 : (problem_129_pre_z rows k_pre )) (PreH10 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH11 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH12 : (0 <= one_x)) (PreH13 : (one_x < n_pre)) (PreH14 : (0 <= one_y)) (PreH15 : (one_y < n_pre)) (PreH16 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) ,
  (IntArray.undef_full retval_2 k_pre )
|--
  (IntArray.undef_full retval_2 k_pre )
.

Definition minPath_entail_wit_2 := 
(
forall (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (grid: Z) (data: Z) (x: Z) (y: Z) (i: Z) (k: Z) (n: Z) (out: Z)  __default__List_Z (PreH1 : (i < n)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= one_x)) (PreH12 : (one_x < n)) (PreH13 : (0 <= one_y)) (PreH14 : (one_y < n)) (PreH15 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (find_one_scan_state_129 rows n i 0 x y )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.full grid n rows )
|--
  EX (row_ptr: Z) ,
  “ (out <> 0) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (0 <= one_x) ” 
  &&  “ (one_x < n) ” 
  &&  “ (0 <= one_y) ” 
  &&  “ (one_y < n) ” 
  &&  “ ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (find_one_scan_state_129 rows n i 0 x y ) ” 
  &&  “ ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.missing_i grid n i row_ptr rows )
  **  (((grid + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
) \/
(
forall (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (data: Z) (x: Z) (y: Z) (i: Z) (k: Z) (n: Z) (out: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (i < n)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= one_x)) (PreH12 : (one_x < n)) (PreH13 : (0 <= one_y)) (PreH14 : (one_y < n)) (PreH15 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (find_one_scan_state_129 rows n i 0 x y )) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (IntArray.undef_full data k )
|--
  “ ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ”
  &&  (IntArray.undef_full data k )
  **  (IntArray.full row_ptr_2 (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
).

Definition minPath_entail_wit_2_split_goal_1 := 
forall (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (data: Z) (x: Z) (y: Z) (i: Z) (k: Z) (n: Z) (out: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (i < n)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= one_x)) (PreH12 : (one_x < n)) (PreH13 : (0 <= one_y)) (PreH14 : (one_y < n)) (PreH15 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (find_one_scan_state_129 rows n i 0 x y )) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (IntArray.undef_full data k )
|--
  “ ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n) ”
.

Definition minPath_entail_wit_2_split_goal_2 := 
forall (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (data: Z) (x: Z) (y: Z) (i: Z) (k: Z) (n: Z) (out: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (i < n)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= one_x)) (PreH12 : (one_x < n)) (PreH13 : (0 <= one_y)) (PreH14 : (one_y < n)) (PreH15 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (find_one_scan_state_129 rows n i 0 x y )) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (IntArray.undef_full data k )
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ”
.

Definition minPath_entail_wit_2_split_goal_spatial := 
forall (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (data: Z) (x: Z) (y: Z) (i: Z) (k: Z) (n: Z) (out: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (i < n)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= one_x)) (PreH12 : (one_x < n)) (PreH13 : (0 <= one_y)) (PreH14 : (one_y < n)) (PreH15 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (find_one_scan_state_129 rows n i 0 x y )) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (IntArray.undef_full data k )
|--
  (IntArray.undef_full data k )
  **  (IntArray.full row_ptr_2 (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
.

Definition minPath_entail_wit_3 := 
forall (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (row_ptr_2: Z) (out: Z) (n: Z) (k: Z) (i: Z) (y: Z) (x: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : (out <> 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : ((n * n ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n)) (PreH8 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH9 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH10 : (0 <= one_x)) (PreH11 : (one_x < n)) (PreH12 : (0 <= one_y)) (PreH13 : (one_y < n)) (PreH14 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (find_one_scan_state_129 rows n i 0 x y )) (PreH18 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.missing_i grid n i row_ptr_2 rows )
  **  (((grid + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr_2)
  **  (IntArray.full row_ptr_2 (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  EX (row_ptr: Z) ,
  “ (out <> 0) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (0 <= one_x) ” 
  &&  “ (one_x < n) ” 
  &&  “ (0 <= one_y) ” 
  &&  “ (one_y < n) ” 
  &&  “ ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= n) ” 
  &&  “ (find_one_scan_state_129 rows n i 0 x y ) ” 
  &&  “ ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.missing_i grid n i row_ptr rows )
  **  (((grid + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
.

Definition minPath_entail_wit_4_1 := 
(
forall (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (grid: Z) (row_ptr_2: Z) (data: Z) (x: Z) (y: Z) (j: Z) (i: Z) (k: Z) (n: Z) (out: Z)  __default__List_Z (PreH1 : ((Znth j (Znth (i) (rows) ((@nil Z))) 0) = 1)) (PreH2 : (j < n)) (PreH3 : (out <> 0)) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= k)) (PreH7 : (k < INT_MAX)) (PreH8 : ((n * n ) < INT_MAX)) (PreH9 : ((Zlength (rows)) = n)) (PreH10 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH11 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH12 : (0 <= one_x)) (PreH13 : (one_x < n)) (PreH14 : (0 <= one_y)) (PreH15 : (one_y < n)) (PreH16 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j <= n)) (PreH21 : (find_one_scan_state_129 rows n i j x y )) (PreH22 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.missing_i grid n i row_ptr_2 rows )
  **  (((grid + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr_2)
|--
  EX (row_ptr: Z) ,
  “ (out <> 0) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (0 <= one_x) ” 
  &&  “ (one_x < n) ” 
  &&  “ (0 <= one_y) ” 
  &&  “ (one_y < n) ” 
  &&  “ ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= n) ” 
  &&  “ (find_one_scan_state_129 rows n i (j + 1 ) i j ) ” 
  &&  “ ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.missing_i grid n i row_ptr rows )
  **  (((grid + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
) \/
(
forall (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (data: Z) (x: Z) (y: Z) (j: Z) (i: Z) (k: Z) (n: Z) (out: Z)  __default__List_Z (PreH1 : ((Znth j (Znth (i) (rows) ((@nil Z))) 0) = 1)) (PreH2 : (j < n)) (PreH3 : (out <> 0)) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= k)) (PreH7 : (k < INT_MAX)) (PreH8 : ((n * n ) < INT_MAX)) (PreH9 : ((Zlength (rows)) = n)) (PreH10 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH11 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH12 : (0 <= one_x)) (PreH13 : (one_x < n)) (PreH14 : (0 <= one_y)) (PreH15 : (one_y < n)) (PreH16 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j <= n)) (PreH21 : (find_one_scan_state_129 rows n i j x y )) (PreH22 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n)) ,
  (IntArray.undef_full data k )
|--
  “ (find_one_scan_state_129 rows n i (j + 1 ) i j ) ”
  &&  (IntArray.undef_full data k )
).

Definition minPath_entail_wit_4_1_split_goal_1 := 
forall (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (data: Z) (x: Z) (y: Z) (j: Z) (i: Z) (k: Z) (n: Z) (out: Z)  __default__List_Z (PreH1 : ((Znth j (Znth (i) (rows) ((@nil Z))) 0) = 1)) (PreH2 : (j < n)) (PreH3 : (out <> 0)) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= k)) (PreH7 : (k < INT_MAX)) (PreH8 : ((n * n ) < INT_MAX)) (PreH9 : ((Zlength (rows)) = n)) (PreH10 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH11 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH12 : (0 <= one_x)) (PreH13 : (one_x < n)) (PreH14 : (0 <= one_y)) (PreH15 : (one_y < n)) (PreH16 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j <= n)) (PreH21 : (find_one_scan_state_129 rows n i j x y )) (PreH22 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n)) ,
  (IntArray.undef_full data k )
|--
  “ (find_one_scan_state_129 rows n i (j + 1 ) i j ) ”
.

Definition minPath_entail_wit_4_1_split_goal_spatial := 
forall (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (data: Z) (x: Z) (y: Z) (j: Z) (i: Z) (k: Z) (n: Z) (out: Z)  __default__List_Z (PreH1 : ((Znth j (Znth (i) (rows) ((@nil Z))) 0) = 1)) (PreH2 : (j < n)) (PreH3 : (out <> 0)) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= k)) (PreH7 : (k < INT_MAX)) (PreH8 : ((n * n ) < INT_MAX)) (PreH9 : ((Zlength (rows)) = n)) (PreH10 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH11 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH12 : (0 <= one_x)) (PreH13 : (one_x < n)) (PreH14 : (0 <= one_y)) (PreH15 : (one_y < n)) (PreH16 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j <= n)) (PreH21 : (find_one_scan_state_129 rows n i j x y )) (PreH22 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n)) ,
  (IntArray.undef_full data k )
|--
  (IntArray.undef_full data k )
.

Definition minPath_entail_wit_4_2 := 
(
forall (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (grid: Z) (row_ptr_2: Z) (data: Z) (x: Z) (y: Z) (j: Z) (i: Z) (k: Z) (n: Z) (out: Z)  __default__List_Z (PreH1 : ((Znth j (Znth (i) (rows) ((@nil Z))) 0) <> 1)) (PreH2 : (j < n)) (PreH3 : (out <> 0)) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= k)) (PreH7 : (k < INT_MAX)) (PreH8 : ((n * n ) < INT_MAX)) (PreH9 : ((Zlength (rows)) = n)) (PreH10 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH11 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH12 : (0 <= one_x)) (PreH13 : (one_x < n)) (PreH14 : (0 <= one_y)) (PreH15 : (one_y < n)) (PreH16 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j <= n)) (PreH21 : (find_one_scan_state_129 rows n i j x y )) (PreH22 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.missing_i grid n i row_ptr_2 rows )
  **  (((grid + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr_2)
|--
  EX (row_ptr: Z) ,
  “ (out <> 0) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (0 <= one_x) ” 
  &&  “ (one_x < n) ” 
  &&  “ (0 <= one_y) ” 
  &&  “ (one_y < n) ” 
  &&  “ ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= n) ” 
  &&  “ (find_one_scan_state_129 rows n i (j + 1 ) x y ) ” 
  &&  “ ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.missing_i grid n i row_ptr rows )
  **  (((grid + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
) \/
(
forall (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (data: Z) (x: Z) (y: Z) (j: Z) (i: Z) (k: Z) (n: Z) (out: Z)  __default__List_Z (PreH1 : ((Znth j (Znth (i) (rows) ((@nil Z))) 0) <> 1)) (PreH2 : (j < n)) (PreH3 : (out <> 0)) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= k)) (PreH7 : (k < INT_MAX)) (PreH8 : ((n * n ) < INT_MAX)) (PreH9 : ((Zlength (rows)) = n)) (PreH10 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH11 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH12 : (0 <= one_x)) (PreH13 : (one_x < n)) (PreH14 : (0 <= one_y)) (PreH15 : (one_y < n)) (PreH16 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j <= n)) (PreH21 : (find_one_scan_state_129 rows n i j x y )) (PreH22 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n)) ,
  (IntArray.undef_full data k )
|--
  “ (find_one_scan_state_129 rows n i (j + 1 ) x y ) ”
  &&  (IntArray.undef_full data k )
).

Definition minPath_entail_wit_4_2_split_goal_1 := 
forall (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (data: Z) (x: Z) (y: Z) (j: Z) (i: Z) (k: Z) (n: Z) (out: Z)  __default__List_Z (PreH1 : ((Znth j (Znth (i) (rows) ((@nil Z))) 0) <> 1)) (PreH2 : (j < n)) (PreH3 : (out <> 0)) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= k)) (PreH7 : (k < INT_MAX)) (PreH8 : ((n * n ) < INT_MAX)) (PreH9 : ((Zlength (rows)) = n)) (PreH10 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH11 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH12 : (0 <= one_x)) (PreH13 : (one_x < n)) (PreH14 : (0 <= one_y)) (PreH15 : (one_y < n)) (PreH16 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j <= n)) (PreH21 : (find_one_scan_state_129 rows n i j x y )) (PreH22 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n)) ,
  (IntArray.undef_full data k )
|--
  “ (find_one_scan_state_129 rows n i (j + 1 ) x y ) ”
.

Definition minPath_entail_wit_4_2_split_goal_spatial := 
forall (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (data: Z) (x: Z) (y: Z) (j: Z) (i: Z) (k: Z) (n: Z) (out: Z)  __default__List_Z (PreH1 : ((Znth j (Znth (i) (rows) ((@nil Z))) 0) <> 1)) (PreH2 : (j < n)) (PreH3 : (out <> 0)) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= k)) (PreH7 : (k < INT_MAX)) (PreH8 : ((n * n ) < INT_MAX)) (PreH9 : ((Zlength (rows)) = n)) (PreH10 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH11 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH12 : (0 <= one_x)) (PreH13 : (one_x < n)) (PreH14 : (0 <= one_y)) (PreH15 : (one_y < n)) (PreH16 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j <= n)) (PreH21 : (find_one_scan_state_129 rows n i j x y )) (PreH22 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n)) ,
  (IntArray.undef_full data k )
|--
  (IntArray.undef_full data k )
.

Definition minPath_entail_wit_5 := 
(
forall (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (grid: Z) (row_ptr: Z) (data: Z) (x: Z) (y: Z) (j: Z) (i: Z) (k: Z) (n: Z) (out: Z)  __default__List_Z (PreH1 : (j >= n)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= one_x)) (PreH12 : (one_x < n)) (PreH13 : (0 <= one_y)) (PreH14 : (one_y < n)) (PreH15 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j <= n)) (PreH20 : (find_one_scan_state_129 rows n i j x y )) (PreH21 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.missing_i grid n i row_ptr rows )
  **  (((grid + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (out <> 0) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (0 <= one_x) ” 
  &&  “ (one_x < n) ” 
  &&  “ (0 <= one_y) ” 
  &&  “ (one_y < n) ” 
  &&  “ ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (find_one_scan_state_129 rows n (i + 1 ) 0 x y ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.full grid n rows )
) \/
(
forall (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (grid: Z) (row_ptr: Z) (data: Z) (x: Z) (y: Z) (j: Z) (i: Z) (k: Z) (n: Z) (out: Z)  __default__List_Z (PreH1 : (j >= n)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= one_x)) (PreH12 : (one_x < n)) (PreH13 : (0 <= one_y)) (PreH14 : (one_y < n)) (PreH15 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j <= n)) (PreH20 : (find_one_scan_state_129 rows n i j x y )) (PreH21 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n)) ,
  (IntArray.undef_full data k )
  **  (IntPtrArray2.missing_i grid n i row_ptr rows )
  **  (((grid + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (find_one_scan_state_129 rows n (i + 1 ) 0 x y ) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ”
  &&  (IntArray.undef_full data k )
  **  (IntPtrArray2.full grid n rows )
).

Definition minPath_entail_wit_5_split_goal_1 := 
forall (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (grid: Z) (row_ptr: Z) (data: Z) (x: Z) (y: Z) (j: Z) (i: Z) (k: Z) (n: Z) (out: Z)  __default__List_Z (PreH1 : (j >= n)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= one_x)) (PreH12 : (one_x < n)) (PreH13 : (0 <= one_y)) (PreH14 : (one_y < n)) (PreH15 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j <= n)) (PreH20 : (find_one_scan_state_129 rows n i j x y )) (PreH21 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n)) ,
  (IntArray.undef_full data k )
  **  (IntPtrArray2.missing_i grid n i row_ptr rows )
  **  (((grid + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (find_one_scan_state_129 rows n (i + 1 ) 0 x y ) ”
.

Definition minPath_entail_wit_5_split_goal_2 := 
forall (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (grid: Z) (row_ptr: Z) (data: Z) (x: Z) (y: Z) (j: Z) (i: Z) (k: Z) (n: Z) (out: Z)  __default__List_Z (PreH1 : (j >= n)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= one_x)) (PreH12 : (one_x < n)) (PreH13 : (0 <= one_y)) (PreH14 : (one_y < n)) (PreH15 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j <= n)) (PreH20 : (find_one_scan_state_129 rows n i j x y )) (PreH21 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n)) ,
  (IntArray.undef_full data k )
  **  (IntPtrArray2.missing_i grid n i row_ptr rows )
  **  (((grid + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ”
.

Definition minPath_entail_wit_5_split_goal_spatial := 
forall (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (grid: Z) (row_ptr: Z) (data: Z) (x: Z) (y: Z) (j: Z) (i: Z) (k: Z) (n: Z) (out: Z)  __default__List_Z (PreH1 : (j >= n)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= one_x)) (PreH12 : (one_x < n)) (PreH13 : (0 <= one_y)) (PreH14 : (one_y < n)) (PreH15 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j <= n)) (PreH20 : (find_one_scan_state_129 rows n i j x y )) (PreH21 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n)) ,
  (IntArray.undef_full data k )
  **  (IntPtrArray2.missing_i grid n i row_ptr rows )
  **  (((grid + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  (IntArray.undef_full data k )
  **  (IntPtrArray2.full grid n rows )
.

Definition minPath_entail_wit_6 := 
forall (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (out: Z) (n: Z) (k: Z) (i: Z) (y: Z) (x: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : (out <> 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : ((n * n ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n)) (PreH8 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH9 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH10 : (0 <= one_x)) (PreH11 : (one_x < n)) (PreH12 : (0 <= one_y)) (PreH13 : (one_y < n)) (PreH14 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (find_one_scan_state_129 rows n (i + 1 ) 0 x y )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.full grid n rows )
|--
  “ (out <> 0) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (0 <= one_x) ” 
  &&  “ (one_x < n) ” 
  &&  “ (0 <= one_y) ” 
  &&  “ (one_y < n) ” 
  &&  “ ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n) ” 
  &&  “ (find_one_scan_state_129 rows n (i + 1 ) 0 x y ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.full grid n rows )
.

Definition minPath_entail_wit_7 := 
(
forall (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (grid: Z) (data: Z) (x: Z) (y: Z) (i: Z) (k: Z) (n: Z) (out: Z)  __default__List_Z (PreH1 : (i >= n)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= one_x)) (PreH12 : (one_x < n)) (PreH13 : (0 <= one_y)) (PreH14 : (one_y < n)) (PreH15 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (find_one_scan_state_129 rows n i 0 x y )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.full grid n rows )
|--
  “ (out <> 0) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (one_pos_z_129 rows x y ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.full grid n rows )
) \/
(
forall (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (data: Z) (x: Z) (y: Z) (i: Z) (k: Z) (n: Z) (out: Z)  __default__List_Z (PreH1 : (i >= n)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= one_x)) (PreH12 : (one_x < n)) (PreH13 : (0 <= one_y)) (PreH14 : (one_y < n)) (PreH15 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (find_one_scan_state_129 rows n i 0 x y )) ,
  (IntArray.undef_full data k )
|--
  “ (one_pos_z_129 rows x y ) ” 
  &&  “ (y < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= x) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ”
  &&  (IntArray.undef_full data k )
).

Definition minPath_entail_wit_7_split_goal_1 := 
forall (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (data: Z) (x: Z) (y: Z) (i: Z) (k: Z) (n: Z) (out: Z)  __default__List_Z (PreH1 : (i >= n)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= one_x)) (PreH12 : (one_x < n)) (PreH13 : (0 <= one_y)) (PreH14 : (one_y < n)) (PreH15 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (find_one_scan_state_129 rows n i 0 x y )) ,
  (IntArray.undef_full data k )
|--
  “ (one_pos_z_129 rows x y ) ”
.

Definition minPath_entail_wit_7_split_goal_2 := 
forall (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (data: Z) (x: Z) (y: Z) (i: Z) (k: Z) (n: Z) (out: Z)  __default__List_Z (PreH1 : (i >= n)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= one_x)) (PreH12 : (one_x < n)) (PreH13 : (0 <= one_y)) (PreH14 : (one_y < n)) (PreH15 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (find_one_scan_state_129 rows n i 0 x y )) ,
  (IntArray.undef_full data k )
|--
  “ (y < n) ”
.

Definition minPath_entail_wit_7_split_goal_3 := 
forall (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (data: Z) (x: Z) (y: Z) (i: Z) (k: Z) (n: Z) (out: Z)  __default__List_Z (PreH1 : (i >= n)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= one_x)) (PreH12 : (one_x < n)) (PreH13 : (0 <= one_y)) (PreH14 : (one_y < n)) (PreH15 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (find_one_scan_state_129 rows n i 0 x y )) ,
  (IntArray.undef_full data k )
|--
  “ (0 <= y) ”
.

Definition minPath_entail_wit_7_split_goal_4 := 
forall (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (data: Z) (x: Z) (y: Z) (i: Z) (k: Z) (n: Z) (out: Z)  __default__List_Z (PreH1 : (i >= n)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= one_x)) (PreH12 : (one_x < n)) (PreH13 : (0 <= one_y)) (PreH14 : (one_y < n)) (PreH15 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (find_one_scan_state_129 rows n i 0 x y )) ,
  (IntArray.undef_full data k )
|--
  “ (x < n) ”
.

Definition minPath_entail_wit_7_split_goal_5 := 
forall (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (data: Z) (x: Z) (y: Z) (i: Z) (k: Z) (n: Z) (out: Z)  __default__List_Z (PreH1 : (i >= n)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= one_x)) (PreH12 : (one_x < n)) (PreH13 : (0 <= one_y)) (PreH14 : (one_y < n)) (PreH15 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (find_one_scan_state_129 rows n i 0 x y )) ,
  (IntArray.undef_full data k )
|--
  “ (0 <= x) ”
.

Definition minPath_entail_wit_7_split_goal_6 := 
forall (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (data: Z) (x: Z) (y: Z) (i: Z) (k: Z) (n: Z) (out: Z)  __default__List_Z (PreH1 : (i >= n)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= one_x)) (PreH12 : (one_x < n)) (PreH13 : (0 <= one_y)) (PreH14 : (one_y < n)) (PreH15 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (find_one_scan_state_129 rows n i 0 x y )) ,
  (IntArray.undef_full data k )
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ”
.

Definition minPath_entail_wit_7_split_goal_spatial := 
forall (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (data: Z) (x: Z) (y: Z) (i: Z) (k: Z) (n: Z) (out: Z)  __default__List_Z (PreH1 : (i >= n)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= one_x)) (PreH12 : (one_x < n)) (PreH13 : (0 <= one_y)) (PreH14 : (one_y < n)) (PreH15 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (find_one_scan_state_129 rows n i 0 x y )) ,
  (IntArray.undef_full data k )
|--
  (IntArray.undef_full data k )
.

Definition minPath_entail_wit_8 := 
(
forall (rows: (@list (@list Z))) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : (out <> 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : ((n * n ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n)) (PreH8 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH9 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH10 : (0 <= x)) (PreH11 : (x < n)) (PreH12 : (0 <= y)) (PreH13 : (y < n)) (PreH14 : (one_pos_z_129 rows x y )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.full grid n rows )
|--
  “ (out <> 0) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (one_pos_z_129 rows x y ) ” 
  &&  “ (checked_neighbor_min_129 rows n x y 0 (n * n ) ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.full grid n rows )
) \/
(
forall (rows: (@list (@list Z))) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (data: Z)  __default__List_Z (PreH1 : (out <> 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : ((n * n ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n)) (PreH8 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH9 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH10 : (0 <= x)) (PreH11 : (x < n)) (PreH12 : (0 <= y)) (PreH13 : (y < n)) (PreH14 : (one_pos_z_129 rows x y )) ,
  (IntArray.undef_full data k )
|--
  “ (checked_neighbor_min_129 rows n x y 0 (n * n ) ) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ”
  &&  (IntArray.undef_full data k )
).

Definition minPath_entail_wit_8_split_goal_1 := 
forall (rows: (@list (@list Z))) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (data: Z)  __default__List_Z (PreH1 : (out <> 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : ((n * n ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n)) (PreH8 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH9 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH10 : (0 <= x)) (PreH11 : (x < n)) (PreH12 : (0 <= y)) (PreH13 : (y < n)) (PreH14 : (one_pos_z_129 rows x y )) ,
  (IntArray.undef_full data k )
|--
  “ (checked_neighbor_min_129 rows n x y 0 (n * n ) ) ”
.

Definition minPath_entail_wit_8_split_goal_2 := 
forall (rows: (@list (@list Z))) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (data: Z)  __default__List_Z (PreH1 : (out <> 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : ((n * n ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n)) (PreH8 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH9 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH10 : (0 <= x)) (PreH11 : (x < n)) (PreH12 : (0 <= y)) (PreH13 : (y < n)) (PreH14 : (one_pos_z_129 rows x y )) ,
  (IntArray.undef_full data k )
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ”
.

Definition minPath_entail_wit_8_split_goal_spatial := 
forall (rows: (@list (@list Z))) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (data: Z)  __default__List_Z (PreH1 : (out <> 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : ((n * n ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n)) (PreH8 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH9 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH10 : (0 <= x)) (PreH11 : (x < n)) (PreH12 : (0 <= y)) (PreH13 : (y < n)) (PreH14 : (one_pos_z_129 rows x y )) ,
  (IntArray.undef_full data k )
|--
  (IntArray.undef_full data k )
.

Definition minPath_entail_wit_9 := 
(
forall (rows: (@list (@list Z))) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : (x > 0)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (one_pos_z_129 rows x y )) (PreH16 : (checked_neighbor_min_129 rows n x y 0 min )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.full grid n rows )
|--
  EX (rp: Z) ,
  “ (out <> 0) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (0 <= (x - 1 )) ” 
  &&  “ ((x - 1 ) < n) ” 
  &&  “ (one_pos_z_129 rows x y ) ” 
  &&  “ (checked_neighbor_min_129 rows n x y 0 min ) ” 
  &&  “ ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.missing_i grid n (x - 1 ) rp rows )
  **  (((grid + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> rp)
  **  (IntArray.full rp (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
) \/
(
forall (rows: (@list (@list Z))) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (row_ptr: Z)  __default__List_Z (PreH1 : (x > 0)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (one_pos_z_129 rows x y )) (PreH16 : (checked_neighbor_min_129 rows n x y 0 min )) ,
  (IntArray.full row_ptr (Zlength ((Znth (x - 1 ) rows __default__List_Z))) (Znth (x - 1 ) rows __default__List_Z) )
  **  (IntArray.undef_full data k )
|--
  “ ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ”
  &&  (IntArray.undef_full data k )
  **  (IntArray.full row_ptr (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
).

Definition minPath_entail_wit_9_split_goal_1 := 
forall (rows: (@list (@list Z))) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (row_ptr: Z)  __default__List_Z (PreH1 : (x > 0)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (one_pos_z_129 rows x y )) (PreH16 : (checked_neighbor_min_129 rows n x y 0 min )) ,
  (IntArray.full row_ptr (Zlength ((Znth (x - 1 ) rows __default__List_Z))) (Znth (x - 1 ) rows __default__List_Z) )
  **  (IntArray.undef_full data k )
|--
  “ ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n) ”
.

Definition minPath_entail_wit_9_split_goal_2 := 
forall (rows: (@list (@list Z))) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (row_ptr: Z)  __default__List_Z (PreH1 : (x > 0)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (one_pos_z_129 rows x y )) (PreH16 : (checked_neighbor_min_129 rows n x y 0 min )) ,
  (IntArray.full row_ptr (Zlength ((Znth (x - 1 ) rows __default__List_Z))) (Znth (x - 1 ) rows __default__List_Z) )
  **  (IntArray.undef_full data k )
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ”
.

Definition minPath_entail_wit_9_split_goal_spatial := 
forall (rows: (@list (@list Z))) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (row_ptr: Z)  __default__List_Z (PreH1 : (x > 0)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (one_pos_z_129 rows x y )) (PreH16 : (checked_neighbor_min_129 rows n x y 0 min )) ,
  (IntArray.full row_ptr (Zlength ((Znth (x - 1 ) rows __default__List_Z))) (Znth (x - 1 ) rows __default__List_Z) )
  **  (IntArray.undef_full data k )
|--
  (IntArray.undef_full data k )
  **  (IntArray.full row_ptr (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
.

Definition minPath_entail_wit_10_1 := 
(
forall (rows: (@list (@list Z))) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : (x <= 0)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (one_pos_z_129 rows x y )) (PreH16 : (checked_neighbor_min_129 rows n x y 0 min )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.full grid n rows )
|--
  “ (out <> 0) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (one_pos_z_129 rows x y ) ” 
  &&  “ (checked_neighbor_min_129 rows n x y 1 min ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.full grid n rows )
) \/
(
forall (rows: (@list (@list Z))) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z)  __default__List_Z (PreH1 : (x <= 0)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (one_pos_z_129 rows x y )) (PreH16 : (checked_neighbor_min_129 rows n x y 0 min )) ,
  (IntArray.undef_full data k )
|--
  “ (checked_neighbor_min_129 rows n x y 1 min ) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ”
  &&  (IntArray.undef_full data k )
).

Definition minPath_entail_wit_10_1_split_goal_1 := 
forall (rows: (@list (@list Z))) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z)  __default__List_Z (PreH1 : (x <= 0)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (one_pos_z_129 rows x y )) (PreH16 : (checked_neighbor_min_129 rows n x y 0 min )) ,
  (IntArray.undef_full data k )
|--
  “ (checked_neighbor_min_129 rows n x y 1 min ) ”
.

Definition minPath_entail_wit_10_1_split_goal_2 := 
forall (rows: (@list (@list Z))) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z)  __default__List_Z (PreH1 : (x <= 0)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (one_pos_z_129 rows x y )) (PreH16 : (checked_neighbor_min_129 rows n x y 0 min )) ,
  (IntArray.undef_full data k )
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ”
.

Definition minPath_entail_wit_10_1_split_goal_spatial := 
forall (rows: (@list (@list Z))) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z)  __default__List_Z (PreH1 : (x <= 0)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (one_pos_z_129 rows x y )) (PreH16 : (checked_neighbor_min_129 rows n x y 0 min )) ,
  (IntArray.undef_full data k )
|--
  (IntArray.undef_full data k )
.

Definition minPath_entail_wit_10_2 := 
(
forall (rows: (@list (@list Z))) (rp: Z) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) >= min)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (0 <= (x - 1 ))) (PreH16 : ((x - 1 ) < n)) (PreH17 : (one_pos_z_129 rows x y )) (PreH18 : (checked_neighbor_min_129 rows n x y 0 min )) (PreH19 : ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full rp (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.missing_i grid n (x - 1 ) rp rows )
  **  (((grid + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> rp)
|--
  “ (out <> 0) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (one_pos_z_129 rows x y ) ” 
  &&  “ (checked_neighbor_min_129 rows n x y 1 min ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.full grid n rows )
) \/
(
forall (rows: (@list (@list Z))) (rp: Z) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) >= min)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (0 <= (x - 1 ))) (PreH16 : ((x - 1 ) < n)) (PreH17 : (one_pos_z_129 rows x y )) (PreH18 : (checked_neighbor_min_129 rows n x y 0 min )) (PreH19 : ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full rp (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.missing_i grid n (x - 1 ) rp rows )
  **  (((grid + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> rp)
|--
  “ (checked_neighbor_min_129 rows n x y 1 min ) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ”
  &&  (IntArray.undef_full data k )
  **  (IntPtrArray2.full grid n rows )
).

Definition minPath_entail_wit_10_2_split_goal_1 := 
forall (rows: (@list (@list Z))) (rp: Z) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) >= min)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (0 <= (x - 1 ))) (PreH16 : ((x - 1 ) < n)) (PreH17 : (one_pos_z_129 rows x y )) (PreH18 : (checked_neighbor_min_129 rows n x y 0 min )) (PreH19 : ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full rp (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.missing_i grid n (x - 1 ) rp rows )
  **  (((grid + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> rp)
|--
  “ (checked_neighbor_min_129 rows n x y 1 min ) ”
.

Definition minPath_entail_wit_10_2_split_goal_2 := 
forall (rows: (@list (@list Z))) (rp: Z) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) >= min)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (0 <= (x - 1 ))) (PreH16 : ((x - 1 ) < n)) (PreH17 : (one_pos_z_129 rows x y )) (PreH18 : (checked_neighbor_min_129 rows n x y 0 min )) (PreH19 : ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full rp (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.missing_i grid n (x - 1 ) rp rows )
  **  (((grid + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> rp)
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ”
.

Definition minPath_entail_wit_10_2_split_goal_spatial := 
forall (rows: (@list (@list Z))) (rp: Z) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) >= min)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (0 <= (x - 1 ))) (PreH16 : ((x - 1 ) < n)) (PreH17 : (one_pos_z_129 rows x y )) (PreH18 : (checked_neighbor_min_129 rows n x y 0 min )) (PreH19 : ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full rp (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.missing_i grid n (x - 1 ) rp rows )
  **  (((grid + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> rp)
|--
  (IntArray.undef_full data k )
  **  (IntPtrArray2.full grid n rows )
.

Definition minPath_entail_wit_10_3 := 
(
forall (rows: (@list (@list Z))) (rp: Z) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) < min)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (0 <= (x - 1 ))) (PreH16 : ((x - 1 ) < n)) (PreH17 : (one_pos_z_129 rows x y )) (PreH18 : (checked_neighbor_min_129 rows n x y 0 min )) (PreH19 : ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full rp (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.missing_i grid n (x - 1 ) rp rows )
  **  (((grid + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> rp)
|--
  “ (out <> 0) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (one_pos_z_129 rows x y ) ” 
  &&  “ (checked_neighbor_min_129 rows n x y 1 (Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.full grid n rows )
) \/
(
forall (rows: (@list (@list Z))) (rp: Z) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) < min)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (0 <= (x - 1 ))) (PreH16 : ((x - 1 ) < n)) (PreH17 : (one_pos_z_129 rows x y )) (PreH18 : (checked_neighbor_min_129 rows n x y 0 min )) (PreH19 : ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full rp (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.missing_i grid n (x - 1 ) rp rows )
  **  (((grid + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> rp)
|--
  “ (checked_neighbor_min_129 rows n x y 1 (Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) ) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ”
  &&  (IntArray.undef_full data k )
  **  (IntPtrArray2.full grid n rows )
).

Definition minPath_entail_wit_10_3_split_goal_1 := 
forall (rows: (@list (@list Z))) (rp: Z) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) < min)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (0 <= (x - 1 ))) (PreH16 : ((x - 1 ) < n)) (PreH17 : (one_pos_z_129 rows x y )) (PreH18 : (checked_neighbor_min_129 rows n x y 0 min )) (PreH19 : ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full rp (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.missing_i grid n (x - 1 ) rp rows )
  **  (((grid + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> rp)
|--
  “ (checked_neighbor_min_129 rows n x y 1 (Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) ) ”
.

Definition minPath_entail_wit_10_3_split_goal_2 := 
forall (rows: (@list (@list Z))) (rp: Z) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) < min)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (0 <= (x - 1 ))) (PreH16 : ((x - 1 ) < n)) (PreH17 : (one_pos_z_129 rows x y )) (PreH18 : (checked_neighbor_min_129 rows n x y 0 min )) (PreH19 : ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full rp (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.missing_i grid n (x - 1 ) rp rows )
  **  (((grid + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> rp)
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ”
.

Definition minPath_entail_wit_10_3_split_goal_spatial := 
forall (rows: (@list (@list Z))) (rp: Z) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) < min)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (0 <= (x - 1 ))) (PreH16 : ((x - 1 ) < n)) (PreH17 : (one_pos_z_129 rows x y )) (PreH18 : (checked_neighbor_min_129 rows n x y 0 min )) (PreH19 : ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full rp (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.missing_i grid n (x - 1 ) rp rows )
  **  (((grid + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> rp)
|--
  (IntArray.undef_full data k )
  **  (IntPtrArray2.full grid n rows )
.

Definition minPath_entail_wit_11 := 
(
forall (rows: (@list (@list Z))) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : (x < (n - 1 ))) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (one_pos_z_129 rows x y )) (PreH16 : (checked_neighbor_min_129 rows n x y 1 min )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.full grid n rows )
|--
  EX (rp: Z) ,
  “ (out <> 0) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (0 <= (x + 1 )) ” 
  &&  “ ((x + 1 ) < n) ” 
  &&  “ (one_pos_z_129 rows x y ) ” 
  &&  “ (checked_neighbor_min_129 rows n x y 1 min ) ” 
  &&  “ ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.missing_i grid n (x + 1 ) rp rows )
  **  (((grid + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> rp)
  **  (IntArray.full rp (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
) \/
(
forall (rows: (@list (@list Z))) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (row_ptr: Z)  __default__List_Z (PreH1 : (x < (n - 1 ))) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (one_pos_z_129 rows x y )) (PreH16 : (checked_neighbor_min_129 rows n x y 1 min )) ,
  (IntArray.full row_ptr (Zlength ((Znth (x + 1 ) rows __default__List_Z))) (Znth (x + 1 ) rows __default__List_Z) )
  **  (IntArray.undef_full data k )
|--
  “ ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ”
  &&  (IntArray.undef_full data k )
  **  (IntArray.full row_ptr (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
).

Definition minPath_entail_wit_11_split_goal_1 := 
forall (rows: (@list (@list Z))) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (row_ptr: Z)  __default__List_Z (PreH1 : (x < (n - 1 ))) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (one_pos_z_129 rows x y )) (PreH16 : (checked_neighbor_min_129 rows n x y 1 min )) ,
  (IntArray.full row_ptr (Zlength ((Znth (x + 1 ) rows __default__List_Z))) (Znth (x + 1 ) rows __default__List_Z) )
  **  (IntArray.undef_full data k )
|--
  “ ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n) ”
.

Definition minPath_entail_wit_11_split_goal_2 := 
forall (rows: (@list (@list Z))) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (row_ptr: Z)  __default__List_Z (PreH1 : (x < (n - 1 ))) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (one_pos_z_129 rows x y )) (PreH16 : (checked_neighbor_min_129 rows n x y 1 min )) ,
  (IntArray.full row_ptr (Zlength ((Znth (x + 1 ) rows __default__List_Z))) (Znth (x + 1 ) rows __default__List_Z) )
  **  (IntArray.undef_full data k )
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ”
.

Definition minPath_entail_wit_11_split_goal_spatial := 
forall (rows: (@list (@list Z))) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (row_ptr: Z)  __default__List_Z (PreH1 : (x < (n - 1 ))) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (one_pos_z_129 rows x y )) (PreH16 : (checked_neighbor_min_129 rows n x y 1 min )) ,
  (IntArray.full row_ptr (Zlength ((Znth (x + 1 ) rows __default__List_Z))) (Znth (x + 1 ) rows __default__List_Z) )
  **  (IntArray.undef_full data k )
|--
  (IntArray.undef_full data k )
  **  (IntArray.full row_ptr (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
.

Definition minPath_entail_wit_12_1 := 
(
forall (rows: (@list (@list Z))) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : (x >= (n - 1 ))) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (one_pos_z_129 rows x y )) (PreH16 : (checked_neighbor_min_129 rows n x y 1 min )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.full grid n rows )
|--
  “ (out <> 0) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (one_pos_z_129 rows x y ) ” 
  &&  “ (checked_neighbor_min_129 rows n x y 2 min ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.full grid n rows )
) \/
(
forall (rows: (@list (@list Z))) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z)  __default__List_Z (PreH1 : (x >= (n - 1 ))) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (one_pos_z_129 rows x y )) (PreH16 : (checked_neighbor_min_129 rows n x y 1 min )) ,
  (IntArray.undef_full data k )
|--
  “ (checked_neighbor_min_129 rows n x y 2 min ) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ”
  &&  (IntArray.undef_full data k )
).

Definition minPath_entail_wit_12_1_split_goal_1 := 
forall (rows: (@list (@list Z))) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z)  __default__List_Z (PreH1 : (x >= (n - 1 ))) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (one_pos_z_129 rows x y )) (PreH16 : (checked_neighbor_min_129 rows n x y 1 min )) ,
  (IntArray.undef_full data k )
|--
  “ (checked_neighbor_min_129 rows n x y 2 min ) ”
.

Definition minPath_entail_wit_12_1_split_goal_2 := 
forall (rows: (@list (@list Z))) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z)  __default__List_Z (PreH1 : (x >= (n - 1 ))) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (one_pos_z_129 rows x y )) (PreH16 : (checked_neighbor_min_129 rows n x y 1 min )) ,
  (IntArray.undef_full data k )
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ”
.

Definition minPath_entail_wit_12_1_split_goal_spatial := 
forall (rows: (@list (@list Z))) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z)  __default__List_Z (PreH1 : (x >= (n - 1 ))) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (one_pos_z_129 rows x y )) (PreH16 : (checked_neighbor_min_129 rows n x y 1 min )) ,
  (IntArray.undef_full data k )
|--
  (IntArray.undef_full data k )
.

Definition minPath_entail_wit_12_2 := 
(
forall (rows: (@list (@list Z))) (rp: Z) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) >= min)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (0 <= (x + 1 ))) (PreH16 : ((x + 1 ) < n)) (PreH17 : (one_pos_z_129 rows x y )) (PreH18 : (checked_neighbor_min_129 rows n x y 1 min )) (PreH19 : ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full rp (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.missing_i grid n (x + 1 ) rp rows )
  **  (((grid + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> rp)
|--
  “ (out <> 0) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (one_pos_z_129 rows x y ) ” 
  &&  “ (checked_neighbor_min_129 rows n x y 2 min ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.full grid n rows )
) \/
(
forall (rows: (@list (@list Z))) (rp: Z) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) >= min)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (0 <= (x + 1 ))) (PreH16 : ((x + 1 ) < n)) (PreH17 : (one_pos_z_129 rows x y )) (PreH18 : (checked_neighbor_min_129 rows n x y 1 min )) (PreH19 : ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full rp (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.missing_i grid n (x + 1 ) rp rows )
  **  (((grid + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> rp)
|--
  “ (checked_neighbor_min_129 rows n x y 2 min ) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ”
  &&  (IntArray.undef_full data k )
  **  (IntPtrArray2.full grid n rows )
).

Definition minPath_entail_wit_12_2_split_goal_1 := 
forall (rows: (@list (@list Z))) (rp: Z) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) >= min)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (0 <= (x + 1 ))) (PreH16 : ((x + 1 ) < n)) (PreH17 : (one_pos_z_129 rows x y )) (PreH18 : (checked_neighbor_min_129 rows n x y 1 min )) (PreH19 : ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full rp (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.missing_i grid n (x + 1 ) rp rows )
  **  (((grid + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> rp)
|--
  “ (checked_neighbor_min_129 rows n x y 2 min ) ”
.

Definition minPath_entail_wit_12_2_split_goal_2 := 
forall (rows: (@list (@list Z))) (rp: Z) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) >= min)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (0 <= (x + 1 ))) (PreH16 : ((x + 1 ) < n)) (PreH17 : (one_pos_z_129 rows x y )) (PreH18 : (checked_neighbor_min_129 rows n x y 1 min )) (PreH19 : ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full rp (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.missing_i grid n (x + 1 ) rp rows )
  **  (((grid + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> rp)
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ”
.

Definition minPath_entail_wit_12_2_split_goal_spatial := 
forall (rows: (@list (@list Z))) (rp: Z) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) >= min)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (0 <= (x + 1 ))) (PreH16 : ((x + 1 ) < n)) (PreH17 : (one_pos_z_129 rows x y )) (PreH18 : (checked_neighbor_min_129 rows n x y 1 min )) (PreH19 : ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full rp (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.missing_i grid n (x + 1 ) rp rows )
  **  (((grid + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> rp)
|--
  (IntArray.undef_full data k )
  **  (IntPtrArray2.full grid n rows )
.

Definition minPath_entail_wit_12_3 := 
(
forall (rows: (@list (@list Z))) (rp: Z) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) < min)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (0 <= (x + 1 ))) (PreH16 : ((x + 1 ) < n)) (PreH17 : (one_pos_z_129 rows x y )) (PreH18 : (checked_neighbor_min_129 rows n x y 1 min )) (PreH19 : ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full rp (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.missing_i grid n (x + 1 ) rp rows )
  **  (((grid + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> rp)
|--
  “ (out <> 0) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (one_pos_z_129 rows x y ) ” 
  &&  “ (checked_neighbor_min_129 rows n x y 2 (Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.full grid n rows )
) \/
(
forall (rows: (@list (@list Z))) (rp: Z) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) < min)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (0 <= (x + 1 ))) (PreH16 : ((x + 1 ) < n)) (PreH17 : (one_pos_z_129 rows x y )) (PreH18 : (checked_neighbor_min_129 rows n x y 1 min )) (PreH19 : ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full rp (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.missing_i grid n (x + 1 ) rp rows )
  **  (((grid + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> rp)
|--
  “ (checked_neighbor_min_129 rows n x y 2 (Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) ) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ”
  &&  (IntArray.undef_full data k )
  **  (IntPtrArray2.full grid n rows )
).

Definition minPath_entail_wit_12_3_split_goal_1 := 
forall (rows: (@list (@list Z))) (rp: Z) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) < min)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (0 <= (x + 1 ))) (PreH16 : ((x + 1 ) < n)) (PreH17 : (one_pos_z_129 rows x y )) (PreH18 : (checked_neighbor_min_129 rows n x y 1 min )) (PreH19 : ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full rp (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.missing_i grid n (x + 1 ) rp rows )
  **  (((grid + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> rp)
|--
  “ (checked_neighbor_min_129 rows n x y 2 (Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) ) ”
.

Definition minPath_entail_wit_12_3_split_goal_2 := 
forall (rows: (@list (@list Z))) (rp: Z) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) < min)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (0 <= (x + 1 ))) (PreH16 : ((x + 1 ) < n)) (PreH17 : (one_pos_z_129 rows x y )) (PreH18 : (checked_neighbor_min_129 rows n x y 1 min )) (PreH19 : ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full rp (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.missing_i grid n (x + 1 ) rp rows )
  **  (((grid + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> rp)
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ”
.

Definition minPath_entail_wit_12_3_split_goal_spatial := 
forall (rows: (@list (@list Z))) (rp: Z) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) < min)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (0 <= (x + 1 ))) (PreH16 : ((x + 1 ) < n)) (PreH17 : (one_pos_z_129 rows x y )) (PreH18 : (checked_neighbor_min_129 rows n x y 1 min )) (PreH19 : ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full rp (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.missing_i grid n (x + 1 ) rp rows )
  **  (((grid + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> rp)
|--
  (IntArray.undef_full data k )
  **  (IntPtrArray2.full grid n rows )
.

Definition minPath_entail_wit_13 := 
(
forall (rows: (@list (@list Z))) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : (y > 0)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (one_pos_z_129 rows x y )) (PreH16 : (checked_neighbor_min_129 rows n x y 2 min )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.full grid n rows )
|--
  EX (rp: Z) ,
  “ (out <> 0) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (0 < y) ” 
  &&  “ (one_pos_z_129 rows x y ) ” 
  &&  “ (checked_neighbor_min_129 rows n x y 2 min ) ” 
  &&  “ ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.missing_i grid n x rp rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> rp)
  **  (IntArray.full rp (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
) \/
(
forall (rows: (@list (@list Z))) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (row_ptr: Z)  __default__List_Z (PreH1 : (y > 0)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (one_pos_z_129 rows x y )) (PreH16 : (checked_neighbor_min_129 rows n x y 2 min )) ,
  (IntArray.full row_ptr (Zlength ((Znth x rows __default__List_Z))) (Znth x rows __default__List_Z) )
  **  (IntArray.undef_full data k )
|--
  “ ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ”
  &&  (IntArray.undef_full data k )
  **  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
).

Definition minPath_entail_wit_13_split_goal_1 := 
forall (rows: (@list (@list Z))) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (row_ptr: Z)  __default__List_Z (PreH1 : (y > 0)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (one_pos_z_129 rows x y )) (PreH16 : (checked_neighbor_min_129 rows n x y 2 min )) ,
  (IntArray.full row_ptr (Zlength ((Znth x rows __default__List_Z))) (Znth x rows __default__List_Z) )
  **  (IntArray.undef_full data k )
|--
  “ ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n) ”
.

Definition minPath_entail_wit_13_split_goal_2 := 
forall (rows: (@list (@list Z))) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (row_ptr: Z)  __default__List_Z (PreH1 : (y > 0)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (one_pos_z_129 rows x y )) (PreH16 : (checked_neighbor_min_129 rows n x y 2 min )) ,
  (IntArray.full row_ptr (Zlength ((Znth x rows __default__List_Z))) (Znth x rows __default__List_Z) )
  **  (IntArray.undef_full data k )
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ”
.

Definition minPath_entail_wit_13_split_goal_spatial := 
forall (rows: (@list (@list Z))) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (row_ptr: Z)  __default__List_Z (PreH1 : (y > 0)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (one_pos_z_129 rows x y )) (PreH16 : (checked_neighbor_min_129 rows n x y 2 min )) ,
  (IntArray.full row_ptr (Zlength ((Znth x rows __default__List_Z))) (Znth x rows __default__List_Z) )
  **  (IntArray.undef_full data k )
|--
  (IntArray.undef_full data k )
  **  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
.

Definition minPath_entail_wit_14_1 := 
(
forall (rows: (@list (@list Z))) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : (y <= 0)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (one_pos_z_129 rows x y )) (PreH16 : (checked_neighbor_min_129 rows n x y 2 min )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.full grid n rows )
|--
  “ (out <> 0) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (one_pos_z_129 rows x y ) ” 
  &&  “ (checked_neighbor_min_129 rows n x y 3 min ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.full grid n rows )
) \/
(
forall (rows: (@list (@list Z))) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z)  __default__List_Z (PreH1 : (y <= 0)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (one_pos_z_129 rows x y )) (PreH16 : (checked_neighbor_min_129 rows n x y 2 min )) ,
  (IntArray.undef_full data k )
|--
  “ (checked_neighbor_min_129 rows n x y 3 min ) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ”
  &&  (IntArray.undef_full data k )
).

Definition minPath_entail_wit_14_1_split_goal_1 := 
forall (rows: (@list (@list Z))) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z)  __default__List_Z (PreH1 : (y <= 0)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (one_pos_z_129 rows x y )) (PreH16 : (checked_neighbor_min_129 rows n x y 2 min )) ,
  (IntArray.undef_full data k )
|--
  “ (checked_neighbor_min_129 rows n x y 3 min ) ”
.

Definition minPath_entail_wit_14_1_split_goal_2 := 
forall (rows: (@list (@list Z))) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z)  __default__List_Z (PreH1 : (y <= 0)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (one_pos_z_129 rows x y )) (PreH16 : (checked_neighbor_min_129 rows n x y 2 min )) ,
  (IntArray.undef_full data k )
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ”
.

Definition minPath_entail_wit_14_1_split_goal_spatial := 
forall (rows: (@list (@list Z))) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z)  __default__List_Z (PreH1 : (y <= 0)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (one_pos_z_129 rows x y )) (PreH16 : (checked_neighbor_min_129 rows n x y 2 min )) ,
  (IntArray.undef_full data k )
|--
  (IntArray.undef_full data k )
.

Definition minPath_entail_wit_14_2 := 
(
forall (rows: (@list (@list Z))) (rp: Z) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) >= min)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (0 < y)) (PreH16 : (one_pos_z_129 rows x y )) (PreH17 : (checked_neighbor_min_129 rows n x y 2 min )) (PreH18 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full rp (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.missing_i grid n x rp rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> rp)
|--
  “ (out <> 0) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (one_pos_z_129 rows x y ) ” 
  &&  “ (checked_neighbor_min_129 rows n x y 3 min ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.full grid n rows )
) \/
(
forall (rows: (@list (@list Z))) (rp: Z) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) >= min)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (0 < y)) (PreH16 : (one_pos_z_129 rows x y )) (PreH17 : (checked_neighbor_min_129 rows n x y 2 min )) (PreH18 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full rp (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.missing_i grid n x rp rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> rp)
|--
  “ (checked_neighbor_min_129 rows n x y 3 min ) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ”
  &&  (IntArray.undef_full data k )
  **  (IntPtrArray2.full grid n rows )
).

Definition minPath_entail_wit_14_2_split_goal_1 := 
forall (rows: (@list (@list Z))) (rp: Z) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) >= min)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (0 < y)) (PreH16 : (one_pos_z_129 rows x y )) (PreH17 : (checked_neighbor_min_129 rows n x y 2 min )) (PreH18 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full rp (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.missing_i grid n x rp rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> rp)
|--
  “ (checked_neighbor_min_129 rows n x y 3 min ) ”
.

Definition minPath_entail_wit_14_2_split_goal_2 := 
forall (rows: (@list (@list Z))) (rp: Z) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) >= min)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (0 < y)) (PreH16 : (one_pos_z_129 rows x y )) (PreH17 : (checked_neighbor_min_129 rows n x y 2 min )) (PreH18 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full rp (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.missing_i grid n x rp rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> rp)
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ”
.

Definition minPath_entail_wit_14_2_split_goal_spatial := 
forall (rows: (@list (@list Z))) (rp: Z) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) >= min)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (0 < y)) (PreH16 : (one_pos_z_129 rows x y )) (PreH17 : (checked_neighbor_min_129 rows n x y 2 min )) (PreH18 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full rp (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.missing_i grid n x rp rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> rp)
|--
  (IntArray.undef_full data k )
  **  (IntPtrArray2.full grid n rows )
.

Definition minPath_entail_wit_14_3 := 
(
forall (rows: (@list (@list Z))) (rp: Z) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (0 < y)) (PreH16 : (one_pos_z_129 rows x y )) (PreH17 : (checked_neighbor_min_129 rows n x y 2 min )) (PreH18 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full rp (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.missing_i grid n x rp rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> rp)
|--
  “ (out <> 0) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (one_pos_z_129 rows x y ) ” 
  &&  “ (checked_neighbor_min_129 rows n x y 3 (Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.full grid n rows )
) \/
(
forall (rows: (@list (@list Z))) (rp: Z) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (0 < y)) (PreH16 : (one_pos_z_129 rows x y )) (PreH17 : (checked_neighbor_min_129 rows n x y 2 min )) (PreH18 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full rp (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.missing_i grid n x rp rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> rp)
|--
  “ (checked_neighbor_min_129 rows n x y 3 (Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) ) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ”
  &&  (IntArray.undef_full data k )
  **  (IntPtrArray2.full grid n rows )
).

Definition minPath_entail_wit_14_3_split_goal_1 := 
forall (rows: (@list (@list Z))) (rp: Z) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (0 < y)) (PreH16 : (one_pos_z_129 rows x y )) (PreH17 : (checked_neighbor_min_129 rows n x y 2 min )) (PreH18 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full rp (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.missing_i grid n x rp rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> rp)
|--
  “ (checked_neighbor_min_129 rows n x y 3 (Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) ) ”
.

Definition minPath_entail_wit_14_3_split_goal_2 := 
forall (rows: (@list (@list Z))) (rp: Z) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (0 < y)) (PreH16 : (one_pos_z_129 rows x y )) (PreH17 : (checked_neighbor_min_129 rows n x y 2 min )) (PreH18 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full rp (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.missing_i grid n x rp rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> rp)
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ”
.

Definition minPath_entail_wit_14_3_split_goal_spatial := 
forall (rows: (@list (@list Z))) (rp: Z) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (0 < y)) (PreH16 : (one_pos_z_129 rows x y )) (PreH17 : (checked_neighbor_min_129 rows n x y 2 min )) (PreH18 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full rp (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.missing_i grid n x rp rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> rp)
|--
  (IntArray.undef_full data k )
  **  (IntPtrArray2.full grid n rows )
.

Definition minPath_entail_wit_15 := 
(
forall (rows: (@list (@list Z))) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : (y < (n - 1 ))) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (one_pos_z_129 rows x y )) (PreH16 : (checked_neighbor_min_129 rows n x y 3 min )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.full grid n rows )
|--
  EX (rp: Z) ,
  “ (out <> 0) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ ((y + 1 ) < n) ” 
  &&  “ (one_pos_z_129 rows x y ) ” 
  &&  “ (checked_neighbor_min_129 rows n x y 3 min ) ” 
  &&  “ ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.missing_i grid n x rp rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> rp)
  **  (IntArray.full rp (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
) \/
(
forall (rows: (@list (@list Z))) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (row_ptr: Z)  __default__List_Z (PreH1 : (y < (n - 1 ))) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (one_pos_z_129 rows x y )) (PreH16 : (checked_neighbor_min_129 rows n x y 3 min )) ,
  (IntArray.full row_ptr (Zlength ((Znth x rows __default__List_Z))) (Znth x rows __default__List_Z) )
  **  (IntArray.undef_full data k )
|--
  “ ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ”
  &&  (IntArray.undef_full data k )
  **  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
).

Definition minPath_entail_wit_15_split_goal_1 := 
forall (rows: (@list (@list Z))) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (row_ptr: Z)  __default__List_Z (PreH1 : (y < (n - 1 ))) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (one_pos_z_129 rows x y )) (PreH16 : (checked_neighbor_min_129 rows n x y 3 min )) ,
  (IntArray.full row_ptr (Zlength ((Znth x rows __default__List_Z))) (Znth x rows __default__List_Z) )
  **  (IntArray.undef_full data k )
|--
  “ ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n) ”
.

Definition minPath_entail_wit_15_split_goal_2 := 
forall (rows: (@list (@list Z))) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (row_ptr: Z)  __default__List_Z (PreH1 : (y < (n - 1 ))) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (one_pos_z_129 rows x y )) (PreH16 : (checked_neighbor_min_129 rows n x y 3 min )) ,
  (IntArray.full row_ptr (Zlength ((Znth x rows __default__List_Z))) (Znth x rows __default__List_Z) )
  **  (IntArray.undef_full data k )
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ”
.

Definition minPath_entail_wit_15_split_goal_spatial := 
forall (rows: (@list (@list Z))) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (row_ptr: Z)  __default__List_Z (PreH1 : (y < (n - 1 ))) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (one_pos_z_129 rows x y )) (PreH16 : (checked_neighbor_min_129 rows n x y 3 min )) ,
  (IntArray.full row_ptr (Zlength ((Znth x rows __default__List_Z))) (Znth x rows __default__List_Z) )
  **  (IntArray.undef_full data k )
|--
  (IntArray.undef_full data k )
  **  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
.

Definition minPath_entail_wit_16_1 := 
(
forall (rows: (@list (@list Z))) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : (y >= (n - 1 ))) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (one_pos_z_129 rows x y )) (PreH16 : (checked_neighbor_min_129 rows n x y 3 min )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.full grid n rows )
|--
  “ (out <> 0) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (one_pos_z_129 rows x y ) ” 
  &&  “ (checked_neighbor_min_129 rows n x y 4 min ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.full grid n rows )
) \/
(
forall (rows: (@list (@list Z))) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z)  __default__List_Z (PreH1 : (y >= (n - 1 ))) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (one_pos_z_129 rows x y )) (PreH16 : (checked_neighbor_min_129 rows n x y 3 min )) ,
  (IntArray.undef_full data k )
|--
  “ (checked_neighbor_min_129 rows n x y 4 min ) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ”
  &&  (IntArray.undef_full data k )
).

Definition minPath_entail_wit_16_1_split_goal_1 := 
forall (rows: (@list (@list Z))) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z)  __default__List_Z (PreH1 : (y >= (n - 1 ))) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (one_pos_z_129 rows x y )) (PreH16 : (checked_neighbor_min_129 rows n x y 3 min )) ,
  (IntArray.undef_full data k )
|--
  “ (checked_neighbor_min_129 rows n x y 4 min ) ”
.

Definition minPath_entail_wit_16_1_split_goal_2 := 
forall (rows: (@list (@list Z))) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z)  __default__List_Z (PreH1 : (y >= (n - 1 ))) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (one_pos_z_129 rows x y )) (PreH16 : (checked_neighbor_min_129 rows n x y 3 min )) ,
  (IntArray.undef_full data k )
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ”
.

Definition minPath_entail_wit_16_1_split_goal_spatial := 
forall (rows: (@list (@list Z))) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z)  __default__List_Z (PreH1 : (y >= (n - 1 ))) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (one_pos_z_129 rows x y )) (PreH16 : (checked_neighbor_min_129 rows n x y 3 min )) ,
  (IntArray.undef_full data k )
|--
  (IntArray.undef_full data k )
.

Definition minPath_entail_wit_16_2 := 
(
forall (rows: (@list (@list Z))) (rp: Z) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0) >= min)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : ((y + 1 ) < n)) (PreH16 : (one_pos_z_129 rows x y )) (PreH17 : (checked_neighbor_min_129 rows n x y 3 min )) (PreH18 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full rp (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.missing_i grid n x rp rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> rp)
|--
  “ (out <> 0) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (one_pos_z_129 rows x y ) ” 
  &&  “ (checked_neighbor_min_129 rows n x y 4 min ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.full grid n rows )
) \/
(
forall (rows: (@list (@list Z))) (rp: Z) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0) >= min)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : ((y + 1 ) < n)) (PreH16 : (one_pos_z_129 rows x y )) (PreH17 : (checked_neighbor_min_129 rows n x y 3 min )) (PreH18 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full rp (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.missing_i grid n x rp rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> rp)
|--
  “ (checked_neighbor_min_129 rows n x y 4 min ) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ”
  &&  (IntArray.undef_full data k )
  **  (IntPtrArray2.full grid n rows )
).

Definition minPath_entail_wit_16_2_split_goal_1 := 
forall (rows: (@list (@list Z))) (rp: Z) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0) >= min)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : ((y + 1 ) < n)) (PreH16 : (one_pos_z_129 rows x y )) (PreH17 : (checked_neighbor_min_129 rows n x y 3 min )) (PreH18 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full rp (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.missing_i grid n x rp rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> rp)
|--
  “ (checked_neighbor_min_129 rows n x y 4 min ) ”
.

Definition minPath_entail_wit_16_2_split_goal_2 := 
forall (rows: (@list (@list Z))) (rp: Z) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0) >= min)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : ((y + 1 ) < n)) (PreH16 : (one_pos_z_129 rows x y )) (PreH17 : (checked_neighbor_min_129 rows n x y 3 min )) (PreH18 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full rp (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.missing_i grid n x rp rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> rp)
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ”
.

Definition minPath_entail_wit_16_2_split_goal_spatial := 
forall (rows: (@list (@list Z))) (rp: Z) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0) >= min)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : ((y + 1 ) < n)) (PreH16 : (one_pos_z_129 rows x y )) (PreH17 : (checked_neighbor_min_129 rows n x y 3 min )) (PreH18 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full rp (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.missing_i grid n x rp rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> rp)
|--
  (IntArray.undef_full data k )
  **  (IntPtrArray2.full grid n rows )
.

Definition minPath_entail_wit_16_3 := 
(
forall (rows: (@list (@list Z))) (rp: Z) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : ((y + 1 ) < n)) (PreH16 : (one_pos_z_129 rows x y )) (PreH17 : (checked_neighbor_min_129 rows n x y 3 min )) (PreH18 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full rp (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.missing_i grid n x rp rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> rp)
|--
  “ (out <> 0) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (one_pos_z_129 rows x y ) ” 
  &&  “ (checked_neighbor_min_129 rows n x y 4 (Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0) ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.full grid n rows )
) \/
(
forall (rows: (@list (@list Z))) (rp: Z) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : ((y + 1 ) < n)) (PreH16 : (one_pos_z_129 rows x y )) (PreH17 : (checked_neighbor_min_129 rows n x y 3 min )) (PreH18 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full rp (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.missing_i grid n x rp rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> rp)
|--
  “ (checked_neighbor_min_129 rows n x y 4 (Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0) ) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ”
  &&  (IntArray.undef_full data k )
  **  (IntPtrArray2.full grid n rows )
).

Definition minPath_entail_wit_16_3_split_goal_1 := 
forall (rows: (@list (@list Z))) (rp: Z) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : ((y + 1 ) < n)) (PreH16 : (one_pos_z_129 rows x y )) (PreH17 : (checked_neighbor_min_129 rows n x y 3 min )) (PreH18 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full rp (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.missing_i grid n x rp rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> rp)
|--
  “ (checked_neighbor_min_129 rows n x y 4 (Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0) ) ”
.

Definition minPath_entail_wit_16_3_split_goal_2 := 
forall (rows: (@list (@list Z))) (rp: Z) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : ((y + 1 ) < n)) (PreH16 : (one_pos_z_129 rows x y )) (PreH17 : (checked_neighbor_min_129 rows n x y 3 min )) (PreH18 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full rp (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.missing_i grid n x rp rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> rp)
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ”
.

Definition minPath_entail_wit_16_3_split_goal_spatial := 
forall (rows: (@list (@list Z))) (rp: Z) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n)) /\ (0 <= c_2)) /\ (c_2 < n)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : ((y + 1 ) < n)) (PreH16 : (one_pos_z_129 rows x y )) (PreH17 : (checked_neighbor_min_129 rows n x y 3 min )) (PreH18 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full rp (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.missing_i grid n x rp rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> rp)
|--
  (IntArray.undef_full data k )
  **  (IntPtrArray2.full grid n rows )
.

Definition minPath_entail_wit_17 := 
(
forall (rows: (@list (@list Z))) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : (out <> 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : ((n * n ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n)) (PreH8 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH9 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH10 : (0 <= x)) (PreH11 : (x < n)) (PreH12 : (0 <= y)) (PreH13 : (y < n)) (PreH14 : (one_pos_z_129 rows x y )) (PreH15 : (checked_neighbor_min_129 rows n x y 4 min )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.full grid n rows )
|--
  “ (out <> 0) ” 
  &&  “ (1 <= min) ” 
  &&  “ (min <= (n * n )) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ (min_neighbor_state_129 rows n x y min ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.full grid n rows )
) \/
(
forall (rows: (@list (@list Z))) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z)  __default__List_Z (PreH1 : (out <> 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : ((n * n ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n)) (PreH8 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH9 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH10 : (0 <= x)) (PreH11 : (x < n)) (PreH12 : (0 <= y)) (PreH13 : (y < n)) (PreH14 : (one_pos_z_129 rows x y )) (PreH15 : (checked_neighbor_min_129 rows n x y 4 min )) ,
  (IntArray.undef_full data k )
|--
  “ (min_neighbor_state_129 rows n x y min ) ” 
  &&  “ (min <= (n * n )) ” 
  &&  “ (1 <= min) ”
  &&  (IntArray.undef_full data k )
).

Definition minPath_entail_wit_17_split_goal_1 := 
forall (rows: (@list (@list Z))) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z)  __default__List_Z (PreH1 : (out <> 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : ((n * n ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n)) (PreH8 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH9 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH10 : (0 <= x)) (PreH11 : (x < n)) (PreH12 : (0 <= y)) (PreH13 : (y < n)) (PreH14 : (one_pos_z_129 rows x y )) (PreH15 : (checked_neighbor_min_129 rows n x y 4 min )) ,
  (IntArray.undef_full data k )
|--
  “ (min_neighbor_state_129 rows n x y min ) ”
.

Definition minPath_entail_wit_17_split_goal_2 := 
forall (rows: (@list (@list Z))) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z)  __default__List_Z (PreH1 : (out <> 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : ((n * n ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n)) (PreH8 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH9 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH10 : (0 <= x)) (PreH11 : (x < n)) (PreH12 : (0 <= y)) (PreH13 : (y < n)) (PreH14 : (one_pos_z_129 rows x y )) (PreH15 : (checked_neighbor_min_129 rows n x y 4 min )) ,
  (IntArray.undef_full data k )
|--
  “ (min <= (n * n )) ”
.

Definition minPath_entail_wit_17_split_goal_3 := 
forall (rows: (@list (@list Z))) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z)  __default__List_Z (PreH1 : (out <> 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : ((n * n ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n)) (PreH8 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH9 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH10 : (0 <= x)) (PreH11 : (x < n)) (PreH12 : (0 <= y)) (PreH13 : (y < n)) (PreH14 : (one_pos_z_129 rows x y )) (PreH15 : (checked_neighbor_min_129 rows n x y 4 min )) ,
  (IntArray.undef_full data k )
|--
  “ (1 <= min) ”
.

Definition minPath_entail_wit_17_split_goal_spatial := 
forall (rows: (@list (@list Z))) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z)  __default__List_Z (PreH1 : (out <> 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : ((n * n ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n)) (PreH8 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH9 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH10 : (0 <= x)) (PreH11 : (x < n)) (PreH12 : (0 <= y)) (PreH13 : (y < n)) (PreH14 : (one_pos_z_129 rows x y )) (PreH15 : (checked_neighbor_min_129 rows n x y 4 min )) ,
  (IntArray.undef_full data k )
|--
  (IntArray.undef_full data k )
.

Definition minPath_entail_wit_18 := 
(
forall (rows: (@list (@list Z))) (out: Z) (min: Z) (n: Z) (k: Z) (y: Z) (x: Z) (data: Z) (grid: Z) (PreH1 : (out <> 0)) (PreH2 : (1 <= min)) (PreH3 : (min <= (n * n ))) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : (min_neighbor_state_129 rows n x y min )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.full grid n rows )
|--
  EX (output: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (1 <= min) ” 
  &&  “ (min <= (n * n )) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ (min_neighbor_state_129 rows n x y min ) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= k) ” 
  &&  “ (output_prefix_129 k min 0 output ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.seg data 0 0 output )
  **  (IntArray.undef_seg data 0 k )
  **  (IntPtrArray2.full grid n rows )
) \/
(
forall (rows: (@list (@list Z))) (out: Z) (min: Z) (n: Z) (k: Z) (y: Z) (x: Z) (PreH1 : (out <> 0)) (PreH2 : (1 <= min)) (PreH3 : (min <= (n * n ))) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : (min_neighbor_state_129 rows n x y min )) ,
  TT && emp 
|--
  “ (output_prefix_129 k min 0 (@nil Z) ) ”
  &&  emp
).

Definition minPath_entail_wit_18_split_goal_1 := 
forall (rows: (@list (@list Z))) (out: Z) (min: Z) (n: Z) (k: Z) (y: Z) (x: Z) (PreH1 : (out <> 0)) (PreH2 : (1 <= min)) (PreH3 : (min <= (n * n ))) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : (min_neighbor_state_129 rows n x y min )) ,
  TT && emp 
|--
  “ (output_prefix_129 k min 0 (@nil Z) ) ”
.

Definition minPath_entail_wit_19_1 := 
(
forall (rows: (@list (@list Z))) (grid: Z) (data: Z) (output_2: (@list Z)) (t: Z) (x: Z) (y: Z) (k: Z) (n: Z) (min: Z) (out: Z) (PreH1 : ((t % ( 2 ) ) = 0)) (PreH2 : (t < k)) (PreH3 : (out <> 0)) (PreH4 : (1 <= min)) (PreH5 : (min <= (n * n ))) (PreH6 : (1 <= k)) (PreH7 : (k < INT_MAX)) (PreH8 : (min_neighbor_state_129 rows n x y min )) (PreH9 : (0 <= t)) (PreH10 : (t <= k)) (PreH11 : (output_prefix_129 k min t output_2 )) ,
  (IntArray.seg data 0 (t + 1 ) (app (output_2) ((cons (1) ((@nil Z))))) )
  **  (IntArray.undef_seg data (t + 1 ) k )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntPtrArray2.full grid n rows )
|--
  EX (output: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (1 <= min) ” 
  &&  “ (min <= (n * n )) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ (min_neighbor_state_129 rows n x y min ) ” 
  &&  “ (0 <= (t + 1 )) ” 
  &&  “ ((t + 1 ) <= k) ” 
  &&  “ (output_prefix_129 k min (t + 1 ) output ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.seg data 0 (t + 1 ) output )
  **  (IntArray.undef_seg data (t + 1 ) k )
  **  (IntPtrArray2.full grid n rows )
) \/
(
forall (rows: (@list (@list Z))) (output_2: (@list Z)) (t: Z) (x: Z) (y: Z) (k: Z) (n: Z) (min: Z) (out: Z) (PreH1 : ((t % ( 2 ) ) = 0)) (PreH2 : (t < k)) (PreH3 : (out <> 0)) (PreH4 : (1 <= min)) (PreH5 : (min <= (n * n ))) (PreH6 : (1 <= k)) (PreH7 : (k < INT_MAX)) (PreH8 : (min_neighbor_state_129 rows n x y min )) (PreH9 : (0 <= t)) (PreH10 : (t <= k)) (PreH11 : (output_prefix_129 k min t output_2 )) ,
  TT && emp 
|--
  “ (output_prefix_129 k min (t + 1 ) (app (output_2) ((cons (1) ((@nil Z))))) ) ”
  &&  emp
).

Definition minPath_entail_wit_19_1_split_goal_1 := 
forall (rows: (@list (@list Z))) (output_2: (@list Z)) (t: Z) (x: Z) (y: Z) (k: Z) (n: Z) (min: Z) (out: Z) (PreH1 : ((t % ( 2 ) ) = 0)) (PreH2 : (t < k)) (PreH3 : (out <> 0)) (PreH4 : (1 <= min)) (PreH5 : (min <= (n * n ))) (PreH6 : (1 <= k)) (PreH7 : (k < INT_MAX)) (PreH8 : (min_neighbor_state_129 rows n x y min )) (PreH9 : (0 <= t)) (PreH10 : (t <= k)) (PreH11 : (output_prefix_129 k min t output_2 )) ,
  TT && emp 
|--
  “ (output_prefix_129 k min (t + 1 ) (app (output_2) ((cons (1) ((@nil Z))))) ) ”
.

Definition minPath_entail_wit_19_2 := 
(
forall (rows: (@list (@list Z))) (grid: Z) (data: Z) (output_2: (@list Z)) (t: Z) (x: Z) (y: Z) (k: Z) (n: Z) (min: Z) (out: Z) (PreH1 : ((t % ( 2 ) ) <> 0)) (PreH2 : (t < k)) (PreH3 : (out <> 0)) (PreH4 : (1 <= min)) (PreH5 : (min <= (n * n ))) (PreH6 : (1 <= k)) (PreH7 : (k < INT_MAX)) (PreH8 : (min_neighbor_state_129 rows n x y min )) (PreH9 : (0 <= t)) (PreH10 : (t <= k)) (PreH11 : (output_prefix_129 k min t output_2 )) ,
  (IntArray.seg data 0 (t + 1 ) (app (output_2) ((cons (min) ((@nil Z))))) )
  **  (IntArray.undef_seg data (t + 1 ) k )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntPtrArray2.full grid n rows )
|--
  EX (output: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (1 <= min) ” 
  &&  “ (min <= (n * n )) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ (min_neighbor_state_129 rows n x y min ) ” 
  &&  “ (0 <= (t + 1 )) ” 
  &&  “ ((t + 1 ) <= k) ” 
  &&  “ (output_prefix_129 k min (t + 1 ) output ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.seg data 0 (t + 1 ) output )
  **  (IntArray.undef_seg data (t + 1 ) k )
  **  (IntPtrArray2.full grid n rows )
) \/
(
forall (rows: (@list (@list Z))) (output_2: (@list Z)) (t: Z) (x: Z) (y: Z) (k: Z) (n: Z) (min: Z) (out: Z) (PreH1 : ((t % ( 2 ) ) <> 0)) (PreH2 : (t < k)) (PreH3 : (out <> 0)) (PreH4 : (1 <= min)) (PreH5 : (min <= (n * n ))) (PreH6 : (1 <= k)) (PreH7 : (k < INT_MAX)) (PreH8 : (min_neighbor_state_129 rows n x y min )) (PreH9 : (0 <= t)) (PreH10 : (t <= k)) (PreH11 : (output_prefix_129 k min t output_2 )) ,
  TT && emp 
|--
  “ (output_prefix_129 k min (t + 1 ) (app (output_2) ((cons (min) ((@nil Z))))) ) ”
  &&  emp
).

Definition minPath_entail_wit_19_2_split_goal_1 := 
forall (rows: (@list (@list Z))) (output_2: (@list Z)) (t: Z) (x: Z) (y: Z) (k: Z) (n: Z) (min: Z) (out: Z) (PreH1 : ((t % ( 2 ) ) <> 0)) (PreH2 : (t < k)) (PreH3 : (out <> 0)) (PreH4 : (1 <= min)) (PreH5 : (min <= (n * n ))) (PreH6 : (1 <= k)) (PreH7 : (k < INT_MAX)) (PreH8 : (min_neighbor_state_129 rows n x y min )) (PreH9 : (0 <= t)) (PreH10 : (t <= k)) (PreH11 : (output_prefix_129 k min t output_2 )) ,
  TT && emp 
|--
  “ (output_prefix_129 k min (t + 1 ) (app (output_2) ((cons (min) ((@nil Z))))) ) ”
.

Definition minPath_entail_wit_20 := 
(
forall (rows: (@list (@list Z))) (grid: Z) (data: Z) (output_2: (@list Z)) (t: Z) (x: Z) (y: Z) (k: Z) (n: Z) (min: Z) (out: Z) (PreH1 : (t >= k)) (PreH2 : (out <> 0)) (PreH3 : (1 <= min)) (PreH4 : (min <= (n * n ))) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : (min_neighbor_state_129 rows n x y min )) (PreH8 : (0 <= t)) (PreH9 : (t <= k)) (PreH10 : (output_prefix_129 k min t output_2 )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.seg data 0 t output_2 )
  **  (IntArray.undef_seg data t k )
  **  (IntPtrArray2.full grid n rows )
|--
  EX (output: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (t = k) ” 
  &&  “ (1 <= min) ” 
  &&  “ (min <= (n * n )) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ (min_neighbor_state_129 rows n x y min ) ” 
  &&  “ (output_prefix_129 k min k output ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.full data k output )
  **  (IntPtrArray2.full grid n rows )
) \/
(
forall (rows: (@list (@list Z))) (data: Z) (output_2: (@list Z)) (t: Z) (x: Z) (y: Z) (k: Z) (n: Z) (min: Z) (out: Z) (PreH1 : (t >= k)) (PreH2 : (out <> 0)) (PreH3 : (1 <= min)) (PreH4 : (min <= (n * n ))) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : (min_neighbor_state_129 rows n x y min )) (PreH8 : (0 <= t)) (PreH9 : (t <= k)) (PreH10 : (output_prefix_129 k min t output_2 )) ,
  (IntArray.seg data 0 t output_2 )
|--
  EX (output: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ (t = k) ” 
  &&  “ (1 <= min) ” 
  &&  “ (min <= (n * n )) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ (min_neighbor_state_129 rows n x y min ) ” 
  &&  “ (output_prefix_129 k min k output ) ”
  &&  (IntArray.full data k output )
).

Definition minPath_return_wit_1 := 
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (output: (@list Z)) (out: Z) (t: Z) (k: Z) (min: Z) (n: Z) (y: Z) (x: Z) (data_2: Z) (grid: Z) (PreH1 : (out <> 0)) (PreH2 : (t = k)) (PreH3 : (1 <= min)) (PreH4 : (min <= (n * n ))) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : (min_neighbor_state_129 rows n x y min )) (PreH8 : (output_prefix_129 k min k output )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.full data_2 k output )
  **  (IntPtrArray2.full grid n rows )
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
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (output: (@list Z)) (out: Z) (t: Z) (k: Z) (min: Z) (n: Z) (y: Z) (x: Z) (data_2: Z) (grid: Z) (PreH1 : (out <> 0)) (PreH2 : (t = k)) (PreH3 : (1 <= min)) (PreH4 : (min <= (n * n ))) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : (min_neighbor_state_129 rows n x y min )) (PreH8 : (output_prefix_129 k min k output )) ,
  (IntArray.full data_2 k output )
  **  (IntPtrArray2.full grid n rows )
|--
  EX (output_l: (@list Z))  (minv: Z) ,
  “ (k = k_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (1 <= minv) ” 
  &&  “ (minv <= (n_pre * n_pre )) ” 
  &&  “ (problem_129_spec_z rows k_pre output_l ) ”
  &&  (IntPtrArray2.full grid_pre n_pre rows )
  **  (IntArray.full data_2 k_pre output_l )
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
forall (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (grid: Z) (row_ptr: Z) (data: Z) (x: Z) (y: Z) (j: Z) (i: Z) (k: Z) (n: Z) (out: Z)  __default__List_Z (PreH1 : (j < n)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH10 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= one_x)) (PreH12 : (one_x < n)) (PreH13 : (0 <= one_y)) (PreH14 : (one_y < n)) (PreH15 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j <= n)) (PreH20 : (find_one_scan_state_129 rows n i j x y )) (PreH21 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.missing_i grid n i row_ptr rows )
  **  (((grid + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
|--
  “ (j < n) ” 
  &&  “ (out <> 0) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (0 <= one_x) ” 
  &&  “ (one_x < n) ” 
  &&  “ (0 <= one_y) ” 
  &&  “ (one_y < n) ” 
  &&  “ ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= n) ” 
  &&  “ (find_one_scan_state_129 rows n i j x y ) ” 
  &&  “ ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n) ”
  &&  (((row_ptr + (j * sizeof(INT) ) )) # Int  |-> (Znth j (Znth (i) (rows) ((@nil Z))) 0))
  **  (IntArray.missing_i row_ptr j 0 (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.missing_i grid n i row_ptr rows )
  **  (((grid + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
.

Definition minPath_partial_solve_wit_4 := 
forall (rows: (@list (@list Z))) (rp: Z) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : (out <> 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : ((n * n ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n)) (PreH8 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH9 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH10 : (0 <= x)) (PreH11 : (x < n)) (PreH12 : (0 <= y)) (PreH13 : (y < n)) (PreH14 : (0 <= (x - 1 ))) (PreH15 : ((x - 1 ) < n)) (PreH16 : (one_pos_z_129 rows x y )) (PreH17 : (checked_neighbor_min_129 rows n x y 0 min )) (PreH18 : ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.missing_i grid n (x - 1 ) rp rows )
  **  (((grid + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> rp)
  **  (IntArray.full rp (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
|--
  “ (out <> 0) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (0 <= (x - 1 )) ” 
  &&  “ ((x - 1 ) < n) ” 
  &&  “ (one_pos_z_129 rows x y ) ” 
  &&  “ (checked_neighbor_min_129 rows n x y 0 min ) ” 
  &&  “ ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n) ”
  &&  (((rp + (y * sizeof(INT) ) )) # Int  |-> (Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0))
  **  (IntArray.missing_i rp y 0 (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.missing_i grid n (x - 1 ) rp rows )
  **  (((grid + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> rp)
.

Definition minPath_partial_solve_wit_5 := 
forall (rows: (@list (@list Z))) (rp: Z) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) < min)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH10 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (0 <= (x - 1 ))) (PreH16 : ((x - 1 ) < n)) (PreH17 : (one_pos_z_129 rows x y )) (PreH18 : (checked_neighbor_min_129 rows n x y 0 min )) (PreH19 : ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full rp (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.missing_i grid n (x - 1 ) rp rows )
  **  (((grid + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> rp)
|--
  “ ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) < min) ” 
  &&  “ (out <> 0) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (0 <= (x - 1 )) ” 
  &&  “ ((x - 1 ) < n) ” 
  &&  “ (one_pos_z_129 rows x y ) ” 
  &&  “ (checked_neighbor_min_129 rows n x y 0 min ) ” 
  &&  “ ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n) ”
  &&  (((rp + (y * sizeof(INT) ) )) # Int  |-> (Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0))
  **  (IntArray.missing_i rp y 0 (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.missing_i grid n (x - 1 ) rp rows )
  **  (((grid + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> rp)
.

Definition minPath_partial_solve_wit_6 := 
forall (rows: (@list (@list Z))) (rp: Z) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : (out <> 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : ((n * n ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n)) (PreH8 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH9 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH10 : (0 <= x)) (PreH11 : (x < n)) (PreH12 : (0 <= y)) (PreH13 : (y < n)) (PreH14 : (0 <= (x + 1 ))) (PreH15 : ((x + 1 ) < n)) (PreH16 : (one_pos_z_129 rows x y )) (PreH17 : (checked_neighbor_min_129 rows n x y 1 min )) (PreH18 : ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.missing_i grid n (x + 1 ) rp rows )
  **  (((grid + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> rp)
  **  (IntArray.full rp (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
|--
  “ (out <> 0) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (0 <= (x + 1 )) ” 
  &&  “ ((x + 1 ) < n) ” 
  &&  “ (one_pos_z_129 rows x y ) ” 
  &&  “ (checked_neighbor_min_129 rows n x y 1 min ) ” 
  &&  “ ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n) ”
  &&  (((rp + (y * sizeof(INT) ) )) # Int  |-> (Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0))
  **  (IntArray.missing_i rp y 0 (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.missing_i grid n (x + 1 ) rp rows )
  **  (((grid + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> rp)
.

Definition minPath_partial_solve_wit_7 := 
forall (rows: (@list (@list Z))) (rp: Z) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) < min)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH10 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (0 <= (x + 1 ))) (PreH16 : ((x + 1 ) < n)) (PreH17 : (one_pos_z_129 rows x y )) (PreH18 : (checked_neighbor_min_129 rows n x y 1 min )) (PreH19 : ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full rp (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.missing_i grid n (x + 1 ) rp rows )
  **  (((grid + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> rp)
|--
  “ ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) < min) ” 
  &&  “ (out <> 0) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (0 <= (x + 1 )) ” 
  &&  “ ((x + 1 ) < n) ” 
  &&  “ (one_pos_z_129 rows x y ) ” 
  &&  “ (checked_neighbor_min_129 rows n x y 1 min ) ” 
  &&  “ ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n) ”
  &&  (((rp + (y * sizeof(INT) ) )) # Int  |-> (Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0))
  **  (IntArray.missing_i rp y 0 (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.missing_i grid n (x + 1 ) rp rows )
  **  (((grid + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> rp)
.

Definition minPath_partial_solve_wit_8 := 
forall (rows: (@list (@list Z))) (rp: Z) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : (out <> 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : ((n * n ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n)) (PreH8 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH9 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH10 : (0 <= x)) (PreH11 : (x < n)) (PreH12 : (0 <= y)) (PreH13 : (y < n)) (PreH14 : (0 < y)) (PreH15 : (one_pos_z_129 rows x y )) (PreH16 : (checked_neighbor_min_129 rows n x y 2 min )) (PreH17 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.missing_i grid n x rp rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> rp)
  **  (IntArray.full rp (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
|--
  “ (out <> 0) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (0 < y) ” 
  &&  “ (one_pos_z_129 rows x y ) ” 
  &&  “ (checked_neighbor_min_129 rows n x y 2 min ) ” 
  &&  “ ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n) ”
  &&  (((rp + ((y - 1 ) * sizeof(INT) ) )) # Int  |-> (Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0))
  **  (IntArray.missing_i rp (y - 1 ) 0 (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.missing_i grid n x rp rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> rp)
.

Definition minPath_partial_solve_wit_9 := 
forall (rows: (@list (@list Z))) (rp: Z) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH10 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (0 < y)) (PreH16 : (one_pos_z_129 rows x y )) (PreH17 : (checked_neighbor_min_129 rows n x y 2 min )) (PreH18 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full rp (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.missing_i grid n x rp rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> rp)
|--
  “ ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min) ” 
  &&  “ (out <> 0) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (0 < y) ” 
  &&  “ (one_pos_z_129 rows x y ) ” 
  &&  “ (checked_neighbor_min_129 rows n x y 2 min ) ” 
  &&  “ ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n) ”
  &&  (((rp + ((y - 1 ) * sizeof(INT) ) )) # Int  |-> (Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0))
  **  (IntArray.missing_i rp (y - 1 ) 0 (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.missing_i grid n x rp rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> rp)
.

Definition minPath_partial_solve_wit_10 := 
forall (rows: (@list (@list Z))) (rp: Z) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : (out <> 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : ((n * n ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n)) (PreH8 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH9 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH10 : (0 <= x)) (PreH11 : (x < n)) (PreH12 : (0 <= y)) (PreH13 : (y < n)) (PreH14 : ((y + 1 ) < n)) (PreH15 : (one_pos_z_129 rows x y )) (PreH16 : (checked_neighbor_min_129 rows n x y 3 min )) (PreH17 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.missing_i grid n x rp rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> rp)
  **  (IntArray.full rp (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
|--
  “ (out <> 0) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ ((y + 1 ) < n) ” 
  &&  “ (one_pos_z_129 rows x y ) ” 
  &&  “ (checked_neighbor_min_129 rows n x y 3 min ) ” 
  &&  “ ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n) ”
  &&  (((rp + ((y + 1 ) * sizeof(INT) ) )) # Int  |-> (Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0))
  **  (IntArray.missing_i rp (y + 1 ) 0 (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.missing_i grid n x rp rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> rp)
.

Definition minPath_partial_solve_wit_11 := 
forall (rows: (@list (@list Z))) (rp: Z) (out: Z) (n: Z) (k: Z) (x: Z) (y: Z) (min: Z) (data: Z) (grid: Z)  __default__List_Z (PreH1 : ((Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH2 : (out <> 0)) (PreH3 : (2 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= k)) (PreH6 : (k < INT_MAX)) (PreH7 : ((n * n ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n)) (PreH9 : forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n))) (PreH10 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n ))))) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : ((y + 1 ) < n)) (PreH16 : (one_pos_z_129 rows x y )) (PreH17 : (checked_neighbor_min_129 rows n x y 3 min )) (PreH18 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) ,
  (IntArray.full rp (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.missing_i grid n x rp rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> rp)
|--
  “ ((Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min) ” 
  &&  “ (out <> 0) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ ((n * n ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n)) -> ((Zlength ((Znth r rows __default__List_Z))) = n)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n * n )))) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ ((y + 1 ) < n) ” 
  &&  “ (one_pos_z_129 rows x y ) ” 
  &&  “ (checked_neighbor_min_129 rows n x y 3 min ) ” 
  &&  “ ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n) ”
  &&  (((rp + ((y + 1 ) * sizeof(INT) ) )) # Int  |-> (Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0))
  **  (IntArray.missing_i rp (y + 1 ) 0 (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.undef_full data k )
  **  (IntPtrArray2.missing_i grid n x rp rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> rp)
.

Definition minPath_partial_solve_wit_12 := 
forall (rows: (@list (@list Z))) (grid: Z) (data: Z) (output: (@list Z)) (t: Z) (x: Z) (y: Z) (k: Z) (n: Z) (min: Z) (out: Z) (PreH1 : ((t % ( 2 ) ) = 0)) (PreH2 : (t < k)) (PreH3 : (out <> 0)) (PreH4 : (1 <= min)) (PreH5 : (min <= (n * n ))) (PreH6 : (1 <= k)) (PreH7 : (k < INT_MAX)) (PreH8 : (min_neighbor_state_129 rows n x y min )) (PreH9 : (0 <= t)) (PreH10 : (t <= k)) (PreH11 : (output_prefix_129 k min t output )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.seg data 0 t output )
  **  (IntArray.undef_seg data t k )
  **  (IntPtrArray2.full grid n rows )
|--
  “ ((t % ( 2 ) ) = 0) ” 
  &&  “ (t < k) ” 
  &&  “ (out <> 0) ” 
  &&  “ (1 <= min) ” 
  &&  “ (min <= (n * n )) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ (min_neighbor_state_129 rows n x y min ) ” 
  &&  “ (0 <= t) ” 
  &&  “ (t <= k) ” 
  &&  “ (output_prefix_129 k min t output ) ”
  &&  (((data + (t * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg data (t + 1 ) k )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.seg data 0 t output )
  **  (IntPtrArray2.full grid n rows )
.

Definition minPath_partial_solve_wit_13 := 
forall (rows: (@list (@list Z))) (grid: Z) (data: Z) (output: (@list Z)) (t: Z) (x: Z) (y: Z) (k: Z) (n: Z) (min: Z) (out: Z) (PreH1 : ((t % ( 2 ) ) <> 0)) (PreH2 : (t < k)) (PreH3 : (out <> 0)) (PreH4 : (1 <= min)) (PreH5 : (min <= (n * n ))) (PreH6 : (1 <= k)) (PreH7 : (k < INT_MAX)) (PreH8 : (min_neighbor_state_129 rows n x y min )) (PreH9 : (0 <= t)) (PreH10 : (t <= k)) (PreH11 : (output_prefix_129 k min t output )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.seg data 0 t output )
  **  (IntArray.undef_seg data t k )
  **  (IntPtrArray2.full grid n rows )
|--
  “ ((t % ( 2 ) ) <> 0) ” 
  &&  “ (t < k) ” 
  &&  “ (out <> 0) ” 
  &&  “ (1 <= min) ” 
  &&  “ (min <= (n * n )) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ (min_neighbor_state_129 rows n x y min ) ” 
  &&  “ (0 <= t) ” 
  &&  “ (t <= k) ” 
  &&  “ (output_prefix_129 k min t output ) ”
  &&  (((data + (t * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg data (t + 1 ) k )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k)
  **  (IntArray.seg data 0 t output )
  **  (IntPtrArray2.full grid n rows )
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
Axiom proof_of_minPath_entail_wit_11 : minPath_entail_wit_11.
Axiom proof_of_minPath_entail_wit_12_1 : minPath_entail_wit_12_1.
Axiom proof_of_minPath_entail_wit_12_2 : minPath_entail_wit_12_2.
Axiom proof_of_minPath_entail_wit_12_3 : minPath_entail_wit_12_3.
Axiom proof_of_minPath_entail_wit_13 : minPath_entail_wit_13.
Axiom proof_of_minPath_entail_wit_14_1 : minPath_entail_wit_14_1.
Axiom proof_of_minPath_entail_wit_14_2 : minPath_entail_wit_14_2.
Axiom proof_of_minPath_entail_wit_14_3 : minPath_entail_wit_14_3.
Axiom proof_of_minPath_entail_wit_15 : minPath_entail_wit_15.
Axiom proof_of_minPath_entail_wit_16_1 : minPath_entail_wit_16_1.
Axiom proof_of_minPath_entail_wit_16_2 : minPath_entail_wit_16_2.
Axiom proof_of_minPath_entail_wit_16_3 : minPath_entail_wit_16_3.
Axiom proof_of_minPath_entail_wit_17 : minPath_entail_wit_17.
Axiom proof_of_minPath_entail_wit_18 : minPath_entail_wit_18.
Axiom proof_of_minPath_entail_wit_19_1 : minPath_entail_wit_19_1.
Axiom proof_of_minPath_entail_wit_19_2 : minPath_entail_wit_19_2.
Axiom proof_of_minPath_entail_wit_20 : minPath_entail_wit_20.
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
