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
forall (k_pre: Z) (n_pre: Z) (rows: (@list (@list Z))) (row_ptr: Z) (i: Z) (out: Z) (data: Z) (out_data: Z) (x: Z) (y: Z) (grid: Z)  __default__List_Z (PreH1 : (0 <= i)) (PreH2 : (i < n_pre)) (PreH3 : (2 <= n_pre)) (PreH4 : (n_pre <= 100)) (PreH5 : (1 <= k_pre)) (PreH6 : (k_pre < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (data = out_data)) (PreH9 : (0 <= x)) (PreH10 : (x < n_pre)) (PreH11 : (0 <= y)) (PreH12 : (y < n_pre)) (PreH13 : ((Zlength (rows)) = n_pre)) (PreH14 : (problem_129_pre_z rows k_pre )) (PreH15 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH16 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH17 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre)) (PreH18 : (find_one_scan_state_129 rows n_pre i 0 x y )) (PreH19 : (out_data = data)) ,
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n_pre i row_ptr rows )
  **  (((grid + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (IntArray.undef_full data k_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition minPath_safety_wit_5 := 
forall (k_pre: Z) (n_pre: Z) (rows: (@list (@list Z))) (grid: Z) (row_ptr: Z) (y: Z) (x: Z) (out_data: Z) (data: Z) (out: Z) (i: Z) (j: Z)  __default__List_Z (PreH1 : (j < n_pre)) (PreH2 : (0 <= j)) (PreH3 : (j <= n_pre)) (PreH4 : (0 <= i)) (PreH5 : (i < n_pre)) (PreH6 : (2 <= n_pre)) (PreH7 : (n_pre <= 100)) (PreH8 : (1 <= k_pre)) (PreH9 : (k_pre < INT_MAX)) (PreH10 : (out <> 0)) (PreH11 : (data = out_data)) (PreH12 : (0 <= x)) (PreH13 : (x < n_pre)) (PreH14 : (0 <= y)) (PreH15 : (y < n_pre)) (PreH16 : ((Zlength (rows)) = n_pre)) (PreH17 : (problem_129_pre_z rows k_pre )) (PreH18 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH19 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH20 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre)) (PreH21 : (find_one_scan_state_129 rows n_pre i j x y )) (PreH22 : (out_data = data)) ,
  (IntArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n_pre i row_ptr rows )
  **  (((grid + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.undef_full data k_pre )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_6 := 
forall (k_pre: Z) (n_pre: Z) (rows: (@list (@list Z))) (grid: Z) (row_ptr: Z) (y: Z) (x: Z) (out_data: Z) (data: Z) (out: Z) (i: Z) (j: Z)  __default__List_Z (PreH1 : ((Znth j (Znth (i) (rows) ((@nil Z))) 0) = 1)) (PreH2 : (j < n_pre)) (PreH3 : (0 <= j)) (PreH4 : (j <= n_pre)) (PreH5 : (0 <= i)) (PreH6 : (i < n_pre)) (PreH7 : (2 <= n_pre)) (PreH8 : (n_pre <= 100)) (PreH9 : (1 <= k_pre)) (PreH10 : (k_pre < INT_MAX)) (PreH11 : (out <> 0)) (PreH12 : (data = out_data)) (PreH13 : (0 <= x)) (PreH14 : (x < n_pre)) (PreH15 : (0 <= y)) (PreH16 : (y < n_pre)) (PreH17 : ((Zlength (rows)) = n_pre)) (PreH18 : (problem_129_pre_z rows k_pre )) (PreH19 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH20 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH21 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre)) (PreH22 : (find_one_scan_state_129 rows n_pre i j x y )) (PreH23 : (out_data = data)) ,
  (IntArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "x" ) )) # Int  |-> i)
  **  ((( &( "y" ) )) # Int  |-> j)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n_pre i row_ptr rows )
  **  (((grid + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.undef_full data k_pre )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition minPath_safety_wit_7 := 
forall (k_pre: Z) (n_pre: Z) (rows: (@list (@list Z))) (grid: Z) (row_ptr: Z) (y: Z) (x: Z) (out_data: Z) (data: Z) (out: Z) (i: Z) (j: Z)  __default__List_Z (PreH1 : ((Znth j (Znth (i) (rows) ((@nil Z))) 0) <> 1)) (PreH2 : (j < n_pre)) (PreH3 : (0 <= j)) (PreH4 : (j <= n_pre)) (PreH5 : (0 <= i)) (PreH6 : (i < n_pre)) (PreH7 : (2 <= n_pre)) (PreH8 : (n_pre <= 100)) (PreH9 : (1 <= k_pre)) (PreH10 : (k_pre < INT_MAX)) (PreH11 : (out <> 0)) (PreH12 : (data = out_data)) (PreH13 : (0 <= x)) (PreH14 : (x < n_pre)) (PreH15 : (0 <= y)) (PreH16 : (y < n_pre)) (PreH17 : ((Zlength (rows)) = n_pre)) (PreH18 : (problem_129_pre_z rows k_pre )) (PreH19 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH20 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH21 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre)) (PreH22 : (find_one_scan_state_129 rows n_pre i j x y )) (PreH23 : (out_data = data)) ,
  (IntArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n_pre i row_ptr rows )
  **  (((grid + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.undef_full data k_pre )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition minPath_safety_wit_8 := 
forall (k_pre: Z) (n_pre: Z) (rows: (@list (@list Z))) (grid: Z) (row_ptr: Z) (y: Z) (x: Z) (out_data: Z) (data: Z) (out: Z) (i: Z) (j: Z)  __default__List_Z (PreH1 : (j >= n_pre)) (PreH2 : (0 <= j)) (PreH3 : (j <= n_pre)) (PreH4 : (0 <= i)) (PreH5 : (i < n_pre)) (PreH6 : (2 <= n_pre)) (PreH7 : (n_pre <= 100)) (PreH8 : (1 <= k_pre)) (PreH9 : (k_pre < INT_MAX)) (PreH10 : (out <> 0)) (PreH11 : (data = out_data)) (PreH12 : (0 <= x)) (PreH13 : (x < n_pre)) (PreH14 : (0 <= y)) (PreH15 : (y < n_pre)) (PreH16 : ((Zlength (rows)) = n_pre)) (PreH17 : (problem_129_pre_z rows k_pre )) (PreH18 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH19 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH20 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre)) (PreH21 : (find_one_scan_state_129 rows n_pre i j x y )) (PreH22 : (out_data = data)) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n_pre i row_ptr rows )
  **  (((grid + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (IntArray.undef_full data k_pre )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition minPath_safety_wit_9 := 
(
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (out_data: Z) (x: Z) (y: Z) (out_size: Z) (grid: Z) (PreH1 : (2 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= k)) (PreH4 : (k < INT_MAX)) (PreH5 : (out <> 0)) (PreH6 : (data = out_data)) (PreH7 : (0 <= x)) (PreH8 : (x < n)) (PreH9 : (0 <= y)) (PreH10 : (y < n)) (PreH11 : (one_pos_z_129 rows x y )) (PreH12 : (out_data = data)) (PreH13 : (out_size = k)) ,
  ((( &( "min" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.full grid n rows )
  **  (IntArray.undef_full data k )
|--
  “ ((n * n ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n * n )) ”
) \/
(
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (out_data: Z) (x: Z) (y: Z) (out_size: Z) (grid: Z) (PreH1 : (2 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= k)) (PreH4 : (k < INT_MAX)) (PreH5 : (out <> 0)) (PreH6 : (data = out_data)) (PreH7 : (0 <= x)) (PreH8 : (x < n)) (PreH9 : (0 <= y)) (PreH10 : (y < n)) (PreH11 : (one_pos_z_129 rows x y )) (PreH12 : (out_data = data)) (PreH13 : (out_size = k)) ,
  ((( &( "min" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.full grid n rows )
  **  (IntArray.undef_full data k )
|--
  “ ((n * n ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n * n )) ”
).

Definition minPath_safety_wit_9_split_goal_1 := 
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (out_data: Z) (x: Z) (y: Z) (out_size: Z) (grid: Z) (PreH1 : (2 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= k)) (PreH4 : (k < INT_MAX)) (PreH5 : (out <> 0)) (PreH6 : (data = out_data)) (PreH7 : (0 <= x)) (PreH8 : (x < n)) (PreH9 : (0 <= y)) (PreH10 : (y < n)) (PreH11 : (one_pos_z_129 rows x y )) (PreH12 : (out_data = data)) (PreH13 : (out_size = k)) ,
  ((( &( "min" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.full grid n rows )
  **  (IntArray.undef_full data k )
|--
  “ ((n * n ) <= INT_MAX) ”
.

Definition minPath_safety_wit_9_split_goal_2 := 
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (out_data: Z) (x: Z) (y: Z) (out_size: Z) (grid: Z) (PreH1 : (2 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= k)) (PreH4 : (k < INT_MAX)) (PreH5 : (out <> 0)) (PreH6 : (data = out_data)) (PreH7 : (0 <= x)) (PreH8 : (x < n)) (PreH9 : (0 <= y)) (PreH10 : (y < n)) (PreH11 : (one_pos_z_129 rows x y )) (PreH12 : (out_data = data)) (PreH13 : (out_size = k)) ,
  ((( &( "min" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.full grid n rows )
  **  (IntArray.undef_full data k )
|--
  “ ((INT_MIN) <= (n * n )) ”
.

Definition minPath_safety_wit_10 := 
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (out_data: Z) (x: Z) (y: Z) (min: Z) (out_size: Z) (grid: Z) (PreH1 : (2 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= k)) (PreH4 : (k < INT_MAX)) (PreH5 : (out <> 0)) (PreH6 : (data = out_data)) (PreH7 : (0 <= x)) (PreH8 : (x < n)) (PreH9 : (0 <= y)) (PreH10 : (y < n)) (PreH11 : (one_pos_z_129 rows x y )) (PreH12 : (checked_neighbor_min_129 rows n x y 0 min )) (PreH13 : (out_data = data)) (PreH14 : (out_size = k)) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.full grid n rows )
  **  (IntArray.undef_full data k )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition minPath_safety_wit_11 := 
forall (rows: (@list (@list Z))) (row_ptr: Z) (n: Z) (k: Z) (out: Z) (data: Z) (out_data: Z) (x: Z) (y: Z) (min: Z) (out_size: Z) (grid: Z) (PreH1 : (2 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= k)) (PreH4 : (k < INT_MAX)) (PreH5 : (out <> 0)) (PreH6 : (data = out_data)) (PreH7 : (0 < x)) (PreH8 : (x < n)) (PreH9 : (0 <= y)) (PreH10 : (y < n)) (PreH11 : (one_pos_z_129 rows x y )) (PreH12 : (checked_neighbor_min_129 rows n x y 0 min )) (PreH13 : ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n)) (PreH14 : (out_data = data)) (PreH15 : (out_size = k)) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n (x - 1 ) row_ptr rows )
  **  (((grid + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  (IntArray.undef_full data k )
|--
  “ ((x - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (x - 1 )) ”
.

Definition minPath_safety_wit_12 := 
forall (rows: (@list (@list Z))) (row_ptr: Z) (n: Z) (k: Z) (out: Z) (data: Z) (out_data: Z) (x: Z) (y: Z) (min: Z) (out_size: Z) (grid: Z) (PreH1 : (2 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= k)) (PreH4 : (k < INT_MAX)) (PreH5 : (out <> 0)) (PreH6 : (data = out_data)) (PreH7 : (0 < x)) (PreH8 : (x < n)) (PreH9 : (0 <= y)) (PreH10 : (y < n)) (PreH11 : (one_pos_z_129 rows x y )) (PreH12 : (checked_neighbor_min_129 rows n x y 0 min )) (PreH13 : ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n)) (PreH14 : (out_data = data)) (PreH15 : (out_size = k)) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n (x - 1 ) row_ptr rows )
  **  (((grid + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  (IntArray.undef_full data k )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_13 := 
forall (rows: (@list (@list Z))) (row_ptr: Z) (n: Z) (k: Z) (out: Z) (data: Z) (out_data: Z) (x: Z) (y: Z) (min: Z) (out_size: Z) (grid: Z) (PreH1 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) < min)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data = out_data)) (PreH8 : (0 < x)) (PreH9 : (x < n)) (PreH10 : (0 <= y)) (PreH11 : (y < n)) (PreH12 : (one_pos_z_129 rows x y )) (PreH13 : (checked_neighbor_min_129 rows n x y 0 min )) (PreH14 : ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n)) (PreH15 : (out_data = data)) (PreH16 : (out_size = k)) ,
  (IntArray.full row_ptr (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n (x - 1 ) row_ptr rows )
  **  (((grid + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.undef_full data k )
|--
  “ ((x - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (x - 1 )) ”
.

Definition minPath_safety_wit_14 := 
forall (rows: (@list (@list Z))) (row_ptr: Z) (n: Z) (k: Z) (out: Z) (data: Z) (out_data: Z) (x: Z) (y: Z) (min: Z) (out_size: Z) (grid: Z) (PreH1 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) < min)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data = out_data)) (PreH8 : (0 < x)) (PreH9 : (x < n)) (PreH10 : (0 <= y)) (PreH11 : (y < n)) (PreH12 : (one_pos_z_129 rows x y )) (PreH13 : (checked_neighbor_min_129 rows n x y 0 min )) (PreH14 : ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n)) (PreH15 : (out_data = data)) (PreH16 : (out_size = k)) ,
  (IntArray.full row_ptr (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n (x - 1 ) row_ptr rows )
  **  (((grid + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.undef_full data k )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_15 := 
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (out_data: Z) (x: Z) (y: Z) (min: Z) (out_size: Z) (grid: Z) (PreH1 : (2 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= k)) (PreH4 : (k < INT_MAX)) (PreH5 : (out <> 0)) (PreH6 : (data = out_data)) (PreH7 : (0 <= x)) (PreH8 : (x < n)) (PreH9 : (0 <= y)) (PreH10 : (y < n)) (PreH11 : (one_pos_z_129 rows x y )) (PreH12 : (checked_neighbor_min_129 rows n x y 1 min )) (PreH13 : (out_data = data)) (PreH14 : (out_size = k)) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.full grid n rows )
  **  (IntArray.undef_full data k )
|--
  “ ((n - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition minPath_safety_wit_16 := 
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (out_data: Z) (x: Z) (y: Z) (min: Z) (out_size: Z) (grid: Z) (PreH1 : (2 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= k)) (PreH4 : (k < INT_MAX)) (PreH5 : (out <> 0)) (PreH6 : (data = out_data)) (PreH7 : (0 <= x)) (PreH8 : (x < n)) (PreH9 : (0 <= y)) (PreH10 : (y < n)) (PreH11 : (one_pos_z_129 rows x y )) (PreH12 : (checked_neighbor_min_129 rows n x y 1 min )) (PreH13 : (out_data = data)) (PreH14 : (out_size = k)) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.full grid n rows )
  **  (IntArray.undef_full data k )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_17 := 
forall (rows: (@list (@list Z))) (row_ptr: Z) (n: Z) (k: Z) (out: Z) (data: Z) (out_data: Z) (x: Z) (y: Z) (min: Z) (out_size: Z) (grid: Z) (PreH1 : (2 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= k)) (PreH4 : (k < INT_MAX)) (PreH5 : (out <> 0)) (PreH6 : (data = out_data)) (PreH7 : (0 <= x)) (PreH8 : ((x + 1 ) < n)) (PreH9 : (0 <= y)) (PreH10 : (y < n)) (PreH11 : (one_pos_z_129 rows x y )) (PreH12 : (checked_neighbor_min_129 rows n x y 1 min )) (PreH13 : ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n)) (PreH14 : (out_data = data)) (PreH15 : (out_size = k)) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n (x + 1 ) row_ptr rows )
  **  (((grid + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  (IntArray.undef_full data k )
|--
  “ ((x + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (x + 1 )) ”
.

Definition minPath_safety_wit_18 := 
forall (rows: (@list (@list Z))) (row_ptr: Z) (n: Z) (k: Z) (out: Z) (data: Z) (out_data: Z) (x: Z) (y: Z) (min: Z) (out_size: Z) (grid: Z) (PreH1 : (2 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= k)) (PreH4 : (k < INT_MAX)) (PreH5 : (out <> 0)) (PreH6 : (data = out_data)) (PreH7 : (0 <= x)) (PreH8 : ((x + 1 ) < n)) (PreH9 : (0 <= y)) (PreH10 : (y < n)) (PreH11 : (one_pos_z_129 rows x y )) (PreH12 : (checked_neighbor_min_129 rows n x y 1 min )) (PreH13 : ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n)) (PreH14 : (out_data = data)) (PreH15 : (out_size = k)) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n (x + 1 ) row_ptr rows )
  **  (((grid + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  (IntArray.undef_full data k )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_19 := 
forall (rows: (@list (@list Z))) (row_ptr: Z) (n: Z) (k: Z) (out: Z) (data: Z) (out_data: Z) (x: Z) (y: Z) (min: Z) (out_size: Z) (grid: Z) (PreH1 : ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) < min)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data = out_data)) (PreH8 : (0 <= x)) (PreH9 : ((x + 1 ) < n)) (PreH10 : (0 <= y)) (PreH11 : (y < n)) (PreH12 : (one_pos_z_129 rows x y )) (PreH13 : (checked_neighbor_min_129 rows n x y 1 min )) (PreH14 : ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n)) (PreH15 : (out_data = data)) (PreH16 : (out_size = k)) ,
  (IntArray.full row_ptr (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n (x + 1 ) row_ptr rows )
  **  (((grid + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.undef_full data k )
|--
  “ ((x + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (x + 1 )) ”
.

Definition minPath_safety_wit_20 := 
forall (rows: (@list (@list Z))) (row_ptr: Z) (n: Z) (k: Z) (out: Z) (data: Z) (out_data: Z) (x: Z) (y: Z) (min: Z) (out_size: Z) (grid: Z) (PreH1 : ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) < min)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data = out_data)) (PreH8 : (0 <= x)) (PreH9 : ((x + 1 ) < n)) (PreH10 : (0 <= y)) (PreH11 : (y < n)) (PreH12 : (one_pos_z_129 rows x y )) (PreH13 : (checked_neighbor_min_129 rows n x y 1 min )) (PreH14 : ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n)) (PreH15 : (out_data = data)) (PreH16 : (out_size = k)) ,
  (IntArray.full row_ptr (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n (x + 1 ) row_ptr rows )
  **  (((grid + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.undef_full data k )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_21 := 
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (out_data: Z) (x: Z) (y: Z) (min: Z) (out_size: Z) (grid: Z) (PreH1 : (2 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= k)) (PreH4 : (k < INT_MAX)) (PreH5 : (out <> 0)) (PreH6 : (data = out_data)) (PreH7 : (0 <= x)) (PreH8 : (x < n)) (PreH9 : (0 <= y)) (PreH10 : (y < n)) (PreH11 : (one_pos_z_129 rows x y )) (PreH12 : (checked_neighbor_min_129 rows n x y 2 min )) (PreH13 : (out_data = data)) (PreH14 : (out_size = k)) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.full grid n rows )
  **  (IntArray.undef_full data k )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition minPath_safety_wit_22 := 
forall (rows: (@list (@list Z))) (row_ptr: Z) (n: Z) (k: Z) (out: Z) (data: Z) (out_data: Z) (x: Z) (y: Z) (min: Z) (out_size: Z) (grid: Z) (PreH1 : (2 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= k)) (PreH4 : (k < INT_MAX)) (PreH5 : (out <> 0)) (PreH6 : (data = out_data)) (PreH7 : (0 <= x)) (PreH8 : (x < n)) (PreH9 : (0 < y)) (PreH10 : (y < n)) (PreH11 : (one_pos_z_129 rows x y )) (PreH12 : (checked_neighbor_min_129 rows n x y 2 min )) (PreH13 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) (PreH14 : (out_data = data)) (PreH15 : (out_size = k)) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n x row_ptr rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  (IntArray.undef_full data k )
|--
  “ ((y - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (y - 1 )) ”
.

Definition minPath_safety_wit_23 := 
forall (rows: (@list (@list Z))) (row_ptr: Z) (n: Z) (k: Z) (out: Z) (data: Z) (out_data: Z) (x: Z) (y: Z) (min: Z) (out_size: Z) (grid: Z) (PreH1 : (2 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= k)) (PreH4 : (k < INT_MAX)) (PreH5 : (out <> 0)) (PreH6 : (data = out_data)) (PreH7 : (0 <= x)) (PreH8 : (x < n)) (PreH9 : (0 < y)) (PreH10 : (y < n)) (PreH11 : (one_pos_z_129 rows x y )) (PreH12 : (checked_neighbor_min_129 rows n x y 2 min )) (PreH13 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) (PreH14 : (out_data = data)) (PreH15 : (out_size = k)) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n x row_ptr rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  (IntArray.undef_full data k )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_24 := 
forall (rows: (@list (@list Z))) (row_ptr: Z) (n: Z) (k: Z) (out: Z) (data: Z) (out_data: Z) (x: Z) (y: Z) (min: Z) (out_size: Z) (grid: Z) (PreH1 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data = out_data)) (PreH8 : (0 <= x)) (PreH9 : (x < n)) (PreH10 : (0 < y)) (PreH11 : (y < n)) (PreH12 : (one_pos_z_129 rows x y )) (PreH13 : (checked_neighbor_min_129 rows n x y 2 min )) (PreH14 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) (PreH15 : (out_data = data)) (PreH16 : (out_size = k)) ,
  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n x row_ptr rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.undef_full data k )
|--
  “ ((y - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (y - 1 )) ”
.

Definition minPath_safety_wit_25 := 
forall (rows: (@list (@list Z))) (row_ptr: Z) (n: Z) (k: Z) (out: Z) (data: Z) (out_data: Z) (x: Z) (y: Z) (min: Z) (out_size: Z) (grid: Z) (PreH1 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data = out_data)) (PreH8 : (0 <= x)) (PreH9 : (x < n)) (PreH10 : (0 < y)) (PreH11 : (y < n)) (PreH12 : (one_pos_z_129 rows x y )) (PreH13 : (checked_neighbor_min_129 rows n x y 2 min )) (PreH14 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) (PreH15 : (out_data = data)) (PreH16 : (out_size = k)) ,
  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n x row_ptr rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.undef_full data k )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_26 := 
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (out_data: Z) (x: Z) (y: Z) (min: Z) (out_size: Z) (grid: Z) (PreH1 : (2 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= k)) (PreH4 : (k < INT_MAX)) (PreH5 : (out <> 0)) (PreH6 : (data = out_data)) (PreH7 : (0 <= x)) (PreH8 : (x < n)) (PreH9 : (0 <= y)) (PreH10 : (y < n)) (PreH11 : (one_pos_z_129 rows x y )) (PreH12 : (checked_neighbor_min_129 rows n x y 3 min )) (PreH13 : (out_data = data)) (PreH14 : (out_size = k)) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.full grid n rows )
  **  (IntArray.undef_full data k )
|--
  “ ((n - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition minPath_safety_wit_27 := 
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (out_data: Z) (x: Z) (y: Z) (min: Z) (out_size: Z) (grid: Z) (PreH1 : (2 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= k)) (PreH4 : (k < INT_MAX)) (PreH5 : (out <> 0)) (PreH6 : (data = out_data)) (PreH7 : (0 <= x)) (PreH8 : (x < n)) (PreH9 : (0 <= y)) (PreH10 : (y < n)) (PreH11 : (one_pos_z_129 rows x y )) (PreH12 : (checked_neighbor_min_129 rows n x y 3 min )) (PreH13 : (out_data = data)) (PreH14 : (out_size = k)) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.full grid n rows )
  **  (IntArray.undef_full data k )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_28 := 
forall (rows: (@list (@list Z))) (row_ptr: Z) (n: Z) (k: Z) (out: Z) (data: Z) (out_data: Z) (x: Z) (y: Z) (min: Z) (out_size: Z) (grid: Z) (PreH1 : (2 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= k)) (PreH4 : (k < INT_MAX)) (PreH5 : (out <> 0)) (PreH6 : (data = out_data)) (PreH7 : (0 <= x)) (PreH8 : (x < n)) (PreH9 : (0 <= y)) (PreH10 : ((y + 1 ) < n)) (PreH11 : (one_pos_z_129 rows x y )) (PreH12 : (checked_neighbor_min_129 rows n x y 3 min )) (PreH13 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) (PreH14 : (out_data = data)) (PreH15 : (out_size = k)) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n x row_ptr rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  (IntArray.undef_full data k )
|--
  “ ((y + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (y + 1 )) ”
.

Definition minPath_safety_wit_29 := 
forall (rows: (@list (@list Z))) (row_ptr: Z) (n: Z) (k: Z) (out: Z) (data: Z) (out_data: Z) (x: Z) (y: Z) (min: Z) (out_size: Z) (grid: Z) (PreH1 : (2 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= k)) (PreH4 : (k < INT_MAX)) (PreH5 : (out <> 0)) (PreH6 : (data = out_data)) (PreH7 : (0 <= x)) (PreH8 : (x < n)) (PreH9 : (0 <= y)) (PreH10 : ((y + 1 ) < n)) (PreH11 : (one_pos_z_129 rows x y )) (PreH12 : (checked_neighbor_min_129 rows n x y 3 min )) (PreH13 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) (PreH14 : (out_data = data)) (PreH15 : (out_size = k)) ,
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n x row_ptr rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  (IntArray.undef_full data k )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_30 := 
forall (rows: (@list (@list Z))) (row_ptr: Z) (n: Z) (k: Z) (out: Z) (data: Z) (out_data: Z) (x: Z) (y: Z) (min: Z) (out_size: Z) (grid: Z) (PreH1 : ((Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data = out_data)) (PreH8 : (0 <= x)) (PreH9 : (x < n)) (PreH10 : (0 <= y)) (PreH11 : ((y + 1 ) < n)) (PreH12 : (one_pos_z_129 rows x y )) (PreH13 : (checked_neighbor_min_129 rows n x y 3 min )) (PreH14 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) (PreH15 : (out_data = data)) (PreH16 : (out_size = k)) ,
  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n x row_ptr rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.undef_full data k )
|--
  “ ((y + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (y + 1 )) ”
.

Definition minPath_safety_wit_31 := 
forall (rows: (@list (@list Z))) (row_ptr: Z) (n: Z) (k: Z) (out: Z) (data: Z) (out_data: Z) (x: Z) (y: Z) (min: Z) (out_size: Z) (grid: Z) (PreH1 : ((Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data = out_data)) (PreH8 : (0 <= x)) (PreH9 : (x < n)) (PreH10 : (0 <= y)) (PreH11 : ((y + 1 ) < n)) (PreH12 : (one_pos_z_129 rows x y )) (PreH13 : (checked_neighbor_min_129 rows n x y 3 min )) (PreH14 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) (PreH15 : (out_data = data)) (PreH16 : (out_size = k)) ,
  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.missing_i grid n x row_ptr rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.undef_full data k )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_32 := 
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (out_data: Z) (x: Z) (y: Z) (min: Z) (out_size: Z) (grid: Z) (PreH1 : (2 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= k)) (PreH4 : (k < INT_MAX)) (PreH5 : (out <> 0)) (PreH6 : (data = out_data)) (PreH7 : (0 <= x)) (PreH8 : (x < n)) (PreH9 : (0 <= y)) (PreH10 : (y < n)) (PreH11 : (min_neighbor_state_129 rows n x y min )) (PreH12 : (out_data = data)) (PreH13 : (out_size = k)) ,
  ((( &( "t" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.full grid n rows )
  **  (IntArray.undef_full data k )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition minPath_safety_wit_33 := 
forall (k_pre: Z) (rows: (@list (@list Z))) (grid: Z) (prefix: (@list Z)) (min: Z) (y: Z) (x: Z) (out_data: Z) (data: Z) (out: Z) (n: Z) (t: Z) (PreH1 : (t < k_pre)) (PreH2 : (0 <= t)) (PreH3 : (t <= k_pre)) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (data = out_data)) (PreH10 : (0 <= x)) (PreH11 : (x < n)) (PreH12 : (0 <= y)) (PreH13 : (y < n)) (PreH14 : (min_neighbor_state_129 rows n x y min )) (PreH15 : (output_prefix_129 k_pre min t prefix )) (PreH16 : (out_data = data)) ,
  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.full grid n rows )
  **  (IntArray.full data t prefix )
  **  (IntArray.undef_seg data t k_pre )
|--
  “ ((t <> (INT_MIN)) \/ (2 <> (-1))) ” 
  &&  “ (2 <> 0) ”
.

Definition minPath_safety_wit_34 := 
forall (k_pre: Z) (rows: (@list (@list Z))) (grid: Z) (prefix: (@list Z)) (min: Z) (y: Z) (x: Z) (out_data: Z) (data: Z) (out: Z) (n: Z) (t: Z) (PreH1 : (t < k_pre)) (PreH2 : (0 <= t)) (PreH3 : (t <= k_pre)) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (data = out_data)) (PreH10 : (0 <= x)) (PreH11 : (x < n)) (PreH12 : (0 <= y)) (PreH13 : (y < n)) (PreH14 : (min_neighbor_state_129 rows n x y min )) (PreH15 : (output_prefix_129 k_pre min t prefix )) (PreH16 : (out_data = data)) ,
  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.full grid n rows )
  **  (IntArray.full data t prefix )
  **  (IntArray.undef_seg data t k_pre )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition minPath_safety_wit_35 := 
forall (k_pre: Z) (rows: (@list (@list Z))) (grid: Z) (prefix: (@list Z)) (min: Z) (y: Z) (x: Z) (out_data: Z) (data: Z) (out: Z) (n: Z) (t: Z) (PreH1 : (t < k_pre)) (PreH2 : (0 <= t)) (PreH3 : (t <= k_pre)) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (data = out_data)) (PreH10 : (0 <= x)) (PreH11 : (x < n)) (PreH12 : (0 <= y)) (PreH13 : (y < n)) (PreH14 : (min_neighbor_state_129 rows n x y min )) (PreH15 : (output_prefix_129 k_pre min t prefix )) (PreH16 : (out_data = data)) ,
  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.full grid n rows )
  **  (IntArray.full data t prefix )
  **  (IntArray.undef_seg data t k_pre )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition minPath_safety_wit_36 := 
forall (k_pre: Z) (rows: (@list (@list Z))) (grid: Z) (prefix: (@list Z)) (min: Z) (y: Z) (x: Z) (out_data: Z) (data: Z) (out: Z) (n: Z) (t: Z) (PreH1 : ((t % ( 2 ) ) = 0)) (PreH2 : (t < k_pre)) (PreH3 : (0 <= t)) (PreH4 : (t <= k_pre)) (PreH5 : (2 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= k_pre)) (PreH8 : (k_pre < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (data = out_data)) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (min_neighbor_state_129 rows n x y min )) (PreH16 : (output_prefix_129 k_pre min t prefix )) (PreH17 : (out_data = data)) ,
  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.full grid n rows )
  **  (IntArray.full data t prefix )
  **  (IntArray.undef_seg data t k_pre )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_37 := 
forall (k_pre: Z) (rows: (@list (@list Z))) (grid: Z) (prefix: (@list Z)) (min: Z) (y: Z) (x: Z) (out_data: Z) (data: Z) (out: Z) (n: Z) (t: Z) (PreH1 : ((t % ( 2 ) ) = 0)) (PreH2 : (t < k_pre)) (PreH3 : (0 <= t)) (PreH4 : (t <= k_pre)) (PreH5 : (2 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= k_pre)) (PreH8 : (k_pre < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (data = out_data)) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (min_neighbor_state_129 rows n x y min )) (PreH16 : (output_prefix_129 k_pre min t prefix )) (PreH17 : (out_data = data)) ,
  (IntArray.full data (t + 1 ) (app (prefix) ((cons (1) ((@nil Z))))) )
  **  (IntArray.undef_seg data (t + 1 ) k_pre )
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  (IntPtrArray2.full grid n rows )
|--
  “ ((t + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (t + 1 )) ”
.

Definition minPath_safety_wit_38 := 
forall (k_pre: Z) (rows: (@list (@list Z))) (grid: Z) (prefix: (@list Z)) (min: Z) (y: Z) (x: Z) (out_data: Z) (data: Z) (out: Z) (n: Z) (t: Z) (PreH1 : ((t % ( 2 ) ) <> 0)) (PreH2 : (t < k_pre)) (PreH3 : (0 <= t)) (PreH4 : (t <= k_pre)) (PreH5 : (2 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= k_pre)) (PreH8 : (k_pre < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (data = out_data)) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (min_neighbor_state_129 rows n x y min )) (PreH16 : (output_prefix_129 k_pre min t prefix )) (PreH17 : (out_data = data)) ,
  (IntArray.full data (t + 1 ) (app (prefix) ((cons (min) ((@nil Z))))) )
  **  (IntArray.undef_seg data (t + 1 ) k_pre )
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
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
  EX (out_data: Z) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (retval_2 = out_data) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ (problem_129_pre_z rows k_pre ) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ” 
  &&  “ (find_one_scan_state_129 rows n_pre 0 0 0 0 ) ” 
  &&  “ (out_data = retval_2) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntPtrArray2.full grid_pre n_pre rows )
  **  (IntArray.undef_full retval_2 k_pre )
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
forall (k_pre: Z) (n_pre: Z) (rows: (@list (@list Z))) (grid: Z) (y: Z) (x: Z) (out_data_2: Z) (data: Z) (out: Z) (i: Z)  __default__List_Z (PreH1 : (i < n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (2 <= n_pre)) (PreH5 : (n_pre <= 100)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (data = out_data_2)) (PreH10 : (0 <= x)) (PreH11 : (x < n_pre)) (PreH12 : (0 <= y)) (PreH13 : (y < n_pre)) (PreH14 : ((Zlength (rows)) = n_pre)) (PreH15 : (problem_129_pre_z rows k_pre )) (PreH16 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH17 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH18 : (find_one_scan_state_129 rows n_pre i 0 x y )) (PreH19 : (out_data_2 = data)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntPtrArray2.full grid n_pre rows )
  **  (IntArray.undef_full data k_pre )
|--
  EX (row_ptr: Z)  (out_data: Z) ,
  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ (problem_129_pre_z rows k_pre ) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ” 
  &&  “ ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre) ” 
  &&  “ (find_one_scan_state_129 rows n_pre i 0 x y ) ” 
  &&  “ (out_data = data) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntPtrArray2.missing_i grid n_pre i row_ptr rows )
  **  (((grid + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (IntArray.undef_full data k_pre )
) \/
(
forall (k_pre: Z) (n_pre: Z) (rows: (@list (@list Z))) (y: Z) (x: Z) (out_data_2: Z) (data: Z) (out: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (i < n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (2 <= n_pre)) (PreH5 : (n_pre <= 100)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (data = out_data_2)) (PreH10 : (0 <= x)) (PreH11 : (x < n_pre)) (PreH12 : (0 <= y)) (PreH13 : (y < n_pre)) (PreH14 : ((Zlength (rows)) = n_pre)) (PreH15 : (problem_129_pre_z rows k_pre )) (PreH16 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH17 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH18 : (find_one_scan_state_129 rows n_pre i 0 x y )) (PreH19 : (out_data_2 = data)) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (IntArray.undef_full data k_pre )
|--
  “ ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
  &&  (IntArray.full row_ptr_2 (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (IntArray.undef_full data k_pre )
).

Definition minPath_entail_wit_2_split_goal_1 := 
forall (k_pre: Z) (n_pre: Z) (rows: (@list (@list Z))) (y: Z) (x: Z) (out_data_2: Z) (data: Z) (out: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (i < n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (2 <= n_pre)) (PreH5 : (n_pre <= 100)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (data = out_data_2)) (PreH10 : (0 <= x)) (PreH11 : (x < n_pre)) (PreH12 : (0 <= y)) (PreH13 : (y < n_pre)) (PreH14 : ((Zlength (rows)) = n_pre)) (PreH15 : (problem_129_pre_z rows k_pre )) (PreH16 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH17 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH18 : (find_one_scan_state_129 rows n_pre i 0 x y )) (PreH19 : (out_data_2 = data)) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (IntArray.undef_full data k_pre )
|--
  “ ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre) ”
.

Definition minPath_entail_wit_2_split_goal_2 := 
forall (k_pre: Z) (n_pre: Z) (rows: (@list (@list Z))) (y: Z) (x: Z) (out_data_2: Z) (data: Z) (out: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (i < n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (2 <= n_pre)) (PreH5 : (n_pre <= 100)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (data = out_data_2)) (PreH10 : (0 <= x)) (PreH11 : (x < n_pre)) (PreH12 : (0 <= y)) (PreH13 : (y < n_pre)) (PreH14 : ((Zlength (rows)) = n_pre)) (PreH15 : (problem_129_pre_z rows k_pre )) (PreH16 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH17 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH18 : (find_one_scan_state_129 rows n_pre i 0 x y )) (PreH19 : (out_data_2 = data)) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (IntArray.undef_full data k_pre )
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
.

Definition minPath_entail_wit_2_split_goal_spatial := 
forall (k_pre: Z) (n_pre: Z) (rows: (@list (@list Z))) (y: Z) (x: Z) (out_data_2: Z) (data: Z) (out: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (i < n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (2 <= n_pre)) (PreH5 : (n_pre <= 100)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (data = out_data_2)) (PreH10 : (0 <= x)) (PreH11 : (x < n_pre)) (PreH12 : (0 <= y)) (PreH13 : (y < n_pre)) (PreH14 : ((Zlength (rows)) = n_pre)) (PreH15 : (problem_129_pre_z rows k_pre )) (PreH16 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH17 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH18 : (find_one_scan_state_129 rows n_pre i 0 x y )) (PreH19 : (out_data_2 = data)) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (IntArray.undef_full data k_pre )
|--
  (IntArray.full row_ptr_2 (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (IntArray.undef_full data k_pre )
.

Definition minPath_entail_wit_3 := 
forall (k_pre: Z) (n_pre: Z) (rows: (@list (@list Z))) (row_ptr_2: Z) (i: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (grid: Z)  __default__List_Z (PreH1 : (0 <= i)) (PreH2 : (i < n_pre)) (PreH3 : (2 <= n_pre)) (PreH4 : (n_pre <= 100)) (PreH5 : (1 <= k_pre)) (PreH6 : (k_pre < INT_MAX)) (PreH7 : (out <> 0)) (PreH8 : (data = out_data_2)) (PreH9 : (0 <= x)) (PreH10 : (x < n_pre)) (PreH11 : (0 <= y)) (PreH12 : (y < n_pre)) (PreH13 : ((Zlength (rows)) = n_pre)) (PreH14 : (problem_129_pre_z rows k_pre )) (PreH15 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH16 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH17 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre)) (PreH18 : (find_one_scan_state_129 rows n_pre i 0 x y )) (PreH19 : (out_data_2 = data)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntPtrArray2.missing_i grid n_pre i row_ptr_2 rows )
  **  (((grid + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr_2)
  **  (IntArray.full row_ptr_2 (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (IntArray.undef_full data k_pre )
|--
  EX (row_ptr: Z)  (out_data: Z) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ (problem_129_pre_z rows k_pre ) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ” 
  &&  “ ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre) ” 
  &&  “ (find_one_scan_state_129 rows n_pre i 0 x y ) ” 
  &&  “ (out_data = data) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntPtrArray2.missing_i grid n_pre i row_ptr rows )
  **  (((grid + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (IntArray.undef_full data k_pre )
.

Definition minPath_entail_wit_4_1 := 
(
forall (k_pre: Z) (n_pre: Z) (rows: (@list (@list Z))) (grid: Z) (row_ptr_2: Z) (y: Z) (x: Z) (out_data_2: Z) (data: Z) (out: Z) (i: Z) (j: Z)  __default__List_Z (PreH1 : ((Znth j (Znth (i) (rows) ((@nil Z))) 0) = 1)) (PreH2 : (j < n_pre)) (PreH3 : (0 <= j)) (PreH4 : (j <= n_pre)) (PreH5 : (0 <= i)) (PreH6 : (i < n_pre)) (PreH7 : (2 <= n_pre)) (PreH8 : (n_pre <= 100)) (PreH9 : (1 <= k_pre)) (PreH10 : (k_pre < INT_MAX)) (PreH11 : (out <> 0)) (PreH12 : (data = out_data_2)) (PreH13 : (0 <= x)) (PreH14 : (x < n_pre)) (PreH15 : (0 <= y)) (PreH16 : (y < n_pre)) (PreH17 : ((Zlength (rows)) = n_pre)) (PreH18 : (problem_129_pre_z rows k_pre )) (PreH19 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH20 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH21 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre)) (PreH22 : (find_one_scan_state_129 rows n_pre i j x y )) (PreH23 : (out_data_2 = data)) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntPtrArray2.missing_i grid n_pre i row_ptr_2 rows )
  **  (((grid + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr_2)
  **  (IntArray.undef_full data k_pre )
|--
  EX (row_ptr: Z)  (out_data: Z) ,
  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= n_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < n_pre) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ (problem_129_pre_z rows k_pre ) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ” 
  &&  “ ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre) ” 
  &&  “ (find_one_scan_state_129 rows n_pre i (j + 1 ) i j ) ” 
  &&  “ (out_data = data) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntPtrArray2.missing_i grid n_pre i row_ptr rows )
  **  (((grid + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (IntArray.undef_full data k_pre )
) \/
(
forall (k_pre: Z) (n_pre: Z) (rows: (@list (@list Z))) (y: Z) (x: Z) (out_data_2: Z) (data: Z) (out: Z) (i: Z) (j: Z)  __default__List_Z (PreH1 : ((Znth j (Znth (i) (rows) ((@nil Z))) 0) = 1)) (PreH2 : (j < n_pre)) (PreH3 : (0 <= j)) (PreH4 : (j <= n_pre)) (PreH5 : (0 <= i)) (PreH6 : (i < n_pre)) (PreH7 : (2 <= n_pre)) (PreH8 : (n_pre <= 100)) (PreH9 : (1 <= k_pre)) (PreH10 : (k_pre < INT_MAX)) (PreH11 : (out <> 0)) (PreH12 : (data = out_data_2)) (PreH13 : (0 <= x)) (PreH14 : (x < n_pre)) (PreH15 : (0 <= y)) (PreH16 : (y < n_pre)) (PreH17 : ((Zlength (rows)) = n_pre)) (PreH18 : (problem_129_pre_z rows k_pre )) (PreH19 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH20 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH21 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre)) (PreH22 : (find_one_scan_state_129 rows n_pre i j x y )) (PreH23 : (out_data_2 = data)) ,
  (IntArray.undef_full data k_pre )
|--
  “ (find_one_scan_state_129 rows n_pre i (j + 1 ) i j ) ”
  &&  (IntArray.undef_full data k_pre )
).

Definition minPath_entail_wit_4_1_split_goal_1 := 
forall (k_pre: Z) (n_pre: Z) (rows: (@list (@list Z))) (y: Z) (x: Z) (out_data_2: Z) (data: Z) (out: Z) (i: Z) (j: Z)  __default__List_Z (PreH1 : ((Znth j (Znth (i) (rows) ((@nil Z))) 0) = 1)) (PreH2 : (j < n_pre)) (PreH3 : (0 <= j)) (PreH4 : (j <= n_pre)) (PreH5 : (0 <= i)) (PreH6 : (i < n_pre)) (PreH7 : (2 <= n_pre)) (PreH8 : (n_pre <= 100)) (PreH9 : (1 <= k_pre)) (PreH10 : (k_pre < INT_MAX)) (PreH11 : (out <> 0)) (PreH12 : (data = out_data_2)) (PreH13 : (0 <= x)) (PreH14 : (x < n_pre)) (PreH15 : (0 <= y)) (PreH16 : (y < n_pre)) (PreH17 : ((Zlength (rows)) = n_pre)) (PreH18 : (problem_129_pre_z rows k_pre )) (PreH19 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH20 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH21 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre)) (PreH22 : (find_one_scan_state_129 rows n_pre i j x y )) (PreH23 : (out_data_2 = data)) ,
  (IntArray.undef_full data k_pre )
|--
  “ (find_one_scan_state_129 rows n_pre i (j + 1 ) i j ) ”
.

Definition minPath_entail_wit_4_1_split_goal_spatial := 
forall (k_pre: Z) (n_pre: Z) (rows: (@list (@list Z))) (y: Z) (x: Z) (out_data_2: Z) (data: Z) (out: Z) (i: Z) (j: Z)  __default__List_Z (PreH1 : ((Znth j (Znth (i) (rows) ((@nil Z))) 0) = 1)) (PreH2 : (j < n_pre)) (PreH3 : (0 <= j)) (PreH4 : (j <= n_pre)) (PreH5 : (0 <= i)) (PreH6 : (i < n_pre)) (PreH7 : (2 <= n_pre)) (PreH8 : (n_pre <= 100)) (PreH9 : (1 <= k_pre)) (PreH10 : (k_pre < INT_MAX)) (PreH11 : (out <> 0)) (PreH12 : (data = out_data_2)) (PreH13 : (0 <= x)) (PreH14 : (x < n_pre)) (PreH15 : (0 <= y)) (PreH16 : (y < n_pre)) (PreH17 : ((Zlength (rows)) = n_pre)) (PreH18 : (problem_129_pre_z rows k_pre )) (PreH19 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH20 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH21 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre)) (PreH22 : (find_one_scan_state_129 rows n_pre i j x y )) (PreH23 : (out_data_2 = data)) ,
  (IntArray.undef_full data k_pre )
|--
  (IntArray.undef_full data k_pre )
.

Definition minPath_entail_wit_4_2 := 
(
forall (k_pre: Z) (n_pre: Z) (rows: (@list (@list Z))) (grid: Z) (row_ptr_2: Z) (y: Z) (x: Z) (out_data_2: Z) (data: Z) (out: Z) (i: Z) (j: Z)  __default__List_Z (PreH1 : ((Znth j (Znth (i) (rows) ((@nil Z))) 0) <> 1)) (PreH2 : (j < n_pre)) (PreH3 : (0 <= j)) (PreH4 : (j <= n_pre)) (PreH5 : (0 <= i)) (PreH6 : (i < n_pre)) (PreH7 : (2 <= n_pre)) (PreH8 : (n_pre <= 100)) (PreH9 : (1 <= k_pre)) (PreH10 : (k_pre < INT_MAX)) (PreH11 : (out <> 0)) (PreH12 : (data = out_data_2)) (PreH13 : (0 <= x)) (PreH14 : (x < n_pre)) (PreH15 : (0 <= y)) (PreH16 : (y < n_pre)) (PreH17 : ((Zlength (rows)) = n_pre)) (PreH18 : (problem_129_pre_z rows k_pre )) (PreH19 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH20 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH21 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre)) (PreH22 : (find_one_scan_state_129 rows n_pre i j x y )) (PreH23 : (out_data_2 = data)) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntPtrArray2.missing_i grid n_pre i row_ptr_2 rows )
  **  (((grid + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr_2)
  **  (IntArray.undef_full data k_pre )
|--
  EX (row_ptr: Z)  (out_data: Z) ,
  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= n_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ (problem_129_pre_z rows k_pre ) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ” 
  &&  “ ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre) ” 
  &&  “ (find_one_scan_state_129 rows n_pre i (j + 1 ) x y ) ” 
  &&  “ (out_data = data) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntPtrArray2.missing_i grid n_pre i row_ptr rows )
  **  (((grid + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (IntArray.undef_full data k_pre )
) \/
(
forall (k_pre: Z) (n_pre: Z) (rows: (@list (@list Z))) (y: Z) (x: Z) (out_data_2: Z) (data: Z) (out: Z) (i: Z) (j: Z)  __default__List_Z (PreH1 : ((Znth j (Znth (i) (rows) ((@nil Z))) 0) <> 1)) (PreH2 : (j < n_pre)) (PreH3 : (0 <= j)) (PreH4 : (j <= n_pre)) (PreH5 : (0 <= i)) (PreH6 : (i < n_pre)) (PreH7 : (2 <= n_pre)) (PreH8 : (n_pre <= 100)) (PreH9 : (1 <= k_pre)) (PreH10 : (k_pre < INT_MAX)) (PreH11 : (out <> 0)) (PreH12 : (data = out_data_2)) (PreH13 : (0 <= x)) (PreH14 : (x < n_pre)) (PreH15 : (0 <= y)) (PreH16 : (y < n_pre)) (PreH17 : ((Zlength (rows)) = n_pre)) (PreH18 : (problem_129_pre_z rows k_pre )) (PreH19 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH20 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH21 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre)) (PreH22 : (find_one_scan_state_129 rows n_pre i j x y )) (PreH23 : (out_data_2 = data)) ,
  (IntArray.undef_full data k_pre )
|--
  “ (find_one_scan_state_129 rows n_pre i (j + 1 ) x y ) ”
  &&  (IntArray.undef_full data k_pre )
).

Definition minPath_entail_wit_4_2_split_goal_1 := 
forall (k_pre: Z) (n_pre: Z) (rows: (@list (@list Z))) (y: Z) (x: Z) (out_data_2: Z) (data: Z) (out: Z) (i: Z) (j: Z)  __default__List_Z (PreH1 : ((Znth j (Znth (i) (rows) ((@nil Z))) 0) <> 1)) (PreH2 : (j < n_pre)) (PreH3 : (0 <= j)) (PreH4 : (j <= n_pre)) (PreH5 : (0 <= i)) (PreH6 : (i < n_pre)) (PreH7 : (2 <= n_pre)) (PreH8 : (n_pre <= 100)) (PreH9 : (1 <= k_pre)) (PreH10 : (k_pre < INT_MAX)) (PreH11 : (out <> 0)) (PreH12 : (data = out_data_2)) (PreH13 : (0 <= x)) (PreH14 : (x < n_pre)) (PreH15 : (0 <= y)) (PreH16 : (y < n_pre)) (PreH17 : ((Zlength (rows)) = n_pre)) (PreH18 : (problem_129_pre_z rows k_pre )) (PreH19 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH20 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH21 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre)) (PreH22 : (find_one_scan_state_129 rows n_pre i j x y )) (PreH23 : (out_data_2 = data)) ,
  (IntArray.undef_full data k_pre )
|--
  “ (find_one_scan_state_129 rows n_pre i (j + 1 ) x y ) ”
.

Definition minPath_entail_wit_4_2_split_goal_spatial := 
forall (k_pre: Z) (n_pre: Z) (rows: (@list (@list Z))) (y: Z) (x: Z) (out_data_2: Z) (data: Z) (out: Z) (i: Z) (j: Z)  __default__List_Z (PreH1 : ((Znth j (Znth (i) (rows) ((@nil Z))) 0) <> 1)) (PreH2 : (j < n_pre)) (PreH3 : (0 <= j)) (PreH4 : (j <= n_pre)) (PreH5 : (0 <= i)) (PreH6 : (i < n_pre)) (PreH7 : (2 <= n_pre)) (PreH8 : (n_pre <= 100)) (PreH9 : (1 <= k_pre)) (PreH10 : (k_pre < INT_MAX)) (PreH11 : (out <> 0)) (PreH12 : (data = out_data_2)) (PreH13 : (0 <= x)) (PreH14 : (x < n_pre)) (PreH15 : (0 <= y)) (PreH16 : (y < n_pre)) (PreH17 : ((Zlength (rows)) = n_pre)) (PreH18 : (problem_129_pre_z rows k_pre )) (PreH19 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH20 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH21 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre)) (PreH22 : (find_one_scan_state_129 rows n_pre i j x y )) (PreH23 : (out_data_2 = data)) ,
  (IntArray.undef_full data k_pre )
|--
  (IntArray.undef_full data k_pre )
.

Definition minPath_entail_wit_5 := 
(
forall (k_pre: Z) (n_pre: Z) (rows: (@list (@list Z))) (grid: Z) (row_ptr: Z) (y: Z) (x: Z) (out_data_2: Z) (data: Z) (out: Z) (i: Z) (j: Z)  __default__List_Z (PreH1 : (j >= n_pre)) (PreH2 : (0 <= j)) (PreH3 : (j <= n_pre)) (PreH4 : (0 <= i)) (PreH5 : (i < n_pre)) (PreH6 : (2 <= n_pre)) (PreH7 : (n_pre <= 100)) (PreH8 : (1 <= k_pre)) (PreH9 : (k_pre < INT_MAX)) (PreH10 : (out <> 0)) (PreH11 : (data = out_data_2)) (PreH12 : (0 <= x)) (PreH13 : (x < n_pre)) (PreH14 : (0 <= y)) (PreH15 : (y < n_pre)) (PreH16 : ((Zlength (rows)) = n_pre)) (PreH17 : (problem_129_pre_z rows k_pre )) (PreH18 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH19 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH20 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre)) (PreH21 : (find_one_scan_state_129 rows n_pre i j x y )) (PreH22 : (out_data_2 = data)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntPtrArray2.missing_i grid n_pre i row_ptr rows )
  **  (((grid + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (IntArray.undef_full data k_pre )
|--
  EX (out_data: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n_pre) ” 
  &&  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ (problem_129_pre_z rows k_pre ) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ” 
  &&  “ (find_one_scan_state_129 rows n_pre (i + 1 ) 0 x y ) ” 
  &&  “ (out_data = data) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntPtrArray2.full grid n_pre rows )
  **  (IntArray.undef_full data k_pre )
) \/
(
forall (k_pre: Z) (n_pre: Z) (rows: (@list (@list Z))) (grid: Z) (row_ptr: Z) (y: Z) (x: Z) (out_data_2: Z) (data: Z) (out: Z) (i: Z) (j: Z)  __default__List_Z (PreH1 : (j >= n_pre)) (PreH2 : (0 <= j)) (PreH3 : (j <= n_pre)) (PreH4 : (0 <= i)) (PreH5 : (i < n_pre)) (PreH6 : (2 <= n_pre)) (PreH7 : (n_pre <= 100)) (PreH8 : (1 <= k_pre)) (PreH9 : (k_pre < INT_MAX)) (PreH10 : (out <> 0)) (PreH11 : (data = out_data_2)) (PreH12 : (0 <= x)) (PreH13 : (x < n_pre)) (PreH14 : (0 <= y)) (PreH15 : (y < n_pre)) (PreH16 : ((Zlength (rows)) = n_pre)) (PreH17 : (problem_129_pre_z rows k_pre )) (PreH18 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH19 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH20 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre)) (PreH21 : (find_one_scan_state_129 rows n_pre i j x y )) (PreH22 : (out_data_2 = data)) ,
  (IntPtrArray2.missing_i grid n_pre i row_ptr rows )
  **  (((grid + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (IntArray.undef_full data k_pre )
|--
  “ (find_one_scan_state_129 rows n_pre (i + 1 ) 0 x y ) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
  &&  (IntPtrArray2.full grid n_pre rows )
  **  (IntArray.undef_full data k_pre )
).

Definition minPath_entail_wit_5_split_goal_1 := 
forall (k_pre: Z) (n_pre: Z) (rows: (@list (@list Z))) (grid: Z) (row_ptr: Z) (y: Z) (x: Z) (out_data_2: Z) (data: Z) (out: Z) (i: Z) (j: Z)  __default__List_Z (PreH1 : (j >= n_pre)) (PreH2 : (0 <= j)) (PreH3 : (j <= n_pre)) (PreH4 : (0 <= i)) (PreH5 : (i < n_pre)) (PreH6 : (2 <= n_pre)) (PreH7 : (n_pre <= 100)) (PreH8 : (1 <= k_pre)) (PreH9 : (k_pre < INT_MAX)) (PreH10 : (out <> 0)) (PreH11 : (data = out_data_2)) (PreH12 : (0 <= x)) (PreH13 : (x < n_pre)) (PreH14 : (0 <= y)) (PreH15 : (y < n_pre)) (PreH16 : ((Zlength (rows)) = n_pre)) (PreH17 : (problem_129_pre_z rows k_pre )) (PreH18 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH19 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH20 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre)) (PreH21 : (find_one_scan_state_129 rows n_pre i j x y )) (PreH22 : (out_data_2 = data)) ,
  (IntPtrArray2.missing_i grid n_pre i row_ptr rows )
  **  (((grid + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (IntArray.undef_full data k_pre )
|--
  “ (find_one_scan_state_129 rows n_pre (i + 1 ) 0 x y ) ”
.

Definition minPath_entail_wit_5_split_goal_2 := 
forall (k_pre: Z) (n_pre: Z) (rows: (@list (@list Z))) (grid: Z) (row_ptr: Z) (y: Z) (x: Z) (out_data_2: Z) (data: Z) (out: Z) (i: Z) (j: Z)  __default__List_Z (PreH1 : (j >= n_pre)) (PreH2 : (0 <= j)) (PreH3 : (j <= n_pre)) (PreH4 : (0 <= i)) (PreH5 : (i < n_pre)) (PreH6 : (2 <= n_pre)) (PreH7 : (n_pre <= 100)) (PreH8 : (1 <= k_pre)) (PreH9 : (k_pre < INT_MAX)) (PreH10 : (out <> 0)) (PreH11 : (data = out_data_2)) (PreH12 : (0 <= x)) (PreH13 : (x < n_pre)) (PreH14 : (0 <= y)) (PreH15 : (y < n_pre)) (PreH16 : ((Zlength (rows)) = n_pre)) (PreH17 : (problem_129_pre_z rows k_pre )) (PreH18 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH19 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH20 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre)) (PreH21 : (find_one_scan_state_129 rows n_pre i j x y )) (PreH22 : (out_data_2 = data)) ,
  (IntPtrArray2.missing_i grid n_pre i row_ptr rows )
  **  (((grid + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (IntArray.undef_full data k_pre )
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
.

Definition minPath_entail_wit_5_split_goal_spatial := 
forall (k_pre: Z) (n_pre: Z) (rows: (@list (@list Z))) (grid: Z) (row_ptr: Z) (y: Z) (x: Z) (out_data_2: Z) (data: Z) (out: Z) (i: Z) (j: Z)  __default__List_Z (PreH1 : (j >= n_pre)) (PreH2 : (0 <= j)) (PreH3 : (j <= n_pre)) (PreH4 : (0 <= i)) (PreH5 : (i < n_pre)) (PreH6 : (2 <= n_pre)) (PreH7 : (n_pre <= 100)) (PreH8 : (1 <= k_pre)) (PreH9 : (k_pre < INT_MAX)) (PreH10 : (out <> 0)) (PreH11 : (data = out_data_2)) (PreH12 : (0 <= x)) (PreH13 : (x < n_pre)) (PreH14 : (0 <= y)) (PreH15 : (y < n_pre)) (PreH16 : ((Zlength (rows)) = n_pre)) (PreH17 : (problem_129_pre_z rows k_pre )) (PreH18 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH19 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH20 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre)) (PreH21 : (find_one_scan_state_129 rows n_pre i j x y )) (PreH22 : (out_data_2 = data)) ,
  (IntPtrArray2.missing_i grid n_pre i row_ptr rows )
  **  (((grid + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (IntArray.undef_full data k_pre )
|--
  (IntPtrArray2.full grid n_pre rows )
  **  (IntArray.undef_full data k_pre )
.

Definition minPath_entail_wit_6 := 
(
forall (k_pre: Z) (n_pre: Z) (rows: (@list (@list Z))) (grid: Z) (y: Z) (x: Z) (out_data_2: Z) (data: Z) (out: Z) (i: Z)  __default__List_Z (PreH1 : (i >= n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (2 <= n_pre)) (PreH5 : (n_pre <= 100)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (data = out_data_2)) (PreH10 : (0 <= x)) (PreH11 : (x < n_pre)) (PreH12 : (0 <= y)) (PreH13 : (y < n_pre)) (PreH14 : ((Zlength (rows)) = n_pre)) (PreH15 : (problem_129_pre_z rows k_pre )) (PreH16 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH17 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH18 : (find_one_scan_state_129 rows n_pre i 0 x y )) (PreH19 : (out_data_2 = data)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntPtrArray2.full grid n_pre rows )
  **  (IntArray.undef_full data k_pre )
|--
  EX (out_size: Z)  (out_data: Z) ,
  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ (one_pos_z_129 rows x y ) ” 
  &&  “ (out_data = data) ” 
  &&  “ (out_size = k_pre) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntPtrArray2.full grid n_pre rows )
  **  (IntArray.undef_full data k_pre )
) \/
(
forall (k_pre: Z) (n_pre: Z) (rows: (@list (@list Z))) (y: Z) (x: Z) (out_data_2: Z) (data: Z) (out: Z) (i: Z)  __default__List_Z (PreH1 : (i >= n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (2 <= n_pre)) (PreH5 : (n_pre <= 100)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (data = out_data_2)) (PreH10 : (0 <= x)) (PreH11 : (x < n_pre)) (PreH12 : (0 <= y)) (PreH13 : (y < n_pre)) (PreH14 : ((Zlength (rows)) = n_pre)) (PreH15 : (problem_129_pre_z rows k_pre )) (PreH16 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH17 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH18 : (find_one_scan_state_129 rows n_pre i 0 x y )) (PreH19 : (out_data_2 = data)) ,
  (IntArray.undef_full data k_pre )
|--
  “ (one_pos_z_129 rows x y ) ”
  &&  (IntArray.undef_full data k_pre )
).

Definition minPath_entail_wit_6_split_goal_1 := 
forall (k_pre: Z) (n_pre: Z) (rows: (@list (@list Z))) (y: Z) (x: Z) (out_data_2: Z) (data: Z) (out: Z) (i: Z)  __default__List_Z (PreH1 : (i >= n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (2 <= n_pre)) (PreH5 : (n_pre <= 100)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (data = out_data_2)) (PreH10 : (0 <= x)) (PreH11 : (x < n_pre)) (PreH12 : (0 <= y)) (PreH13 : (y < n_pre)) (PreH14 : ((Zlength (rows)) = n_pre)) (PreH15 : (problem_129_pre_z rows k_pre )) (PreH16 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH17 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH18 : (find_one_scan_state_129 rows n_pre i 0 x y )) (PreH19 : (out_data_2 = data)) ,
  (IntArray.undef_full data k_pre )
|--
  “ (one_pos_z_129 rows x y ) ”
.

Definition minPath_entail_wit_6_split_goal_spatial := 
forall (k_pre: Z) (n_pre: Z) (rows: (@list (@list Z))) (y: Z) (x: Z) (out_data_2: Z) (data: Z) (out: Z) (i: Z)  __default__List_Z (PreH1 : (i >= n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (2 <= n_pre)) (PreH5 : (n_pre <= 100)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (data = out_data_2)) (PreH10 : (0 <= x)) (PreH11 : (x < n_pre)) (PreH12 : (0 <= y)) (PreH13 : (y < n_pre)) (PreH14 : ((Zlength (rows)) = n_pre)) (PreH15 : (problem_129_pre_z rows k_pre )) (PreH16 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH17 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH18 : (find_one_scan_state_129 rows n_pre i 0 x y )) (PreH19 : (out_data_2 = data)) ,
  (IntArray.undef_full data k_pre )
|--
  (IntArray.undef_full data k_pre )
.

Definition minPath_entail_wit_7 := 
(
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (out_size_2: Z) (grid: Z) (PreH1 : (2 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= k)) (PreH4 : (k < INT_MAX)) (PreH5 : (out <> 0)) (PreH6 : (data = out_data_2)) (PreH7 : (0 <= x)) (PreH8 : (x < n)) (PreH9 : (0 <= y)) (PreH10 : (y < n)) (PreH11 : (one_pos_z_129 rows x y )) (PreH12 : (out_data_2 = data)) (PreH13 : (out_size_2 = k)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_2)
  **  (IntPtrArray2.full grid n rows )
  **  (IntArray.undef_full data k )
|--
  EX (out_size: Z)  (out_data: Z) ,
  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (one_pos_z_129 rows x y ) ” 
  &&  “ (checked_neighbor_min_129 rows n x y 0 (n * n ) ) ” 
  &&  “ (out_data = data) ” 
  &&  “ (out_size = k) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntPtrArray2.full grid n rows )
  **  (IntArray.undef_full data k )
) \/
(
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (out_size_2: Z) (PreH1 : (2 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= k)) (PreH4 : (k < INT_MAX)) (PreH5 : (out <> 0)) (PreH6 : (data = out_data_2)) (PreH7 : (0 <= x)) (PreH8 : (x < n)) (PreH9 : (0 <= y)) (PreH10 : (y < n)) (PreH11 : (one_pos_z_129 rows x y )) (PreH12 : (out_data_2 = data)) (PreH13 : (out_size_2 = k)) ,
  (IntArray.undef_full data k )
|--
  “ (checked_neighbor_min_129 rows n x y 0 (n * n ) ) ”
  &&  (IntArray.undef_full data k )
).

Definition minPath_entail_wit_7_split_goal_1 := 
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (out_size_2: Z) (PreH1 : (2 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= k)) (PreH4 : (k < INT_MAX)) (PreH5 : (out <> 0)) (PreH6 : (data = out_data_2)) (PreH7 : (0 <= x)) (PreH8 : (x < n)) (PreH9 : (0 <= y)) (PreH10 : (y < n)) (PreH11 : (one_pos_z_129 rows x y )) (PreH12 : (out_data_2 = data)) (PreH13 : (out_size_2 = k)) ,
  (IntArray.undef_full data k )
|--
  “ (checked_neighbor_min_129 rows n x y 0 (n * n ) ) ”
.

Definition minPath_entail_wit_7_split_goal_spatial := 
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (out_size_2: Z) (PreH1 : (2 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= k)) (PreH4 : (k < INT_MAX)) (PreH5 : (out <> 0)) (PreH6 : (data = out_data_2)) (PreH7 : (0 <= x)) (PreH8 : (x < n)) (PreH9 : (0 <= y)) (PreH10 : (y < n)) (PreH11 : (one_pos_z_129 rows x y )) (PreH12 : (out_data_2 = data)) (PreH13 : (out_size_2 = k)) ,
  (IntArray.undef_full data k )
|--
  (IntArray.undef_full data k )
.

Definition minPath_entail_wit_8 := 
(
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z) (out_size_2: Z) (grid: Z) (PreH1 : (x > 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data = out_data_2)) (PreH8 : (0 <= x)) (PreH9 : (x < n)) (PreH10 : (0 <= y)) (PreH11 : (y < n)) (PreH12 : (one_pos_z_129 rows x y )) (PreH13 : (checked_neighbor_min_129 rows n x y 0 min )) (PreH14 : (out_data_2 = data)) (PreH15 : (out_size_2 = k)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_2)
  **  (IntPtrArray2.full grid n rows )
  **  (IntArray.undef_full data k )
|--
  EX (row_ptr: Z)  (out_size: Z)  (out_data: Z) ,
  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (0 < x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (one_pos_z_129 rows x y ) ” 
  &&  “ (checked_neighbor_min_129 rows n x y 0 min ) ” 
  &&  “ ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n) ” 
  &&  “ (out_data = data) ” 
  &&  “ (out_size = k) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntPtrArray2.missing_i grid n (x - 1 ) row_ptr rows )
  **  (((grid + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  (IntArray.undef_full data k )
) \/
(
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z) (out_size_2: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (x > 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data = out_data_2)) (PreH8 : (0 <= x)) (PreH9 : (x < n)) (PreH10 : (0 <= y)) (PreH11 : (y < n)) (PreH12 : (one_pos_z_129 rows x y )) (PreH13 : (checked_neighbor_min_129 rows n x y 0 min )) (PreH14 : (out_data_2 = data)) (PreH15 : (out_size_2 = k)) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth (x - 1 ) rows __default__List_Z))) (Znth (x - 1 ) rows __default__List_Z) )
  **  (IntArray.undef_full data k )
|--
  “ ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n) ”
  &&  (IntArray.full row_ptr_2 (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  (IntArray.undef_full data k )
).

Definition minPath_entail_wit_8_split_goal_1 := 
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z) (out_size_2: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (x > 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data = out_data_2)) (PreH8 : (0 <= x)) (PreH9 : (x < n)) (PreH10 : (0 <= y)) (PreH11 : (y < n)) (PreH12 : (one_pos_z_129 rows x y )) (PreH13 : (checked_neighbor_min_129 rows n x y 0 min )) (PreH14 : (out_data_2 = data)) (PreH15 : (out_size_2 = k)) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth (x - 1 ) rows __default__List_Z))) (Znth (x - 1 ) rows __default__List_Z) )
  **  (IntArray.undef_full data k )
|--
  “ ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n) ”
.

Definition minPath_entail_wit_8_split_goal_spatial := 
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z) (out_size_2: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (x > 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data = out_data_2)) (PreH8 : (0 <= x)) (PreH9 : (x < n)) (PreH10 : (0 <= y)) (PreH11 : (y < n)) (PreH12 : (one_pos_z_129 rows x y )) (PreH13 : (checked_neighbor_min_129 rows n x y 0 min )) (PreH14 : (out_data_2 = data)) (PreH15 : (out_size_2 = k)) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth (x - 1 ) rows __default__List_Z))) (Znth (x - 1 ) rows __default__List_Z) )
  **  (IntArray.undef_full data k )
|--
  (IntArray.full row_ptr_2 (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  (IntArray.undef_full data k )
.

Definition minPath_entail_wit_9_1 := 
(
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z) (out_size_2: Z) (grid: Z) (PreH1 : (x <= 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data = out_data_2)) (PreH8 : (0 <= x)) (PreH9 : (x < n)) (PreH10 : (0 <= y)) (PreH11 : (y < n)) (PreH12 : (one_pos_z_129 rows x y )) (PreH13 : (checked_neighbor_min_129 rows n x y 0 min )) (PreH14 : (out_data_2 = data)) (PreH15 : (out_size_2 = k)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_2)
  **  (IntPtrArray2.full grid n rows )
  **  (IntArray.undef_full data k )
|--
  EX (out_size: Z)  (out_data: Z) ,
  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (one_pos_z_129 rows x y ) ” 
  &&  “ (checked_neighbor_min_129 rows n x y 1 min ) ” 
  &&  “ (out_data = data) ” 
  &&  “ (out_size = k) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntPtrArray2.full grid n rows )
  **  (IntArray.undef_full data k )
) \/
(
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z) (out_size_2: Z) (PreH1 : (x <= 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data = out_data_2)) (PreH8 : (0 <= x)) (PreH9 : (x < n)) (PreH10 : (0 <= y)) (PreH11 : (y < n)) (PreH12 : (one_pos_z_129 rows x y )) (PreH13 : (checked_neighbor_min_129 rows n x y 0 min )) (PreH14 : (out_data_2 = data)) (PreH15 : (out_size_2 = k)) ,
  (IntArray.undef_full data k )
|--
  “ (checked_neighbor_min_129 rows n x y 1 min ) ”
  &&  (IntArray.undef_full data k )
).

Definition minPath_entail_wit_9_1_split_goal_1 := 
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z) (out_size_2: Z) (PreH1 : (x <= 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data = out_data_2)) (PreH8 : (0 <= x)) (PreH9 : (x < n)) (PreH10 : (0 <= y)) (PreH11 : (y < n)) (PreH12 : (one_pos_z_129 rows x y )) (PreH13 : (checked_neighbor_min_129 rows n x y 0 min )) (PreH14 : (out_data_2 = data)) (PreH15 : (out_size_2 = k)) ,
  (IntArray.undef_full data k )
|--
  “ (checked_neighbor_min_129 rows n x y 1 min ) ”
.

Definition minPath_entail_wit_9_1_split_goal_spatial := 
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z) (out_size_2: Z) (PreH1 : (x <= 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data = out_data_2)) (PreH8 : (0 <= x)) (PreH9 : (x < n)) (PreH10 : (0 <= y)) (PreH11 : (y < n)) (PreH12 : (one_pos_z_129 rows x y )) (PreH13 : (checked_neighbor_min_129 rows n x y 0 min )) (PreH14 : (out_data_2 = data)) (PreH15 : (out_size_2 = k)) ,
  (IntArray.undef_full data k )
|--
  (IntArray.undef_full data k )
.

Definition minPath_entail_wit_9_2 := 
(
forall (rows: (@list (@list Z))) (row_ptr: Z) (n: Z) (k: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z) (out_size_2: Z) (grid: Z) (PreH1 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) >= min)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data = out_data_2)) (PreH8 : (0 < x)) (PreH9 : (x < n)) (PreH10 : (0 <= y)) (PreH11 : (y < n)) (PreH12 : (one_pos_z_129 rows x y )) (PreH13 : (checked_neighbor_min_129 rows n x y 0 min )) (PreH14 : ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n)) (PreH15 : (out_data_2 = data)) (PreH16 : (out_size_2 = k)) ,
  (IntArray.full row_ptr (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_2)
  **  (IntPtrArray2.missing_i grid n (x - 1 ) row_ptr rows )
  **  (((grid + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.undef_full data k )
|--
  EX (out_size: Z)  (out_data: Z) ,
  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (one_pos_z_129 rows x y ) ” 
  &&  “ (checked_neighbor_min_129 rows n x y 1 min ) ” 
  &&  “ (out_data = data) ” 
  &&  “ (out_size = k) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntPtrArray2.full grid n rows )
  **  (IntArray.undef_full data k )
) \/
(
forall (rows: (@list (@list Z))) (row_ptr: Z) (n: Z) (k: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z) (out_size_2: Z) (grid: Z) (PreH1 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) >= min)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data = out_data_2)) (PreH8 : (0 < x)) (PreH9 : (x < n)) (PreH10 : (0 <= y)) (PreH11 : (y < n)) (PreH12 : (one_pos_z_129 rows x y )) (PreH13 : (checked_neighbor_min_129 rows n x y 0 min )) (PreH14 : ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n)) (PreH15 : (out_data_2 = data)) (PreH16 : (out_size_2 = k)) ,
  (IntArray.full row_ptr (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n (x - 1 ) row_ptr rows )
  **  (((grid + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.undef_full data k )
|--
  “ (checked_neighbor_min_129 rows n x y 1 min ) ”
  &&  (IntPtrArray2.full grid n rows )
  **  (IntArray.undef_full data k )
).

Definition minPath_entail_wit_9_2_split_goal_1 := 
forall (rows: (@list (@list Z))) (row_ptr: Z) (n: Z) (k: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z) (out_size_2: Z) (grid: Z) (PreH1 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) >= min)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data = out_data_2)) (PreH8 : (0 < x)) (PreH9 : (x < n)) (PreH10 : (0 <= y)) (PreH11 : (y < n)) (PreH12 : (one_pos_z_129 rows x y )) (PreH13 : (checked_neighbor_min_129 rows n x y 0 min )) (PreH14 : ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n)) (PreH15 : (out_data_2 = data)) (PreH16 : (out_size_2 = k)) ,
  (IntArray.full row_ptr (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n (x - 1 ) row_ptr rows )
  **  (((grid + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.undef_full data k )
|--
  “ (checked_neighbor_min_129 rows n x y 1 min ) ”
.

Definition minPath_entail_wit_9_2_split_goal_spatial := 
forall (rows: (@list (@list Z))) (row_ptr: Z) (n: Z) (k: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z) (out_size_2: Z) (grid: Z) (PreH1 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) >= min)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data = out_data_2)) (PreH8 : (0 < x)) (PreH9 : (x < n)) (PreH10 : (0 <= y)) (PreH11 : (y < n)) (PreH12 : (one_pos_z_129 rows x y )) (PreH13 : (checked_neighbor_min_129 rows n x y 0 min )) (PreH14 : ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n)) (PreH15 : (out_data_2 = data)) (PreH16 : (out_size_2 = k)) ,
  (IntArray.full row_ptr (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n (x - 1 ) row_ptr rows )
  **  (((grid + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.undef_full data k )
|--
  (IntPtrArray2.full grid n rows )
  **  (IntArray.undef_full data k )
.

Definition minPath_entail_wit_9_3 := 
(
forall (rows: (@list (@list Z))) (row_ptr: Z) (n: Z) (k: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z) (out_size_2: Z) (grid: Z) (PreH1 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) < min)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data = out_data_2)) (PreH8 : (0 < x)) (PreH9 : (x < n)) (PreH10 : (0 <= y)) (PreH11 : (y < n)) (PreH12 : (one_pos_z_129 rows x y )) (PreH13 : (checked_neighbor_min_129 rows n x y 0 min )) (PreH14 : ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n)) (PreH15 : (out_data_2 = data)) (PreH16 : (out_size_2 = k)) ,
  (IntArray.full row_ptr (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_2)
  **  (IntPtrArray2.missing_i grid n (x - 1 ) row_ptr rows )
  **  (((grid + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.undef_full data k )
|--
  EX (out_size: Z)  (out_data: Z) ,
  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (one_pos_z_129 rows x y ) ” 
  &&  “ (checked_neighbor_min_129 rows n x y 1 (Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) ) ” 
  &&  “ (out_data = data) ” 
  &&  “ (out_size = k) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntPtrArray2.full grid n rows )
  **  (IntArray.undef_full data k )
) \/
(
forall (rows: (@list (@list Z))) (row_ptr: Z) (n: Z) (k: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z) (out_size_2: Z) (grid: Z) (PreH1 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) < min)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data = out_data_2)) (PreH8 : (0 < x)) (PreH9 : (x < n)) (PreH10 : (0 <= y)) (PreH11 : (y < n)) (PreH12 : (one_pos_z_129 rows x y )) (PreH13 : (checked_neighbor_min_129 rows n x y 0 min )) (PreH14 : ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n)) (PreH15 : (out_data_2 = data)) (PreH16 : (out_size_2 = k)) ,
  (IntArray.full row_ptr (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n (x - 1 ) row_ptr rows )
  **  (((grid + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.undef_full data k )
|--
  “ (checked_neighbor_min_129 rows n x y 1 (Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) ) ”
  &&  (IntPtrArray2.full grid n rows )
  **  (IntArray.undef_full data k )
).

Definition minPath_entail_wit_9_3_split_goal_1 := 
forall (rows: (@list (@list Z))) (row_ptr: Z) (n: Z) (k: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z) (out_size_2: Z) (grid: Z) (PreH1 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) < min)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data = out_data_2)) (PreH8 : (0 < x)) (PreH9 : (x < n)) (PreH10 : (0 <= y)) (PreH11 : (y < n)) (PreH12 : (one_pos_z_129 rows x y )) (PreH13 : (checked_neighbor_min_129 rows n x y 0 min )) (PreH14 : ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n)) (PreH15 : (out_data_2 = data)) (PreH16 : (out_size_2 = k)) ,
  (IntArray.full row_ptr (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n (x - 1 ) row_ptr rows )
  **  (((grid + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.undef_full data k )
|--
  “ (checked_neighbor_min_129 rows n x y 1 (Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) ) ”
.

Definition minPath_entail_wit_9_3_split_goal_spatial := 
forall (rows: (@list (@list Z))) (row_ptr: Z) (n: Z) (k: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z) (out_size_2: Z) (grid: Z) (PreH1 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) < min)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data = out_data_2)) (PreH8 : (0 < x)) (PreH9 : (x < n)) (PreH10 : (0 <= y)) (PreH11 : (y < n)) (PreH12 : (one_pos_z_129 rows x y )) (PreH13 : (checked_neighbor_min_129 rows n x y 0 min )) (PreH14 : ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n)) (PreH15 : (out_data_2 = data)) (PreH16 : (out_size_2 = k)) ,
  (IntArray.full row_ptr (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n (x - 1 ) row_ptr rows )
  **  (((grid + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.undef_full data k )
|--
  (IntPtrArray2.full grid n rows )
  **  (IntArray.undef_full data k )
.

Definition minPath_entail_wit_10 := 
(
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z) (out_size_2: Z) (grid: Z) (PreH1 : (x < (n - 1 ))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data = out_data_2)) (PreH8 : (0 <= x)) (PreH9 : (x < n)) (PreH10 : (0 <= y)) (PreH11 : (y < n)) (PreH12 : (one_pos_z_129 rows x y )) (PreH13 : (checked_neighbor_min_129 rows n x y 1 min )) (PreH14 : (out_data_2 = data)) (PreH15 : (out_size_2 = k)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_2)
  **  (IntPtrArray2.full grid n rows )
  **  (IntArray.undef_full data k )
|--
  EX (row_ptr: Z)  (out_size: Z)  (out_data: Z) ,
  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (0 <= x) ” 
  &&  “ ((x + 1 ) < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (one_pos_z_129 rows x y ) ” 
  &&  “ (checked_neighbor_min_129 rows n x y 1 min ) ” 
  &&  “ ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n) ” 
  &&  “ (out_data = data) ” 
  &&  “ (out_size = k) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntPtrArray2.missing_i grid n (x + 1 ) row_ptr rows )
  **  (((grid + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  (IntArray.undef_full data k )
) \/
(
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z) (out_size_2: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (x < (n - 1 ))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data = out_data_2)) (PreH8 : (0 <= x)) (PreH9 : (x < n)) (PreH10 : (0 <= y)) (PreH11 : (y < n)) (PreH12 : (one_pos_z_129 rows x y )) (PreH13 : (checked_neighbor_min_129 rows n x y 1 min )) (PreH14 : (out_data_2 = data)) (PreH15 : (out_size_2 = k)) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth (x + 1 ) rows __default__List_Z))) (Znth (x + 1 ) rows __default__List_Z) )
  **  (IntArray.undef_full data k )
|--
  “ ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n) ”
  &&  (IntArray.full row_ptr_2 (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  (IntArray.undef_full data k )
).

Definition minPath_entail_wit_10_split_goal_1 := 
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z) (out_size_2: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (x < (n - 1 ))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data = out_data_2)) (PreH8 : (0 <= x)) (PreH9 : (x < n)) (PreH10 : (0 <= y)) (PreH11 : (y < n)) (PreH12 : (one_pos_z_129 rows x y )) (PreH13 : (checked_neighbor_min_129 rows n x y 1 min )) (PreH14 : (out_data_2 = data)) (PreH15 : (out_size_2 = k)) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth (x + 1 ) rows __default__List_Z))) (Znth (x + 1 ) rows __default__List_Z) )
  **  (IntArray.undef_full data k )
|--
  “ ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n) ”
.

Definition minPath_entail_wit_10_split_goal_spatial := 
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z) (out_size_2: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (x < (n - 1 ))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data = out_data_2)) (PreH8 : (0 <= x)) (PreH9 : (x < n)) (PreH10 : (0 <= y)) (PreH11 : (y < n)) (PreH12 : (one_pos_z_129 rows x y )) (PreH13 : (checked_neighbor_min_129 rows n x y 1 min )) (PreH14 : (out_data_2 = data)) (PreH15 : (out_size_2 = k)) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth (x + 1 ) rows __default__List_Z))) (Znth (x + 1 ) rows __default__List_Z) )
  **  (IntArray.undef_full data k )
|--
  (IntArray.full row_ptr_2 (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  (IntArray.undef_full data k )
.

Definition minPath_entail_wit_11_1 := 
(
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z) (out_size_2: Z) (grid: Z) (PreH1 : (x >= (n - 1 ))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data = out_data_2)) (PreH8 : (0 <= x)) (PreH9 : (x < n)) (PreH10 : (0 <= y)) (PreH11 : (y < n)) (PreH12 : (one_pos_z_129 rows x y )) (PreH13 : (checked_neighbor_min_129 rows n x y 1 min )) (PreH14 : (out_data_2 = data)) (PreH15 : (out_size_2 = k)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_2)
  **  (IntPtrArray2.full grid n rows )
  **  (IntArray.undef_full data k )
|--
  EX (out_size: Z)  (out_data: Z) ,
  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (one_pos_z_129 rows x y ) ” 
  &&  “ (checked_neighbor_min_129 rows n x y 2 min ) ” 
  &&  “ (out_data = data) ” 
  &&  “ (out_size = k) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntPtrArray2.full grid n rows )
  **  (IntArray.undef_full data k )
) \/
(
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z) (out_size_2: Z) (PreH1 : (x >= (n - 1 ))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data = out_data_2)) (PreH8 : (0 <= x)) (PreH9 : (x < n)) (PreH10 : (0 <= y)) (PreH11 : (y < n)) (PreH12 : (one_pos_z_129 rows x y )) (PreH13 : (checked_neighbor_min_129 rows n x y 1 min )) (PreH14 : (out_data_2 = data)) (PreH15 : (out_size_2 = k)) ,
  (IntArray.undef_full data k )
|--
  “ (checked_neighbor_min_129 rows n x y 2 min ) ”
  &&  (IntArray.undef_full data k )
).

Definition minPath_entail_wit_11_1_split_goal_1 := 
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z) (out_size_2: Z) (PreH1 : (x >= (n - 1 ))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data = out_data_2)) (PreH8 : (0 <= x)) (PreH9 : (x < n)) (PreH10 : (0 <= y)) (PreH11 : (y < n)) (PreH12 : (one_pos_z_129 rows x y )) (PreH13 : (checked_neighbor_min_129 rows n x y 1 min )) (PreH14 : (out_data_2 = data)) (PreH15 : (out_size_2 = k)) ,
  (IntArray.undef_full data k )
|--
  “ (checked_neighbor_min_129 rows n x y 2 min ) ”
.

Definition minPath_entail_wit_11_1_split_goal_spatial := 
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z) (out_size_2: Z) (PreH1 : (x >= (n - 1 ))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data = out_data_2)) (PreH8 : (0 <= x)) (PreH9 : (x < n)) (PreH10 : (0 <= y)) (PreH11 : (y < n)) (PreH12 : (one_pos_z_129 rows x y )) (PreH13 : (checked_neighbor_min_129 rows n x y 1 min )) (PreH14 : (out_data_2 = data)) (PreH15 : (out_size_2 = k)) ,
  (IntArray.undef_full data k )
|--
  (IntArray.undef_full data k )
.

Definition minPath_entail_wit_11_2 := 
(
forall (rows: (@list (@list Z))) (row_ptr: Z) (n: Z) (k: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z) (out_size_2: Z) (grid: Z) (PreH1 : ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) >= min)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data = out_data_2)) (PreH8 : (0 <= x)) (PreH9 : ((x + 1 ) < n)) (PreH10 : (0 <= y)) (PreH11 : (y < n)) (PreH12 : (one_pos_z_129 rows x y )) (PreH13 : (checked_neighbor_min_129 rows n x y 1 min )) (PreH14 : ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n)) (PreH15 : (out_data_2 = data)) (PreH16 : (out_size_2 = k)) ,
  (IntArray.full row_ptr (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_2)
  **  (IntPtrArray2.missing_i grid n (x + 1 ) row_ptr rows )
  **  (((grid + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.undef_full data k )
|--
  EX (out_size: Z)  (out_data: Z) ,
  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (one_pos_z_129 rows x y ) ” 
  &&  “ (checked_neighbor_min_129 rows n x y 2 min ) ” 
  &&  “ (out_data = data) ” 
  &&  “ (out_size = k) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntPtrArray2.full grid n rows )
  **  (IntArray.undef_full data k )
) \/
(
forall (rows: (@list (@list Z))) (row_ptr: Z) (n: Z) (k: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z) (out_size_2: Z) (grid: Z) (PreH1 : ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) >= min)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data = out_data_2)) (PreH8 : (0 <= x)) (PreH9 : ((x + 1 ) < n)) (PreH10 : (0 <= y)) (PreH11 : (y < n)) (PreH12 : (one_pos_z_129 rows x y )) (PreH13 : (checked_neighbor_min_129 rows n x y 1 min )) (PreH14 : ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n)) (PreH15 : (out_data_2 = data)) (PreH16 : (out_size_2 = k)) ,
  (IntArray.full row_ptr (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n (x + 1 ) row_ptr rows )
  **  (((grid + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.undef_full data k )
|--
  “ (checked_neighbor_min_129 rows n x y 2 min ) ”
  &&  (IntPtrArray2.full grid n rows )
  **  (IntArray.undef_full data k )
).

Definition minPath_entail_wit_11_2_split_goal_1 := 
forall (rows: (@list (@list Z))) (row_ptr: Z) (n: Z) (k: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z) (out_size_2: Z) (grid: Z) (PreH1 : ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) >= min)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data = out_data_2)) (PreH8 : (0 <= x)) (PreH9 : ((x + 1 ) < n)) (PreH10 : (0 <= y)) (PreH11 : (y < n)) (PreH12 : (one_pos_z_129 rows x y )) (PreH13 : (checked_neighbor_min_129 rows n x y 1 min )) (PreH14 : ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n)) (PreH15 : (out_data_2 = data)) (PreH16 : (out_size_2 = k)) ,
  (IntArray.full row_ptr (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n (x + 1 ) row_ptr rows )
  **  (((grid + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.undef_full data k )
|--
  “ (checked_neighbor_min_129 rows n x y 2 min ) ”
.

Definition minPath_entail_wit_11_2_split_goal_spatial := 
forall (rows: (@list (@list Z))) (row_ptr: Z) (n: Z) (k: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z) (out_size_2: Z) (grid: Z) (PreH1 : ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) >= min)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data = out_data_2)) (PreH8 : (0 <= x)) (PreH9 : ((x + 1 ) < n)) (PreH10 : (0 <= y)) (PreH11 : (y < n)) (PreH12 : (one_pos_z_129 rows x y )) (PreH13 : (checked_neighbor_min_129 rows n x y 1 min )) (PreH14 : ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n)) (PreH15 : (out_data_2 = data)) (PreH16 : (out_size_2 = k)) ,
  (IntArray.full row_ptr (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n (x + 1 ) row_ptr rows )
  **  (((grid + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.undef_full data k )
|--
  (IntPtrArray2.full grid n rows )
  **  (IntArray.undef_full data k )
.

Definition minPath_entail_wit_11_3 := 
(
forall (rows: (@list (@list Z))) (row_ptr: Z) (n: Z) (k: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z) (out_size_2: Z) (grid: Z) (PreH1 : ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) < min)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data = out_data_2)) (PreH8 : (0 <= x)) (PreH9 : ((x + 1 ) < n)) (PreH10 : (0 <= y)) (PreH11 : (y < n)) (PreH12 : (one_pos_z_129 rows x y )) (PreH13 : (checked_neighbor_min_129 rows n x y 1 min )) (PreH14 : ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n)) (PreH15 : (out_data_2 = data)) (PreH16 : (out_size_2 = k)) ,
  (IntArray.full row_ptr (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_2)
  **  (IntPtrArray2.missing_i grid n (x + 1 ) row_ptr rows )
  **  (((grid + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.undef_full data k )
|--
  EX (out_size: Z)  (out_data: Z) ,
  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (one_pos_z_129 rows x y ) ” 
  &&  “ (checked_neighbor_min_129 rows n x y 2 (Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) ) ” 
  &&  “ (out_data = data) ” 
  &&  “ (out_size = k) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntPtrArray2.full grid n rows )
  **  (IntArray.undef_full data k )
) \/
(
forall (rows: (@list (@list Z))) (row_ptr: Z) (n: Z) (k: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z) (out_size_2: Z) (grid: Z) (PreH1 : ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) < min)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data = out_data_2)) (PreH8 : (0 <= x)) (PreH9 : ((x + 1 ) < n)) (PreH10 : (0 <= y)) (PreH11 : (y < n)) (PreH12 : (one_pos_z_129 rows x y )) (PreH13 : (checked_neighbor_min_129 rows n x y 1 min )) (PreH14 : ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n)) (PreH15 : (out_data_2 = data)) (PreH16 : (out_size_2 = k)) ,
  (IntArray.full row_ptr (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n (x + 1 ) row_ptr rows )
  **  (((grid + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.undef_full data k )
|--
  “ (checked_neighbor_min_129 rows n x y 2 (Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) ) ”
  &&  (IntPtrArray2.full grid n rows )
  **  (IntArray.undef_full data k )
).

Definition minPath_entail_wit_11_3_split_goal_1 := 
forall (rows: (@list (@list Z))) (row_ptr: Z) (n: Z) (k: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z) (out_size_2: Z) (grid: Z) (PreH1 : ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) < min)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data = out_data_2)) (PreH8 : (0 <= x)) (PreH9 : ((x + 1 ) < n)) (PreH10 : (0 <= y)) (PreH11 : (y < n)) (PreH12 : (one_pos_z_129 rows x y )) (PreH13 : (checked_neighbor_min_129 rows n x y 1 min )) (PreH14 : ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n)) (PreH15 : (out_data_2 = data)) (PreH16 : (out_size_2 = k)) ,
  (IntArray.full row_ptr (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n (x + 1 ) row_ptr rows )
  **  (((grid + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.undef_full data k )
|--
  “ (checked_neighbor_min_129 rows n x y 2 (Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) ) ”
.

Definition minPath_entail_wit_11_3_split_goal_spatial := 
forall (rows: (@list (@list Z))) (row_ptr: Z) (n: Z) (k: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z) (out_size_2: Z) (grid: Z) (PreH1 : ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) < min)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data = out_data_2)) (PreH8 : (0 <= x)) (PreH9 : ((x + 1 ) < n)) (PreH10 : (0 <= y)) (PreH11 : (y < n)) (PreH12 : (one_pos_z_129 rows x y )) (PreH13 : (checked_neighbor_min_129 rows n x y 1 min )) (PreH14 : ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n)) (PreH15 : (out_data_2 = data)) (PreH16 : (out_size_2 = k)) ,
  (IntArray.full row_ptr (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n (x + 1 ) row_ptr rows )
  **  (((grid + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.undef_full data k )
|--
  (IntPtrArray2.full grid n rows )
  **  (IntArray.undef_full data k )
.

Definition minPath_entail_wit_12 := 
(
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z) (out_size_2: Z) (grid: Z) (PreH1 : (y > 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data = out_data_2)) (PreH8 : (0 <= x)) (PreH9 : (x < n)) (PreH10 : (0 <= y)) (PreH11 : (y < n)) (PreH12 : (one_pos_z_129 rows x y )) (PreH13 : (checked_neighbor_min_129 rows n x y 2 min )) (PreH14 : (out_data_2 = data)) (PreH15 : (out_size_2 = k)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_2)
  **  (IntPtrArray2.full grid n rows )
  **  (IntArray.undef_full data k )
|--
  EX (row_ptr: Z)  (out_size: Z)  (out_data: Z) ,
  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 < y) ” 
  &&  “ (y < n) ” 
  &&  “ (one_pos_z_129 rows x y ) ” 
  &&  “ (checked_neighbor_min_129 rows n x y 2 min ) ” 
  &&  “ ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n) ” 
  &&  “ (out_data = data) ” 
  &&  “ (out_size = k) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntPtrArray2.missing_i grid n x row_ptr rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  (IntArray.undef_full data k )
) \/
(
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z) (out_size_2: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (y > 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data = out_data_2)) (PreH8 : (0 <= x)) (PreH9 : (x < n)) (PreH10 : (0 <= y)) (PreH11 : (y < n)) (PreH12 : (one_pos_z_129 rows x y )) (PreH13 : (checked_neighbor_min_129 rows n x y 2 min )) (PreH14 : (out_data_2 = data)) (PreH15 : (out_size_2 = k)) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth x rows __default__List_Z))) (Znth x rows __default__List_Z) )
  **  (IntArray.undef_full data k )
|--
  “ ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n) ”
  &&  (IntArray.full row_ptr_2 (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  (IntArray.undef_full data k )
).

Definition minPath_entail_wit_12_split_goal_1 := 
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z) (out_size_2: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (y > 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data = out_data_2)) (PreH8 : (0 <= x)) (PreH9 : (x < n)) (PreH10 : (0 <= y)) (PreH11 : (y < n)) (PreH12 : (one_pos_z_129 rows x y )) (PreH13 : (checked_neighbor_min_129 rows n x y 2 min )) (PreH14 : (out_data_2 = data)) (PreH15 : (out_size_2 = k)) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth x rows __default__List_Z))) (Znth x rows __default__List_Z) )
  **  (IntArray.undef_full data k )
|--
  “ ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n) ”
.

Definition minPath_entail_wit_12_split_goal_spatial := 
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z) (out_size_2: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (y > 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data = out_data_2)) (PreH8 : (0 <= x)) (PreH9 : (x < n)) (PreH10 : (0 <= y)) (PreH11 : (y < n)) (PreH12 : (one_pos_z_129 rows x y )) (PreH13 : (checked_neighbor_min_129 rows n x y 2 min )) (PreH14 : (out_data_2 = data)) (PreH15 : (out_size_2 = k)) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth x rows __default__List_Z))) (Znth x rows __default__List_Z) )
  **  (IntArray.undef_full data k )
|--
  (IntArray.full row_ptr_2 (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  (IntArray.undef_full data k )
.

Definition minPath_entail_wit_13_1 := 
(
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z) (out_size_2: Z) (grid: Z) (PreH1 : (y <= 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data = out_data_2)) (PreH8 : (0 <= x)) (PreH9 : (x < n)) (PreH10 : (0 <= y)) (PreH11 : (y < n)) (PreH12 : (one_pos_z_129 rows x y )) (PreH13 : (checked_neighbor_min_129 rows n x y 2 min )) (PreH14 : (out_data_2 = data)) (PreH15 : (out_size_2 = k)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_2)
  **  (IntPtrArray2.full grid n rows )
  **  (IntArray.undef_full data k )
|--
  EX (out_size: Z)  (out_data: Z) ,
  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (one_pos_z_129 rows x y ) ” 
  &&  “ (checked_neighbor_min_129 rows n x y 3 min ) ” 
  &&  “ (out_data = data) ” 
  &&  “ (out_size = k) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntPtrArray2.full grid n rows )
  **  (IntArray.undef_full data k )
) \/
(
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z) (out_size_2: Z) (PreH1 : (y <= 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data = out_data_2)) (PreH8 : (0 <= x)) (PreH9 : (x < n)) (PreH10 : (0 <= y)) (PreH11 : (y < n)) (PreH12 : (one_pos_z_129 rows x y )) (PreH13 : (checked_neighbor_min_129 rows n x y 2 min )) (PreH14 : (out_data_2 = data)) (PreH15 : (out_size_2 = k)) ,
  (IntArray.undef_full data k )
|--
  “ (checked_neighbor_min_129 rows n x y 3 min ) ”
  &&  (IntArray.undef_full data k )
).

Definition minPath_entail_wit_13_1_split_goal_1 := 
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z) (out_size_2: Z) (PreH1 : (y <= 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data = out_data_2)) (PreH8 : (0 <= x)) (PreH9 : (x < n)) (PreH10 : (0 <= y)) (PreH11 : (y < n)) (PreH12 : (one_pos_z_129 rows x y )) (PreH13 : (checked_neighbor_min_129 rows n x y 2 min )) (PreH14 : (out_data_2 = data)) (PreH15 : (out_size_2 = k)) ,
  (IntArray.undef_full data k )
|--
  “ (checked_neighbor_min_129 rows n x y 3 min ) ”
.

Definition minPath_entail_wit_13_1_split_goal_spatial := 
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z) (out_size_2: Z) (PreH1 : (y <= 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data = out_data_2)) (PreH8 : (0 <= x)) (PreH9 : (x < n)) (PreH10 : (0 <= y)) (PreH11 : (y < n)) (PreH12 : (one_pos_z_129 rows x y )) (PreH13 : (checked_neighbor_min_129 rows n x y 2 min )) (PreH14 : (out_data_2 = data)) (PreH15 : (out_size_2 = k)) ,
  (IntArray.undef_full data k )
|--
  (IntArray.undef_full data k )
.

Definition minPath_entail_wit_13_2 := 
(
forall (rows: (@list (@list Z))) (row_ptr: Z) (n: Z) (k: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z) (out_size_2: Z) (grid: Z) (PreH1 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) >= min)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data = out_data_2)) (PreH8 : (0 <= x)) (PreH9 : (x < n)) (PreH10 : (0 < y)) (PreH11 : (y < n)) (PreH12 : (one_pos_z_129 rows x y )) (PreH13 : (checked_neighbor_min_129 rows n x y 2 min )) (PreH14 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) (PreH15 : (out_data_2 = data)) (PreH16 : (out_size_2 = k)) ,
  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_2)
  **  (IntPtrArray2.missing_i grid n x row_ptr rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.undef_full data k )
|--
  EX (out_size: Z)  (out_data: Z) ,
  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (one_pos_z_129 rows x y ) ” 
  &&  “ (checked_neighbor_min_129 rows n x y 3 min ) ” 
  &&  “ (out_data = data) ” 
  &&  “ (out_size = k) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntPtrArray2.full grid n rows )
  **  (IntArray.undef_full data k )
) \/
(
forall (rows: (@list (@list Z))) (row_ptr: Z) (n: Z) (k: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z) (out_size_2: Z) (grid: Z) (PreH1 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) >= min)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data = out_data_2)) (PreH8 : (0 <= x)) (PreH9 : (x < n)) (PreH10 : (0 < y)) (PreH11 : (y < n)) (PreH12 : (one_pos_z_129 rows x y )) (PreH13 : (checked_neighbor_min_129 rows n x y 2 min )) (PreH14 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) (PreH15 : (out_data_2 = data)) (PreH16 : (out_size_2 = k)) ,
  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n x row_ptr rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.undef_full data k )
|--
  “ (checked_neighbor_min_129 rows n x y 3 min ) ”
  &&  (IntPtrArray2.full grid n rows )
  **  (IntArray.undef_full data k )
).

Definition minPath_entail_wit_13_2_split_goal_1 := 
forall (rows: (@list (@list Z))) (row_ptr: Z) (n: Z) (k: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z) (out_size_2: Z) (grid: Z) (PreH1 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) >= min)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data = out_data_2)) (PreH8 : (0 <= x)) (PreH9 : (x < n)) (PreH10 : (0 < y)) (PreH11 : (y < n)) (PreH12 : (one_pos_z_129 rows x y )) (PreH13 : (checked_neighbor_min_129 rows n x y 2 min )) (PreH14 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) (PreH15 : (out_data_2 = data)) (PreH16 : (out_size_2 = k)) ,
  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n x row_ptr rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.undef_full data k )
|--
  “ (checked_neighbor_min_129 rows n x y 3 min ) ”
.

Definition minPath_entail_wit_13_2_split_goal_spatial := 
forall (rows: (@list (@list Z))) (row_ptr: Z) (n: Z) (k: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z) (out_size_2: Z) (grid: Z) (PreH1 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) >= min)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data = out_data_2)) (PreH8 : (0 <= x)) (PreH9 : (x < n)) (PreH10 : (0 < y)) (PreH11 : (y < n)) (PreH12 : (one_pos_z_129 rows x y )) (PreH13 : (checked_neighbor_min_129 rows n x y 2 min )) (PreH14 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) (PreH15 : (out_data_2 = data)) (PreH16 : (out_size_2 = k)) ,
  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n x row_ptr rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.undef_full data k )
|--
  (IntPtrArray2.full grid n rows )
  **  (IntArray.undef_full data k )
.

Definition minPath_entail_wit_13_3 := 
(
forall (rows: (@list (@list Z))) (row_ptr: Z) (n: Z) (k: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z) (out_size_2: Z) (grid: Z) (PreH1 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data = out_data_2)) (PreH8 : (0 <= x)) (PreH9 : (x < n)) (PreH10 : (0 < y)) (PreH11 : (y < n)) (PreH12 : (one_pos_z_129 rows x y )) (PreH13 : (checked_neighbor_min_129 rows n x y 2 min )) (PreH14 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) (PreH15 : (out_data_2 = data)) (PreH16 : (out_size_2 = k)) ,
  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_2)
  **  (IntPtrArray2.missing_i grid n x row_ptr rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.undef_full data k )
|--
  EX (out_size: Z)  (out_data: Z) ,
  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (one_pos_z_129 rows x y ) ” 
  &&  “ (checked_neighbor_min_129 rows n x y 3 (Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) ) ” 
  &&  “ (out_data = data) ” 
  &&  “ (out_size = k) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntPtrArray2.full grid n rows )
  **  (IntArray.undef_full data k )
) \/
(
forall (rows: (@list (@list Z))) (row_ptr: Z) (n: Z) (k: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z) (out_size_2: Z) (grid: Z) (PreH1 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data = out_data_2)) (PreH8 : (0 <= x)) (PreH9 : (x < n)) (PreH10 : (0 < y)) (PreH11 : (y < n)) (PreH12 : (one_pos_z_129 rows x y )) (PreH13 : (checked_neighbor_min_129 rows n x y 2 min )) (PreH14 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) (PreH15 : (out_data_2 = data)) (PreH16 : (out_size_2 = k)) ,
  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n x row_ptr rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.undef_full data k )
|--
  “ (checked_neighbor_min_129 rows n x y 3 (Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) ) ”
  &&  (IntPtrArray2.full grid n rows )
  **  (IntArray.undef_full data k )
).

Definition minPath_entail_wit_13_3_split_goal_1 := 
forall (rows: (@list (@list Z))) (row_ptr: Z) (n: Z) (k: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z) (out_size_2: Z) (grid: Z) (PreH1 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data = out_data_2)) (PreH8 : (0 <= x)) (PreH9 : (x < n)) (PreH10 : (0 < y)) (PreH11 : (y < n)) (PreH12 : (one_pos_z_129 rows x y )) (PreH13 : (checked_neighbor_min_129 rows n x y 2 min )) (PreH14 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) (PreH15 : (out_data_2 = data)) (PreH16 : (out_size_2 = k)) ,
  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n x row_ptr rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.undef_full data k )
|--
  “ (checked_neighbor_min_129 rows n x y 3 (Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) ) ”
.

Definition minPath_entail_wit_13_3_split_goal_spatial := 
forall (rows: (@list (@list Z))) (row_ptr: Z) (n: Z) (k: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z) (out_size_2: Z) (grid: Z) (PreH1 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data = out_data_2)) (PreH8 : (0 <= x)) (PreH9 : (x < n)) (PreH10 : (0 < y)) (PreH11 : (y < n)) (PreH12 : (one_pos_z_129 rows x y )) (PreH13 : (checked_neighbor_min_129 rows n x y 2 min )) (PreH14 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) (PreH15 : (out_data_2 = data)) (PreH16 : (out_size_2 = k)) ,
  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n x row_ptr rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.undef_full data k )
|--
  (IntPtrArray2.full grid n rows )
  **  (IntArray.undef_full data k )
.

Definition minPath_entail_wit_14 := 
(
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z) (out_size_2: Z) (grid: Z) (PreH1 : (y < (n - 1 ))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data = out_data_2)) (PreH8 : (0 <= x)) (PreH9 : (x < n)) (PreH10 : (0 <= y)) (PreH11 : (y < n)) (PreH12 : (one_pos_z_129 rows x y )) (PreH13 : (checked_neighbor_min_129 rows n x y 3 min )) (PreH14 : (out_data_2 = data)) (PreH15 : (out_size_2 = k)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_2)
  **  (IntPtrArray2.full grid n rows )
  **  (IntArray.undef_full data k )
|--
  EX (row_ptr: Z)  (out_size: Z)  (out_data: Z) ,
  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ ((y + 1 ) < n) ” 
  &&  “ (one_pos_z_129 rows x y ) ” 
  &&  “ (checked_neighbor_min_129 rows n x y 3 min ) ” 
  &&  “ ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n) ” 
  &&  “ (out_data = data) ” 
  &&  “ (out_size = k) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntPtrArray2.missing_i grid n x row_ptr rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  (IntArray.undef_full data k )
) \/
(
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z) (out_size_2: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (y < (n - 1 ))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data = out_data_2)) (PreH8 : (0 <= x)) (PreH9 : (x < n)) (PreH10 : (0 <= y)) (PreH11 : (y < n)) (PreH12 : (one_pos_z_129 rows x y )) (PreH13 : (checked_neighbor_min_129 rows n x y 3 min )) (PreH14 : (out_data_2 = data)) (PreH15 : (out_size_2 = k)) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth x rows __default__List_Z))) (Znth x rows __default__List_Z) )
  **  (IntArray.undef_full data k )
|--
  “ ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n) ”
  &&  (IntArray.full row_ptr_2 (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  (IntArray.undef_full data k )
).

Definition minPath_entail_wit_14_split_goal_1 := 
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z) (out_size_2: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (y < (n - 1 ))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data = out_data_2)) (PreH8 : (0 <= x)) (PreH9 : (x < n)) (PreH10 : (0 <= y)) (PreH11 : (y < n)) (PreH12 : (one_pos_z_129 rows x y )) (PreH13 : (checked_neighbor_min_129 rows n x y 3 min )) (PreH14 : (out_data_2 = data)) (PreH15 : (out_size_2 = k)) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth x rows __default__List_Z))) (Znth x rows __default__List_Z) )
  **  (IntArray.undef_full data k )
|--
  “ ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n) ”
.

Definition minPath_entail_wit_14_split_goal_spatial := 
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z) (out_size_2: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (y < (n - 1 ))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data = out_data_2)) (PreH8 : (0 <= x)) (PreH9 : (x < n)) (PreH10 : (0 <= y)) (PreH11 : (y < n)) (PreH12 : (one_pos_z_129 rows x y )) (PreH13 : (checked_neighbor_min_129 rows n x y 3 min )) (PreH14 : (out_data_2 = data)) (PreH15 : (out_size_2 = k)) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth x rows __default__List_Z))) (Znth x rows __default__List_Z) )
  **  (IntArray.undef_full data k )
|--
  (IntArray.full row_ptr_2 (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  (IntArray.undef_full data k )
.

Definition minPath_entail_wit_15_1 := 
(
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z) (out_size_2: Z) (grid: Z) (PreH1 : (y >= (n - 1 ))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data = out_data_2)) (PreH8 : (0 <= x)) (PreH9 : (x < n)) (PreH10 : (0 <= y)) (PreH11 : (y < n)) (PreH12 : (one_pos_z_129 rows x y )) (PreH13 : (checked_neighbor_min_129 rows n x y 3 min )) (PreH14 : (out_data_2 = data)) (PreH15 : (out_size_2 = k)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_2)
  **  (IntPtrArray2.full grid n rows )
  **  (IntArray.undef_full data k )
|--
  EX (out_size: Z)  (out_data: Z) ,
  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (min_neighbor_state_129 rows n x y min ) ” 
  &&  “ (out_data = data) ” 
  &&  “ (out_size = k) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntPtrArray2.full grid n rows )
  **  (IntArray.undef_full data k )
) \/
(
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z) (out_size_2: Z) (PreH1 : (y >= (n - 1 ))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data = out_data_2)) (PreH8 : (0 <= x)) (PreH9 : (x < n)) (PreH10 : (0 <= y)) (PreH11 : (y < n)) (PreH12 : (one_pos_z_129 rows x y )) (PreH13 : (checked_neighbor_min_129 rows n x y 3 min )) (PreH14 : (out_data_2 = data)) (PreH15 : (out_size_2 = k)) ,
  (IntArray.undef_full data k )
|--
  “ (min_neighbor_state_129 rows n x y min ) ”
  &&  (IntArray.undef_full data k )
).

Definition minPath_entail_wit_15_1_split_goal_1 := 
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z) (out_size_2: Z) (PreH1 : (y >= (n - 1 ))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data = out_data_2)) (PreH8 : (0 <= x)) (PreH9 : (x < n)) (PreH10 : (0 <= y)) (PreH11 : (y < n)) (PreH12 : (one_pos_z_129 rows x y )) (PreH13 : (checked_neighbor_min_129 rows n x y 3 min )) (PreH14 : (out_data_2 = data)) (PreH15 : (out_size_2 = k)) ,
  (IntArray.undef_full data k )
|--
  “ (min_neighbor_state_129 rows n x y min ) ”
.

Definition minPath_entail_wit_15_1_split_goal_spatial := 
forall (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z) (out_size_2: Z) (PreH1 : (y >= (n - 1 ))) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data = out_data_2)) (PreH8 : (0 <= x)) (PreH9 : (x < n)) (PreH10 : (0 <= y)) (PreH11 : (y < n)) (PreH12 : (one_pos_z_129 rows x y )) (PreH13 : (checked_neighbor_min_129 rows n x y 3 min )) (PreH14 : (out_data_2 = data)) (PreH15 : (out_size_2 = k)) ,
  (IntArray.undef_full data k )
|--
  (IntArray.undef_full data k )
.

Definition minPath_entail_wit_15_2 := 
(
forall (rows: (@list (@list Z))) (row_ptr: Z) (n: Z) (k: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z) (out_size_2: Z) (grid: Z) (PreH1 : ((Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0) >= min)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data = out_data_2)) (PreH8 : (0 <= x)) (PreH9 : (x < n)) (PreH10 : (0 <= y)) (PreH11 : ((y + 1 ) < n)) (PreH12 : (one_pos_z_129 rows x y )) (PreH13 : (checked_neighbor_min_129 rows n x y 3 min )) (PreH14 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) (PreH15 : (out_data_2 = data)) (PreH16 : (out_size_2 = k)) ,
  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_2)
  **  (IntPtrArray2.missing_i grid n x row_ptr rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.undef_full data k )
|--
  EX (out_size: Z)  (out_data: Z) ,
  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (min_neighbor_state_129 rows n x y min ) ” 
  &&  “ (out_data = data) ” 
  &&  “ (out_size = k) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntPtrArray2.full grid n rows )
  **  (IntArray.undef_full data k )
) \/
(
forall (rows: (@list (@list Z))) (row_ptr: Z) (n: Z) (k: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z) (out_size_2: Z) (grid: Z) (PreH1 : ((Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0) >= min)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data = out_data_2)) (PreH8 : (0 <= x)) (PreH9 : (x < n)) (PreH10 : (0 <= y)) (PreH11 : ((y + 1 ) < n)) (PreH12 : (one_pos_z_129 rows x y )) (PreH13 : (checked_neighbor_min_129 rows n x y 3 min )) (PreH14 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) (PreH15 : (out_data_2 = data)) (PreH16 : (out_size_2 = k)) ,
  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n x row_ptr rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.undef_full data k )
|--
  “ (min_neighbor_state_129 rows n x y min ) ”
  &&  (IntPtrArray2.full grid n rows )
  **  (IntArray.undef_full data k )
).

Definition minPath_entail_wit_15_2_split_goal_1 := 
forall (rows: (@list (@list Z))) (row_ptr: Z) (n: Z) (k: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z) (out_size_2: Z) (grid: Z) (PreH1 : ((Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0) >= min)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data = out_data_2)) (PreH8 : (0 <= x)) (PreH9 : (x < n)) (PreH10 : (0 <= y)) (PreH11 : ((y + 1 ) < n)) (PreH12 : (one_pos_z_129 rows x y )) (PreH13 : (checked_neighbor_min_129 rows n x y 3 min )) (PreH14 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) (PreH15 : (out_data_2 = data)) (PreH16 : (out_size_2 = k)) ,
  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n x row_ptr rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.undef_full data k )
|--
  “ (min_neighbor_state_129 rows n x y min ) ”
.

Definition minPath_entail_wit_15_2_split_goal_spatial := 
forall (rows: (@list (@list Z))) (row_ptr: Z) (n: Z) (k: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z) (out_size_2: Z) (grid: Z) (PreH1 : ((Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0) >= min)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data = out_data_2)) (PreH8 : (0 <= x)) (PreH9 : (x < n)) (PreH10 : (0 <= y)) (PreH11 : ((y + 1 ) < n)) (PreH12 : (one_pos_z_129 rows x y )) (PreH13 : (checked_neighbor_min_129 rows n x y 3 min )) (PreH14 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) (PreH15 : (out_data_2 = data)) (PreH16 : (out_size_2 = k)) ,
  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n x row_ptr rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.undef_full data k )
|--
  (IntPtrArray2.full grid n rows )
  **  (IntArray.undef_full data k )
.

Definition minPath_entail_wit_15_3 := 
(
forall (rows: (@list (@list Z))) (row_ptr: Z) (n: Z) (k: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z) (out_size_2: Z) (grid: Z) (PreH1 : ((Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data = out_data_2)) (PreH8 : (0 <= x)) (PreH9 : (x < n)) (PreH10 : (0 <= y)) (PreH11 : ((y + 1 ) < n)) (PreH12 : (one_pos_z_129 rows x y )) (PreH13 : (checked_neighbor_min_129 rows n x y 3 min )) (PreH14 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) (PreH15 : (out_data_2 = data)) (PreH16 : (out_size_2 = k)) ,
  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_2)
  **  (IntPtrArray2.missing_i grid n x row_ptr rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.undef_full data k )
|--
  EX (out_size: Z)  (out_data: Z) ,
  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (min_neighbor_state_129 rows n x y (Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0) ) ” 
  &&  “ (out_data = data) ” 
  &&  “ (out_size = k) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntPtrArray2.full grid n rows )
  **  (IntArray.undef_full data k )
) \/
(
forall (rows: (@list (@list Z))) (row_ptr: Z) (n: Z) (k: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z) (out_size_2: Z) (grid: Z) (PreH1 : ((Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data = out_data_2)) (PreH8 : (0 <= x)) (PreH9 : (x < n)) (PreH10 : (0 <= y)) (PreH11 : ((y + 1 ) < n)) (PreH12 : (one_pos_z_129 rows x y )) (PreH13 : (checked_neighbor_min_129 rows n x y 3 min )) (PreH14 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) (PreH15 : (out_data_2 = data)) (PreH16 : (out_size_2 = k)) ,
  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n x row_ptr rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.undef_full data k )
|--
  “ (min_neighbor_state_129 rows n x y (Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0) ) ”
  &&  (IntPtrArray2.full grid n rows )
  **  (IntArray.undef_full data k )
).

Definition minPath_entail_wit_15_3_split_goal_1 := 
forall (rows: (@list (@list Z))) (row_ptr: Z) (n: Z) (k: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z) (out_size_2: Z) (grid: Z) (PreH1 : ((Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data = out_data_2)) (PreH8 : (0 <= x)) (PreH9 : (x < n)) (PreH10 : (0 <= y)) (PreH11 : ((y + 1 ) < n)) (PreH12 : (one_pos_z_129 rows x y )) (PreH13 : (checked_neighbor_min_129 rows n x y 3 min )) (PreH14 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) (PreH15 : (out_data_2 = data)) (PreH16 : (out_size_2 = k)) ,
  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n x row_ptr rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.undef_full data k )
|--
  “ (min_neighbor_state_129 rows n x y (Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0) ) ”
.

Definition minPath_entail_wit_15_3_split_goal_spatial := 
forall (rows: (@list (@list Z))) (row_ptr: Z) (n: Z) (k: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z) (out_size_2: Z) (grid: Z) (PreH1 : ((Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data = out_data_2)) (PreH8 : (0 <= x)) (PreH9 : (x < n)) (PreH10 : (0 <= y)) (PreH11 : ((y + 1 ) < n)) (PreH12 : (one_pos_z_129 rows x y )) (PreH13 : (checked_neighbor_min_129 rows n x y 3 min )) (PreH14 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) (PreH15 : (out_data_2 = data)) (PreH16 : (out_size_2 = k)) ,
  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  (IntPtrArray2.missing_i grid n x row_ptr rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.undef_full data k )
|--
  (IntPtrArray2.full grid n rows )
  **  (IntArray.undef_full data k )
.

Definition minPath_entail_wit_16 := 
(
forall (k_pre: Z) (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z) (out_size: Z) (grid: Z) (PreH1 : (2 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= k)) (PreH4 : (k < INT_MAX)) (PreH5 : (out <> 0)) (PreH6 : (data = out_data_2)) (PreH7 : (0 <= x)) (PreH8 : (x < n)) (PreH9 : (0 <= y)) (PreH10 : (y < n)) (PreH11 : (min_neighbor_state_129 rows n x y min )) (PreH12 : (out_data_2 = data)) (PreH13 : (out_size = k)) ,
  ((( &( "k" ) )) # Int  |-> k)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntPtrArray2.full grid n rows )
  **  (IntArray.undef_full data k )
|--
  EX (prefix: (@list Z))  (out_data: Z) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= k_pre) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (min_neighbor_state_129 rows n x y min ) ” 
  &&  “ (output_prefix_129 k_pre min 0 prefix ) ” 
  &&  “ (out_data = data) ”
  &&  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntPtrArray2.full grid n rows )
  **  (IntArray.full data 0 prefix )
  **  (IntArray.undef_seg data 0 k_pre )
) \/
(
forall (k_pre: Z) (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z) (out_size: Z) (PreH1 : (2 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= k)) (PreH4 : (k < INT_MAX)) (PreH5 : (out <> 0)) (PreH6 : (data = out_data_2)) (PreH7 : (0 <= x)) (PreH8 : (x < n)) (PreH9 : (0 <= y)) (PreH10 : (y < n)) (PreH11 : (min_neighbor_state_129 rows n x y min )) (PreH12 : (out_data_2 = data)) (PreH13 : (out_size = k)) ,
  (IntArray.undef_full data k )
|--
  “ (output_prefix_129 k_pre min 0 (@nil Z) ) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (0 <= k_pre) ” 
  &&  “ (k = k_pre) ” 
  &&  “ (out_size = k_pre) ”
  &&  (IntArray.undef_seg data 0 k_pre )
).

Definition minPath_entail_wit_16_split_goal_1 := 
forall (k_pre: Z) (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z) (out_size: Z) (PreH1 : (2 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= k)) (PreH4 : (k < INT_MAX)) (PreH5 : (out <> 0)) (PreH6 : (data = out_data_2)) (PreH7 : (0 <= x)) (PreH8 : (x < n)) (PreH9 : (0 <= y)) (PreH10 : (y < n)) (PreH11 : (min_neighbor_state_129 rows n x y min )) (PreH12 : (out_data_2 = data)) (PreH13 : (out_size = k)) ,
  (IntArray.undef_full data k )
|--
  “ (output_prefix_129 k_pre min 0 (@nil Z) ) ”
.

Definition minPath_entail_wit_16_split_goal_2 := 
forall (k_pre: Z) (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z) (out_size: Z) (PreH1 : (2 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= k)) (PreH4 : (k < INT_MAX)) (PreH5 : (out <> 0)) (PreH6 : (data = out_data_2)) (PreH7 : (0 <= x)) (PreH8 : (x < n)) (PreH9 : (0 <= y)) (PreH10 : (y < n)) (PreH11 : (min_neighbor_state_129 rows n x y min )) (PreH12 : (out_data_2 = data)) (PreH13 : (out_size = k)) ,
  (IntArray.undef_full data k )
|--
  “ (k_pre < INT_MAX) ”
.

Definition minPath_entail_wit_16_split_goal_3 := 
forall (k_pre: Z) (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z) (out_size: Z) (PreH1 : (2 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= k)) (PreH4 : (k < INT_MAX)) (PreH5 : (out <> 0)) (PreH6 : (data = out_data_2)) (PreH7 : (0 <= x)) (PreH8 : (x < n)) (PreH9 : (0 <= y)) (PreH10 : (y < n)) (PreH11 : (min_neighbor_state_129 rows n x y min )) (PreH12 : (out_data_2 = data)) (PreH13 : (out_size = k)) ,
  (IntArray.undef_full data k )
|--
  “ (1 <= k_pre) ”
.

Definition minPath_entail_wit_16_split_goal_4 := 
forall (k_pre: Z) (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z) (out_size: Z) (PreH1 : (2 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= k)) (PreH4 : (k < INT_MAX)) (PreH5 : (out <> 0)) (PreH6 : (data = out_data_2)) (PreH7 : (0 <= x)) (PreH8 : (x < n)) (PreH9 : (0 <= y)) (PreH10 : (y < n)) (PreH11 : (min_neighbor_state_129 rows n x y min )) (PreH12 : (out_data_2 = data)) (PreH13 : (out_size = k)) ,
  (IntArray.undef_full data k )
|--
  “ (0 <= k_pre) ”
.

Definition minPath_entail_wit_16_split_goal_5 := 
forall (k_pre: Z) (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z) (out_size: Z) (PreH1 : (2 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= k)) (PreH4 : (k < INT_MAX)) (PreH5 : (out <> 0)) (PreH6 : (data = out_data_2)) (PreH7 : (0 <= x)) (PreH8 : (x < n)) (PreH9 : (0 <= y)) (PreH10 : (y < n)) (PreH11 : (min_neighbor_state_129 rows n x y min )) (PreH12 : (out_data_2 = data)) (PreH13 : (out_size = k)) ,
  (IntArray.undef_full data k )
|--
  “ (k = k_pre) ”
.

Definition minPath_entail_wit_16_split_goal_6 := 
forall (k_pre: Z) (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z) (out_size: Z) (PreH1 : (2 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= k)) (PreH4 : (k < INT_MAX)) (PreH5 : (out <> 0)) (PreH6 : (data = out_data_2)) (PreH7 : (0 <= x)) (PreH8 : (x < n)) (PreH9 : (0 <= y)) (PreH10 : (y < n)) (PreH11 : (min_neighbor_state_129 rows n x y min )) (PreH12 : (out_data_2 = data)) (PreH13 : (out_size = k)) ,
  (IntArray.undef_full data k )
|--
  “ (out_size = k_pre) ”
.

Definition minPath_entail_wit_16_split_goal_spatial := 
forall (k_pre: Z) (rows: (@list (@list Z))) (n: Z) (k: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z) (out_size: Z) (PreH1 : (2 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= k)) (PreH4 : (k < INT_MAX)) (PreH5 : (out <> 0)) (PreH6 : (data = out_data_2)) (PreH7 : (0 <= x)) (PreH8 : (x < n)) (PreH9 : (0 <= y)) (PreH10 : (y < n)) (PreH11 : (min_neighbor_state_129 rows n x y min )) (PreH12 : (out_data_2 = data)) (PreH13 : (out_size = k)) ,
  (IntArray.undef_full data k )
|--
  (IntArray.undef_seg data 0 k_pre )
.

Definition minPath_entail_wit_17_1 := 
(
forall (k_pre: Z) (rows: (@list (@list Z))) (grid: Z) (prefix_2: (@list Z)) (min: Z) (y: Z) (x: Z) (out_data_2: Z) (data: Z) (out: Z) (n: Z) (t: Z) (PreH1 : ((t % ( 2 ) ) = 0)) (PreH2 : (t < k_pre)) (PreH3 : (0 <= t)) (PreH4 : (t <= k_pre)) (PreH5 : (2 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= k_pre)) (PreH8 : (k_pre < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (data = out_data_2)) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (min_neighbor_state_129 rows n x y min )) (PreH16 : (output_prefix_129 k_pre min t prefix_2 )) (PreH17 : (out_data_2 = data)) ,
  (IntArray.full data (t + 1 ) (app (prefix_2) ((cons (1) ((@nil Z))))) )
  **  (IntArray.undef_seg data (t + 1 ) k_pre )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntPtrArray2.full grid n rows )
|--
  EX (prefix: (@list Z))  (out_data: Z) ,
  “ (0 <= (t + 1 )) ” 
  &&  “ ((t + 1 ) <= k_pre) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (min_neighbor_state_129 rows n x y min ) ” 
  &&  “ (output_prefix_129 k_pre min (t + 1 ) prefix ) ” 
  &&  “ (out_data = data) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntPtrArray2.full grid n rows )
  **  (IntArray.full data (t + 1 ) prefix )
  **  (IntArray.undef_seg data (t + 1 ) k_pre )
) \/
(
forall (k_pre: Z) (rows: (@list (@list Z))) (prefix_2: (@list Z)) (min: Z) (y: Z) (x: Z) (out_data_2: Z) (data: Z) (out: Z) (n: Z) (t: Z) (PreH1 : ((t % ( 2 ) ) = 0)) (PreH2 : (t < k_pre)) (PreH3 : (0 <= t)) (PreH4 : (t <= k_pre)) (PreH5 : (2 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= k_pre)) (PreH8 : (k_pre < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (data = out_data_2)) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (min_neighbor_state_129 rows n x y min )) (PreH16 : (output_prefix_129 k_pre min t prefix_2 )) (PreH17 : (out_data_2 = data)) ,
  TT && emp 
|--
  “ (output_prefix_129 k_pre min (t + 1 ) (app (prefix_2) ((cons (1) ((@nil Z))))) ) ”
  &&  emp
).

Definition minPath_entail_wit_17_1_split_goal_1 := 
forall (k_pre: Z) (rows: (@list (@list Z))) (prefix_2: (@list Z)) (min: Z) (y: Z) (x: Z) (out_data_2: Z) (data: Z) (out: Z) (n: Z) (t: Z) (PreH1 : ((t % ( 2 ) ) = 0)) (PreH2 : (t < k_pre)) (PreH3 : (0 <= t)) (PreH4 : (t <= k_pre)) (PreH5 : (2 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= k_pre)) (PreH8 : (k_pre < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (data = out_data_2)) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (min_neighbor_state_129 rows n x y min )) (PreH16 : (output_prefix_129 k_pre min t prefix_2 )) (PreH17 : (out_data_2 = data)) ,
  TT && emp 
|--
  “ (output_prefix_129 k_pre min (t + 1 ) (app (prefix_2) ((cons (1) ((@nil Z))))) ) ”
.

Definition minPath_entail_wit_17_2 := 
(
forall (k_pre: Z) (rows: (@list (@list Z))) (grid: Z) (prefix_2: (@list Z)) (min: Z) (y: Z) (x: Z) (out_data_2: Z) (data: Z) (out: Z) (n: Z) (t: Z) (PreH1 : ((t % ( 2 ) ) <> 0)) (PreH2 : (t < k_pre)) (PreH3 : (0 <= t)) (PreH4 : (t <= k_pre)) (PreH5 : (2 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= k_pre)) (PreH8 : (k_pre < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (data = out_data_2)) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (min_neighbor_state_129 rows n x y min )) (PreH16 : (output_prefix_129 k_pre min t prefix_2 )) (PreH17 : (out_data_2 = data)) ,
  (IntArray.full data (t + 1 ) (app (prefix_2) ((cons (min) ((@nil Z))))) )
  **  (IntArray.undef_seg data (t + 1 ) k_pre )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntPtrArray2.full grid n rows )
|--
  EX (prefix: (@list Z))  (out_data: Z) ,
  “ (0 <= (t + 1 )) ” 
  &&  “ ((t + 1 ) <= k_pre) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (min_neighbor_state_129 rows n x y min ) ” 
  &&  “ (output_prefix_129 k_pre min (t + 1 ) prefix ) ” 
  &&  “ (out_data = data) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntPtrArray2.full grid n rows )
  **  (IntArray.full data (t + 1 ) prefix )
  **  (IntArray.undef_seg data (t + 1 ) k_pre )
) \/
(
forall (k_pre: Z) (rows: (@list (@list Z))) (prefix_2: (@list Z)) (min: Z) (y: Z) (x: Z) (out_data_2: Z) (data: Z) (out: Z) (n: Z) (t: Z) (PreH1 : ((t % ( 2 ) ) <> 0)) (PreH2 : (t < k_pre)) (PreH3 : (0 <= t)) (PreH4 : (t <= k_pre)) (PreH5 : (2 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= k_pre)) (PreH8 : (k_pre < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (data = out_data_2)) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (min_neighbor_state_129 rows n x y min )) (PreH16 : (output_prefix_129 k_pre min t prefix_2 )) (PreH17 : (out_data_2 = data)) ,
  TT && emp 
|--
  “ (output_prefix_129 k_pre min (t + 1 ) (app (prefix_2) ((cons (min) ((@nil Z))))) ) ”
  &&  emp
).

Definition minPath_entail_wit_17_2_split_goal_1 := 
forall (k_pre: Z) (rows: (@list (@list Z))) (prefix_2: (@list Z)) (min: Z) (y: Z) (x: Z) (out_data_2: Z) (data: Z) (out: Z) (n: Z) (t: Z) (PreH1 : ((t % ( 2 ) ) <> 0)) (PreH2 : (t < k_pre)) (PreH3 : (0 <= t)) (PreH4 : (t <= k_pre)) (PreH5 : (2 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= k_pre)) (PreH8 : (k_pre < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (data = out_data_2)) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (min_neighbor_state_129 rows n x y min )) (PreH16 : (output_prefix_129 k_pre min t prefix_2 )) (PreH17 : (out_data_2 = data)) ,
  TT && emp 
|--
  “ (output_prefix_129 k_pre min (t + 1 ) (app (prefix_2) ((cons (min) ((@nil Z))))) ) ”
.

Definition minPath_entail_wit_18 := 
(
forall (k_pre: Z) (rows: (@list (@list Z))) (grid: Z) (prefix: (@list Z)) (min: Z) (y: Z) (x: Z) (out_data_2: Z) (data: Z) (out: Z) (n: Z) (t: Z) (PreH1 : (t >= k_pre)) (PreH2 : (0 <= t)) (PreH3 : (t <= k_pre)) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (data = out_data_2)) (PreH10 : (0 <= x)) (PreH11 : (x < n)) (PreH12 : (0 <= y)) (PreH13 : (y < n)) (PreH14 : (min_neighbor_state_129 rows n x y min )) (PreH15 : (output_prefix_129 k_pre min t prefix )) (PreH16 : (out_data_2 = data)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntPtrArray2.full grid n rows )
  **  (IntArray.full data t prefix )
  **  (IntArray.undef_seg data t k_pre )
|--
  EX (out_size: Z)  (out_data: Z)  (output_l: (@list Z)) ,
  “ (t = k_pre) ” 
  &&  “ (min_neighbor_state_129 rows n x y min ) ” 
  &&  “ (output_prefix_129 k_pre min k_pre output_l ) ” 
  &&  “ (out_data = data) ” 
  &&  “ (out_size = k_pre) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntPtrArray2.full grid n rows )
  **  (IntArray.full data k_pre output_l )
) \/
(
forall (k_pre: Z) (rows: (@list (@list Z))) (prefix: (@list Z)) (min: Z) (y: Z) (x: Z) (out_data_2: Z) (data: Z) (out: Z) (n: Z) (t: Z) (PreH1 : (t >= k_pre)) (PreH2 : (0 <= t)) (PreH3 : (t <= k_pre)) (PreH4 : (2 <= n)) (PreH5 : (n <= 100)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre < INT_MAX)) (PreH8 : (out <> 0)) (PreH9 : (data = out_data_2)) (PreH10 : (0 <= x)) (PreH11 : (x < n)) (PreH12 : (0 <= y)) (PreH13 : (y < n)) (PreH14 : (min_neighbor_state_129 rows n x y min )) (PreH15 : (output_prefix_129 k_pre min t prefix )) (PreH16 : (out_data_2 = data)) ,
  (IntArray.full data t prefix )
|--
  EX (output_l: (@list Z)) ,
  “ (out_data_2 = data) ” 
  &&  “ (out_data_2 = data) ” 
  &&  “ (t = k_pre) ” 
  &&  “ (min_neighbor_state_129 rows n x y min ) ” 
  &&  “ (output_prefix_129 k_pre min k_pre output_l ) ”
  &&  (IntArray.full data k_pre output_l )
).

Definition minPath_return_wit_1 := 
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (output_l_2: (@list Z)) (t: Z) (k: Z) (min: Z) (y: Z) (x: Z) (n: Z) (out: Z) (out_data: Z) (data_2: Z) (out_size: Z) (grid: Z) (PreH1 : (t = k)) (PreH2 : (min_neighbor_state_129 rows n x y min )) (PreH3 : (output_prefix_129 k min k output_l_2 )) (PreH4 : (out_data = data_2)) (PreH5 : (out_size = k)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntPtrArray2.full grid n rows )
  **  (IntArray.full data_2 k output_l_2 )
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
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (rows: (@list (@list Z))) (output_l_2: (@list Z)) (t: Z) (k: Z) (min: Z) (y: Z) (x: Z) (n: Z) (out: Z) (out_data: Z) (data_2: Z) (out_size: Z) (grid: Z) (PreH1 : (t = k)) (PreH2 : (min_neighbor_state_129 rows n x y min )) (PreH3 : (output_prefix_129 k min k output_l_2 )) (PreH4 : (out_data = data_2)) (PreH5 : (out_size = k)) ,
  (IntPtrArray2.full grid n rows )
  **  (IntArray.full data_2 k output_l_2 )
|--
  EX (output_l: (@list Z))  (minv: Z) ,
  “ (out_size = k_pre) ” 
  &&  “ (out <> 0) ” 
  &&  “ (1 <= minv) ” 
  &&  “ (minv <= (n_pre * n_pre )) ” 
  &&  “ (problem_129_spec_z rows k_pre output_l ) ”
  &&  (IntPtrArray2.full grid_pre n_pre rows )
  **  (IntArray.full out_data k_pre output_l )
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
forall (k_pre: Z) (n_pre: Z) (rows: (@list (@list Z))) (grid: Z) (row_ptr: Z) (y: Z) (x: Z) (out_data: Z) (data: Z) (out: Z) (i: Z) (j: Z)  __default__List_Z (PreH1 : (j < n_pre)) (PreH2 : (0 <= j)) (PreH3 : (j <= n_pre)) (PreH4 : (0 <= i)) (PreH5 : (i < n_pre)) (PreH6 : (2 <= n_pre)) (PreH7 : (n_pre <= 100)) (PreH8 : (1 <= k_pre)) (PreH9 : (k_pre < INT_MAX)) (PreH10 : (out <> 0)) (PreH11 : (data = out_data)) (PreH12 : (0 <= x)) (PreH13 : (x < n_pre)) (PreH14 : (0 <= y)) (PreH15 : (y < n_pre)) (PreH16 : ((Zlength (rows)) = n_pre)) (PreH17 : (problem_129_pre_z rows k_pre )) (PreH18 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH19 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH20 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre)) (PreH21 : (find_one_scan_state_129 rows n_pre i j x y )) (PreH22 : (out_data = data)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntPtrArray2.missing_i grid n_pre i row_ptr rows )
  **  (((grid + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  (IntArray.undef_full data k_pre )
|--
  “ (j < n_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= n_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (2 <= n_pre) ” 
  &&  “ (n_pre <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ (problem_129_pre_z rows k_pre ) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ” 
  &&  “ ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre) ” 
  &&  “ (find_one_scan_state_129 rows n_pre i j x y ) ” 
  &&  “ (out_data = data) ”
  &&  (((row_ptr + (j * sizeof(INT) ) )) # Int  |-> (Znth j (Znth (i) (rows) ((@nil Z))) 0))
  **  (IntArray.missing_i row_ptr j 0 (Zlength ((Znth (i) (rows) ((@nil Z))))) (Znth (i) (rows) ((@nil Z))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntPtrArray2.missing_i grid n_pre i row_ptr rows )
  **  (((grid + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.undef_full data k_pre )
.

Definition minPath_partial_solve_wit_4 := 
forall (rows: (@list (@list Z))) (row_ptr: Z) (n: Z) (k: Z) (out: Z) (data: Z) (out_data: Z) (x: Z) (y: Z) (min: Z) (out_size: Z) (grid: Z) (PreH1 : (2 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= k)) (PreH4 : (k < INT_MAX)) (PreH5 : (out <> 0)) (PreH6 : (data = out_data)) (PreH7 : (0 < x)) (PreH8 : (x < n)) (PreH9 : (0 <= y)) (PreH10 : (y < n)) (PreH11 : (one_pos_z_129 rows x y )) (PreH12 : (checked_neighbor_min_129 rows n x y 0 min )) (PreH13 : ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n)) (PreH14 : (out_data = data)) (PreH15 : (out_size = k)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntPtrArray2.missing_i grid n (x - 1 ) row_ptr rows )
  **  (((grid + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  (IntArray.undef_full data k )
|--
  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (0 < x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (one_pos_z_129 rows x y ) ” 
  &&  “ (checked_neighbor_min_129 rows n x y 0 min ) ” 
  &&  “ ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n) ” 
  &&  “ (out_data = data) ” 
  &&  “ (out_size = k) ”
  &&  (((row_ptr + (y * sizeof(INT) ) )) # Int  |-> (Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0))
  **  (IntArray.missing_i row_ptr y 0 (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntPtrArray2.missing_i grid n (x - 1 ) row_ptr rows )
  **  (((grid + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.undef_full data k )
.

Definition minPath_partial_solve_wit_5 := 
forall (rows: (@list (@list Z))) (row_ptr: Z) (n: Z) (k: Z) (out: Z) (data: Z) (out_data: Z) (x: Z) (y: Z) (min: Z) (out_size: Z) (grid: Z) (PreH1 : ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) < min)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data = out_data)) (PreH8 : (0 < x)) (PreH9 : (x < n)) (PreH10 : (0 <= y)) (PreH11 : (y < n)) (PreH12 : (one_pos_z_129 rows x y )) (PreH13 : (checked_neighbor_min_129 rows n x y 0 min )) (PreH14 : ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n)) (PreH15 : (out_data = data)) (PreH16 : (out_size = k)) ,
  (IntArray.full row_ptr (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntPtrArray2.missing_i grid n (x - 1 ) row_ptr rows )
  **  (((grid + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.undef_full data k )
|--
  “ ((Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0) < min) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (0 < x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (one_pos_z_129 rows x y ) ” 
  &&  “ (checked_neighbor_min_129 rows n x y 0 min ) ” 
  &&  “ ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n) ” 
  &&  “ (out_data = data) ” 
  &&  “ (out_size = k) ”
  &&  (((row_ptr + (y * sizeof(INT) ) )) # Int  |-> (Znth y (Znth ((x - 1 )) (rows) ((@nil Z))) 0))
  **  (IntArray.missing_i row_ptr y 0 (Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntPtrArray2.missing_i grid n (x - 1 ) row_ptr rows )
  **  (((grid + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.undef_full data k )
.

Definition minPath_partial_solve_wit_6 := 
forall (rows: (@list (@list Z))) (row_ptr: Z) (n: Z) (k: Z) (out: Z) (data: Z) (out_data: Z) (x: Z) (y: Z) (min: Z) (out_size: Z) (grid: Z) (PreH1 : (2 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= k)) (PreH4 : (k < INT_MAX)) (PreH5 : (out <> 0)) (PreH6 : (data = out_data)) (PreH7 : (0 <= x)) (PreH8 : ((x + 1 ) < n)) (PreH9 : (0 <= y)) (PreH10 : (y < n)) (PreH11 : (one_pos_z_129 rows x y )) (PreH12 : (checked_neighbor_min_129 rows n x y 1 min )) (PreH13 : ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n)) (PreH14 : (out_data = data)) (PreH15 : (out_size = k)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntPtrArray2.missing_i grid n (x + 1 ) row_ptr rows )
  **  (((grid + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  (IntArray.undef_full data k )
|--
  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (0 <= x) ” 
  &&  “ ((x + 1 ) < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (one_pos_z_129 rows x y ) ” 
  &&  “ (checked_neighbor_min_129 rows n x y 1 min ) ” 
  &&  “ ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n) ” 
  &&  “ (out_data = data) ” 
  &&  “ (out_size = k) ”
  &&  (((row_ptr + (y * sizeof(INT) ) )) # Int  |-> (Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0))
  **  (IntArray.missing_i row_ptr y 0 (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntPtrArray2.missing_i grid n (x + 1 ) row_ptr rows )
  **  (((grid + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.undef_full data k )
.

Definition minPath_partial_solve_wit_7 := 
forall (rows: (@list (@list Z))) (row_ptr: Z) (n: Z) (k: Z) (out: Z) (data: Z) (out_data: Z) (x: Z) (y: Z) (min: Z) (out_size: Z) (grid: Z) (PreH1 : ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) < min)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data = out_data)) (PreH8 : (0 <= x)) (PreH9 : ((x + 1 ) < n)) (PreH10 : (0 <= y)) (PreH11 : (y < n)) (PreH12 : (one_pos_z_129 rows x y )) (PreH13 : (checked_neighbor_min_129 rows n x y 1 min )) (PreH14 : ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n)) (PreH15 : (out_data = data)) (PreH16 : (out_size = k)) ,
  (IntArray.full row_ptr (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntPtrArray2.missing_i grid n (x + 1 ) row_ptr rows )
  **  (((grid + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.undef_full data k )
|--
  “ ((Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0) < min) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (0 <= x) ” 
  &&  “ ((x + 1 ) < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (one_pos_z_129 rows x y ) ” 
  &&  “ (checked_neighbor_min_129 rows n x y 1 min ) ” 
  &&  “ ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n) ” 
  &&  “ (out_data = data) ” 
  &&  “ (out_size = k) ”
  &&  (((row_ptr + (y * sizeof(INT) ) )) # Int  |-> (Znth y (Znth ((x + 1 )) (rows) ((@nil Z))) 0))
  **  (IntArray.missing_i row_ptr y 0 (Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntPtrArray2.missing_i grid n (x + 1 ) row_ptr rows )
  **  (((grid + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.undef_full data k )
.

Definition minPath_partial_solve_wit_8 := 
forall (rows: (@list (@list Z))) (row_ptr: Z) (n: Z) (k: Z) (out: Z) (data: Z) (out_data: Z) (x: Z) (y: Z) (min: Z) (out_size: Z) (grid: Z) (PreH1 : (2 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= k)) (PreH4 : (k < INT_MAX)) (PreH5 : (out <> 0)) (PreH6 : (data = out_data)) (PreH7 : (0 <= x)) (PreH8 : (x < n)) (PreH9 : (0 < y)) (PreH10 : (y < n)) (PreH11 : (one_pos_z_129 rows x y )) (PreH12 : (checked_neighbor_min_129 rows n x y 2 min )) (PreH13 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) (PreH14 : (out_data = data)) (PreH15 : (out_size = k)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntPtrArray2.missing_i grid n x row_ptr rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  (IntArray.undef_full data k )
|--
  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 < y) ” 
  &&  “ (y < n) ” 
  &&  “ (one_pos_z_129 rows x y ) ” 
  &&  “ (checked_neighbor_min_129 rows n x y 2 min ) ” 
  &&  “ ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n) ” 
  &&  “ (out_data = data) ” 
  &&  “ (out_size = k) ”
  &&  (((row_ptr + ((y - 1 ) * sizeof(INT) ) )) # Int  |-> (Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0))
  **  (IntArray.missing_i row_ptr (y - 1 ) 0 (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntPtrArray2.missing_i grid n x row_ptr rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.undef_full data k )
.

Definition minPath_partial_solve_wit_9 := 
forall (rows: (@list (@list Z))) (row_ptr: Z) (n: Z) (k: Z) (out: Z) (data: Z) (out_data: Z) (x: Z) (y: Z) (min: Z) (out_size: Z) (grid: Z) (PreH1 : ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data = out_data)) (PreH8 : (0 <= x)) (PreH9 : (x < n)) (PreH10 : (0 < y)) (PreH11 : (y < n)) (PreH12 : (one_pos_z_129 rows x y )) (PreH13 : (checked_neighbor_min_129 rows n x y 2 min )) (PreH14 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) (PreH15 : (out_data = data)) (PreH16 : (out_size = k)) ,
  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntPtrArray2.missing_i grid n x row_ptr rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.undef_full data k )
|--
  “ ((Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 < y) ” 
  &&  “ (y < n) ” 
  &&  “ (one_pos_z_129 rows x y ) ” 
  &&  “ (checked_neighbor_min_129 rows n x y 2 min ) ” 
  &&  “ ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n) ” 
  &&  “ (out_data = data) ” 
  &&  “ (out_size = k) ”
  &&  (((row_ptr + ((y - 1 ) * sizeof(INT) ) )) # Int  |-> (Znth (y - 1 ) (Znth (x) (rows) ((@nil Z))) 0))
  **  (IntArray.missing_i row_ptr (y - 1 ) 0 (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntPtrArray2.missing_i grid n x row_ptr rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.undef_full data k )
.

Definition minPath_partial_solve_wit_10 := 
forall (rows: (@list (@list Z))) (row_ptr: Z) (n: Z) (k: Z) (out: Z) (data: Z) (out_data: Z) (x: Z) (y: Z) (min: Z) (out_size: Z) (grid: Z) (PreH1 : (2 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= k)) (PreH4 : (k < INT_MAX)) (PreH5 : (out <> 0)) (PreH6 : (data = out_data)) (PreH7 : (0 <= x)) (PreH8 : (x < n)) (PreH9 : (0 <= y)) (PreH10 : ((y + 1 ) < n)) (PreH11 : (one_pos_z_129 rows x y )) (PreH12 : (checked_neighbor_min_129 rows n x y 3 min )) (PreH13 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) (PreH14 : (out_data = data)) (PreH15 : (out_size = k)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntPtrArray2.missing_i grid n x row_ptr rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  (IntArray.undef_full data k )
|--
  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ ((y + 1 ) < n) ” 
  &&  “ (one_pos_z_129 rows x y ) ” 
  &&  “ (checked_neighbor_min_129 rows n x y 3 min ) ” 
  &&  “ ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n) ” 
  &&  “ (out_data = data) ” 
  &&  “ (out_size = k) ”
  &&  (((row_ptr + ((y + 1 ) * sizeof(INT) ) )) # Int  |-> (Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0))
  **  (IntArray.missing_i row_ptr (y + 1 ) 0 (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntPtrArray2.missing_i grid n x row_ptr rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.undef_full data k )
.

Definition minPath_partial_solve_wit_11 := 
forall (rows: (@list (@list Z))) (row_ptr: Z) (n: Z) (k: Z) (out: Z) (data: Z) (out_data: Z) (x: Z) (y: Z) (min: Z) (out_size: Z) (grid: Z) (PreH1 : ((Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min)) (PreH2 : (2 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= k)) (PreH5 : (k < INT_MAX)) (PreH6 : (out <> 0)) (PreH7 : (data = out_data)) (PreH8 : (0 <= x)) (PreH9 : (x < n)) (PreH10 : (0 <= y)) (PreH11 : ((y + 1 ) < n)) (PreH12 : (one_pos_z_129 rows x y )) (PreH13 : (checked_neighbor_min_129 rows n x y 3 min )) (PreH14 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n)) (PreH15 : (out_data = data)) (PreH16 : (out_size = k)) ,
  (IntArray.full row_ptr (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntPtrArray2.missing_i grid n x row_ptr rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.undef_full data k )
|--
  “ ((Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0) < min) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k) ” 
  &&  “ (k < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ ((y + 1 ) < n) ” 
  &&  “ (one_pos_z_129 rows x y ) ” 
  &&  “ (checked_neighbor_min_129 rows n x y 3 min ) ” 
  &&  “ ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n) ” 
  &&  “ (out_data = data) ” 
  &&  “ (out_size = k) ”
  &&  (((row_ptr + ((y + 1 ) * sizeof(INT) ) )) # Int  |-> (Znth (y + 1 ) (Znth (x) (rows) ((@nil Z))) 0))
  **  (IntArray.missing_i row_ptr (y + 1 ) 0 (Zlength ((Znth (x) (rows) ((@nil Z))))) (Znth (x) (rows) ((@nil Z))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size)
  **  (IntPtrArray2.missing_i grid n x row_ptr rows )
  **  (((grid + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.undef_full data k )
.

Definition minPath_partial_solve_wit_12 := 
forall (k_pre: Z) (rows: (@list (@list Z))) (grid: Z) (prefix: (@list Z)) (min: Z) (y: Z) (x: Z) (out_data: Z) (data: Z) (out: Z) (n: Z) (t: Z) (PreH1 : ((t % ( 2 ) ) = 0)) (PreH2 : (t < k_pre)) (PreH3 : (0 <= t)) (PreH4 : (t <= k_pre)) (PreH5 : (2 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= k_pre)) (PreH8 : (k_pre < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (data = out_data)) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (min_neighbor_state_129 rows n x y min )) (PreH16 : (output_prefix_129 k_pre min t prefix )) (PreH17 : (out_data = data)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntPtrArray2.full grid n rows )
  **  (IntArray.full data t prefix )
  **  (IntArray.undef_seg data t k_pre )
|--
  “ ((t % ( 2 ) ) = 0) ” 
  &&  “ (t < k_pre) ” 
  &&  “ (0 <= t) ” 
  &&  “ (t <= k_pre) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (min_neighbor_state_129 rows n x y min ) ” 
  &&  “ (output_prefix_129 k_pre min t prefix ) ” 
  &&  “ (out_data = data) ”
  &&  (((data + (t * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg data (t + 1 ) k_pre )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntPtrArray2.full grid n rows )
  **  (IntArray.full data t prefix )
.

Definition minPath_partial_solve_wit_13 := 
forall (k_pre: Z) (rows: (@list (@list Z))) (grid: Z) (prefix: (@list Z)) (min: Z) (y: Z) (x: Z) (out_data: Z) (data: Z) (out: Z) (n: Z) (t: Z) (PreH1 : ((t % ( 2 ) ) <> 0)) (PreH2 : (t < k_pre)) (PreH3 : (0 <= t)) (PreH4 : (t <= k_pre)) (PreH5 : (2 <= n)) (PreH6 : (n <= 100)) (PreH7 : (1 <= k_pre)) (PreH8 : (k_pre < INT_MAX)) (PreH9 : (out <> 0)) (PreH10 : (data = out_data)) (PreH11 : (0 <= x)) (PreH12 : (x < n)) (PreH13 : (0 <= y)) (PreH14 : (y < n)) (PreH15 : (min_neighbor_state_129 rows n x y min )) (PreH16 : (output_prefix_129 k_pre min t prefix )) (PreH17 : (out_data = data)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntPtrArray2.full grid n rows )
  **  (IntArray.full data t prefix )
  **  (IntArray.undef_seg data t k_pre )
|--
  “ ((t % ( 2 ) ) <> 0) ” 
  &&  “ (t < k_pre) ” 
  &&  “ (0 <= t) ” 
  &&  “ (t <= k_pre) ” 
  &&  “ (2 <= n) ” 
  &&  “ (n <= 100) ” 
  &&  “ (1 <= k_pre) ” 
  &&  “ (k_pre < INT_MAX) ” 
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n) ” 
  &&  “ (min_neighbor_state_129 rows n x y min ) ” 
  &&  “ (output_prefix_129 k_pre min t prefix ) ” 
  &&  “ (out_data = data) ”
  &&  (((data + (t * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg data (t + 1 ) k_pre )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntPtrArray2.full grid n rows )
  **  (IntArray.full data t prefix )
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
Axiom proof_of_minPath_entail_wit_9_1 : minPath_entail_wit_9_1.
Axiom proof_of_minPath_entail_wit_9_2 : minPath_entail_wit_9_2.
Axiom proof_of_minPath_entail_wit_9_3 : minPath_entail_wit_9_3.
Axiom proof_of_minPath_entail_wit_10 : minPath_entail_wit_10.
Axiom proof_of_minPath_entail_wit_11_1 : minPath_entail_wit_11_1.
Axiom proof_of_minPath_entail_wit_11_2 : minPath_entail_wit_11_2.
Axiom proof_of_minPath_entail_wit_11_3 : minPath_entail_wit_11_3.
Axiom proof_of_minPath_entail_wit_12 : minPath_entail_wit_12.
Axiom proof_of_minPath_entail_wit_13_1 : minPath_entail_wit_13_1.
Axiom proof_of_minPath_entail_wit_13_2 : minPath_entail_wit_13_2.
Axiom proof_of_minPath_entail_wit_13_3 : minPath_entail_wit_13_3.
Axiom proof_of_minPath_entail_wit_14 : minPath_entail_wit_14.
Axiom proof_of_minPath_entail_wit_15_1 : minPath_entail_wit_15_1.
Axiom proof_of_minPath_entail_wit_15_2 : minPath_entail_wit_15_2.
Axiom proof_of_minPath_entail_wit_15_3 : minPath_entail_wit_15_3.
Axiom proof_of_minPath_entail_wit_16 : minPath_entail_wit_16.
Axiom proof_of_minPath_entail_wit_17_1 : minPath_entail_wit_17_1.
Axiom proof_of_minPath_entail_wit_17_2 : minPath_entail_wit_17_2.
Axiom proof_of_minPath_entail_wit_18 : minPath_entail_wit_18.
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
