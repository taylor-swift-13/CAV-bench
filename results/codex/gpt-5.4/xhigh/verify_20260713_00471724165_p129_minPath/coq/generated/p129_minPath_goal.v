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
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (y: Z) (x: Z) (out_data: Z) (data: Z) (out: Z) (i: Z)  __default__List_Z (PreH1 : (i < n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (2 <= n_pre)) (PreH5 : (n_pre <= 100)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre < INT_MAX)) (PreH8 : ((n_pre * n_pre ) < INT_MAX)) (PreH9 : ((Zlength (rows)) = n_pre)) (PreH10 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH11 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH12 : (0 <= one_x)) (PreH13 : (one_x < n_pre)) (PreH14 : (0 <= one_y)) (PreH15 : (one_y < n_pre)) (PreH16 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH17 : (out <> 0)) (PreH18 : (data = out_data)) (PreH19 : (0 <= x)) (PreH20 : (x < n_pre)) (PreH21 : (0 <= y)) (PreH22 : (y < n_pre)) (PreH23 : (find_one_scan_state_129 rows n_pre i 0 x y )) ,
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition minPath_safety_wit_5 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (row_ptr: Z) (cell: Z) (j: Z) (i: Z) (out: Z) (data: Z) (out_data: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (0 <= j)) (PreH2 : (j < n_pre)) (PreH3 : (0 <= j)) (PreH4 : (j < n_pre)) (PreH5 : (0 <= i)) (PreH6 : (i < n_pre)) (PreH7 : (0 <= i)) (PreH8 : (i < n_pre)) (PreH9 : (2 <= n_pre)) (PreH10 : (n_pre <= 100)) (PreH11 : (1 <= k_pre)) (PreH12 : (k_pre < INT_MAX)) (PreH13 : ((n_pre * n_pre ) < INT_MAX)) (PreH14 : ((Zlength (rows)) = n_pre)) (PreH15 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH16 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH17 : (0 <= one_x)) (PreH18 : (one_x < n_pre)) (PreH19 : (0 <= one_y)) (PreH20 : (one_y < n_pre)) (PreH21 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH22 : (out <> 0)) (PreH23 : (data = out_data)) (PreH24 : (0 <= x)) (PreH25 : (x < n_pre)) (PreH26 : (0 <= y)) (PreH27 : (y < n_pre)) (PreH28 : (find_one_scan_state_129 rows n_pre i j x y )) (PreH29 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre)) (PreH30 : (cell = (Znth (j) ((Znth (i) (rows) ((@nil Z)))) (0)))) ,
  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  (IntPtrArray2.missing_i grid_pre n_pre i row_ptr rows )
  **  (((grid_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.missing_i row_ptr j 0 n_pre (Znth (i) (rows) ((@nil Z))) )
  **  (((row_ptr + (j * sizeof(INT) ) )) # Int  |-> cell)
  **  (IntArray.undef_full data k_pre )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_6 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (j: Z) (i: Z) (out: Z) (data: Z) (out_data: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (0 <= j)) (PreH2 : (j < n_pre)) (PreH3 : (0 <= j)) (PreH4 : (j < n_pre)) (PreH5 : (0 <= i)) (PreH6 : (i < n_pre)) (PreH7 : (0 <= i)) (PreH8 : (i < n_pre)) (PreH9 : (2 <= n_pre)) (PreH10 : (n_pre <= 100)) (PreH11 : (1 <= k_pre)) (PreH12 : (k_pre < INT_MAX)) (PreH13 : ((n_pre * n_pre ) < INT_MAX)) (PreH14 : ((Zlength (rows)) = n_pre)) (PreH15 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH16 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH17 : (0 <= one_x)) (PreH18 : (one_x < n_pre)) (PreH19 : (0 <= one_y)) (PreH20 : (one_y < n_pre)) (PreH21 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH22 : (out <> 0)) (PreH23 : (data = out_data)) (PreH24 : (0 <= x)) (PreH25 : (x < n_pre)) (PreH26 : (0 <= y)) (PreH27 : (y < n_pre)) (PreH28 : (find_one_scan_state_129 rows n_pre i (j + 1 ) x y )) ,
  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
|--
  “ ((j + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition minPath_safety_wit_7 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (i: Z) (out: Z) (data: Z) (out_data: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (0 <= i)) (PreH2 : (i < n_pre)) (PreH3 : (2 <= n_pre)) (PreH4 : (n_pre <= 100)) (PreH5 : (1 <= k_pre)) (PreH6 : (k_pre < INT_MAX)) (PreH7 : ((n_pre * n_pre ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n_pre)) (PreH9 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH10 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH11 : (0 <= one_x)) (PreH12 : (one_x < n_pre)) (PreH13 : (0 <= one_y)) (PreH14 : (one_y < n_pre)) (PreH15 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH16 : (out <> 0)) (PreH17 : (data = out_data)) (PreH18 : (0 <= x)) (PreH19 : (x < n_pre)) (PreH20 : (0 <= y)) (PreH21 : (y < n_pre)) (PreH22 : (find_one_scan_state_129 rows n_pre (i + 1 ) 0 x y )) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition minPath_safety_wit_8 := 
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (out: Z) (data: Z) (out_data: Z) (y: Z) (x: Z)  __default__List_Z (PreH1 : (2 <= n_pre)) (PreH2 : (n_pre <= 100)) (PreH3 : (1 <= k_pre)) (PreH4 : (k_pre < INT_MAX)) (PreH5 : ((n_pre * n_pre ) < INT_MAX)) (PreH6 : ((Zlength (rows)) = n_pre)) (PreH7 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH8 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH9 : (0 <= one_x)) (PreH10 : (one_x < n_pre)) (PreH11 : (0 <= one_y)) (PreH12 : (one_y < n_pre)) (PreH13 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH14 : (out <> 0)) (PreH15 : (data = out_data)) (PreH16 : (find_one_state_129 rows n_pre n_pre 0 x y )) ,
  ((( &( "min" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
|--
  “ ((n_pre * n_pre ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n_pre * n_pre )) ”
) \/
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (out: Z) (data: Z) (out_data: Z) (y: Z) (x: Z)  __default__List_Z (PreH1 : (2 <= n_pre)) (PreH2 : (n_pre <= 100)) (PreH3 : (1 <= k_pre)) (PreH4 : (k_pre < INT_MAX)) (PreH5 : ((n_pre * n_pre ) < INT_MAX)) (PreH6 : ((Zlength (rows)) = n_pre)) (PreH7 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH8 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH9 : (0 <= one_x)) (PreH10 : (one_x < n_pre)) (PreH11 : (0 <= one_y)) (PreH12 : (one_y < n_pre)) (PreH13 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH14 : (out <> 0)) (PreH15 : (data = out_data)) (PreH16 : (find_one_state_129 rows n_pre n_pre 0 x y )) ,
  ((( &( "min" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
|--
  “ ((n_pre * n_pre ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n_pre * n_pre )) ”
).

Definition minPath_safety_wit_8_split_goal_1 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (out: Z) (data: Z) (out_data: Z) (y: Z) (x: Z)  __default__List_Z (PreH1 : (2 <= n_pre)) (PreH2 : (n_pre <= 100)) (PreH3 : (1 <= k_pre)) (PreH4 : (k_pre < INT_MAX)) (PreH5 : ((n_pre * n_pre ) < INT_MAX)) (PreH6 : ((Zlength (rows)) = n_pre)) (PreH7 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH8 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH9 : (0 <= one_x)) (PreH10 : (one_x < n_pre)) (PreH11 : (0 <= one_y)) (PreH12 : (one_y < n_pre)) (PreH13 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH14 : (out <> 0)) (PreH15 : (data = out_data)) (PreH16 : (find_one_state_129 rows n_pre n_pre 0 x y )) ,
  ((( &( "min" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
|--
  “ ((n_pre * n_pre ) <= INT_MAX) ”
.

Definition minPath_safety_wit_8_split_goal_2 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (out: Z) (data: Z) (out_data: Z) (y: Z) (x: Z)  __default__List_Z (PreH1 : (2 <= n_pre)) (PreH2 : (n_pre <= 100)) (PreH3 : (1 <= k_pre)) (PreH4 : (k_pre < INT_MAX)) (PreH5 : ((n_pre * n_pre ) < INT_MAX)) (PreH6 : ((Zlength (rows)) = n_pre)) (PreH7 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH8 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH9 : (0 <= one_x)) (PreH10 : (one_x < n_pre)) (PreH11 : (0 <= one_y)) (PreH12 : (one_y < n_pre)) (PreH13 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH14 : (out <> 0)) (PreH15 : (data = out_data)) (PreH16 : (find_one_state_129 rows n_pre n_pre 0 x y )) ,
  ((( &( "min" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
|--
  “ ((INT_MIN) <= (n_pre * n_pre )) ”
.

Definition minPath_safety_wit_9 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (out: Z) (data: Z) (out_data: Z) (y: Z) (x: Z) (min: Z)  __default__List_Z (PreH1 : (2 <= n_pre)) (PreH2 : (n_pre <= 100)) (PreH3 : (1 <= k_pre)) (PreH4 : (k_pre < INT_MAX)) (PreH5 : ((n_pre * n_pre ) < INT_MAX)) (PreH6 : ((Zlength (rows)) = n_pre)) (PreH7 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH8 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH9 : (0 <= one_x)) (PreH10 : (one_x < n_pre)) (PreH11 : (0 <= one_y)) (PreH12 : (one_y < n_pre)) (PreH13 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH14 : (out <> 0)) (PreH15 : (data = out_data)) (PreH16 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH17 : (checked_neighbor_min_129 rows n_pre x y 0 min )) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition minPath_safety_wit_10 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (row_ptr: Z) (cell: Z) (out: Z) (data: Z) (out_data: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (2 <= n_pre)) (PreH2 : (n_pre <= 100)) (PreH3 : (1 <= k_pre)) (PreH4 : (k_pre < INT_MAX)) (PreH5 : ((n_pre * n_pre ) < INT_MAX)) (PreH6 : ((Zlength (rows)) = n_pre)) (PreH7 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH8 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH9 : (0 <= one_x)) (PreH10 : (one_x < n_pre)) (PreH11 : (0 <= one_y)) (PreH12 : (one_y < n_pre)) (PreH13 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH14 : (out <> 0)) (PreH15 : (data = out_data)) (PreH16 : (0 < x)) (PreH17 : (x < n_pre)) (PreH18 : (0 <= y)) (PreH19 : (y < n_pre)) (PreH20 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH21 : (checked_neighbor_min_129 rows n_pre x y 0 min )) (PreH22 : ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n_pre)) (PreH23 : (cell = (Znth (y) ((Znth ((x - 1 )) (rows) ((@nil Z)))) (0)))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  (IntPtrArray2.missing_i grid_pre n_pre (x - 1 ) row_ptr rows )
  **  (((grid_pre + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.missing_i row_ptr y 0 n_pre (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  (((row_ptr + (y * sizeof(INT) ) )) # Int  |-> cell)
  **  (IntArray.undef_full data k_pre )
|--
  “ ((x - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (x - 1 )) ”
.

Definition minPath_safety_wit_11 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (row_ptr: Z) (cell: Z) (out: Z) (data: Z) (out_data: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (2 <= n_pre)) (PreH2 : (n_pre <= 100)) (PreH3 : (1 <= k_pre)) (PreH4 : (k_pre < INT_MAX)) (PreH5 : ((n_pre * n_pre ) < INT_MAX)) (PreH6 : ((Zlength (rows)) = n_pre)) (PreH7 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH8 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH9 : (0 <= one_x)) (PreH10 : (one_x < n_pre)) (PreH11 : (0 <= one_y)) (PreH12 : (one_y < n_pre)) (PreH13 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH14 : (out <> 0)) (PreH15 : (data = out_data)) (PreH16 : (0 < x)) (PreH17 : (x < n_pre)) (PreH18 : (0 <= y)) (PreH19 : (y < n_pre)) (PreH20 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH21 : (checked_neighbor_min_129 rows n_pre x y 0 min )) (PreH22 : ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n_pre)) (PreH23 : (cell = (Znth (y) ((Znth ((x - 1 )) (rows) ((@nil Z)))) (0)))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  (IntPtrArray2.missing_i grid_pre n_pre (x - 1 ) row_ptr rows )
  **  (((grid_pre + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.missing_i row_ptr y 0 n_pre (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  (((row_ptr + (y * sizeof(INT) ) )) # Int  |-> cell)
  **  (IntArray.undef_full data k_pre )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_12 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (row_ptr: Z) (cell: Z) (out: Z) (data: Z) (out_data: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (cell < min)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 100)) (PreH4 : (1 <= k_pre)) (PreH5 : (k_pre < INT_MAX)) (PreH6 : ((n_pre * n_pre ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n_pre)) (PreH8 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH9 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH10 : (0 <= one_x)) (PreH11 : (one_x < n_pre)) (PreH12 : (0 <= one_y)) (PreH13 : (one_y < n_pre)) (PreH14 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH15 : (out <> 0)) (PreH16 : (data = out_data)) (PreH17 : (0 < x)) (PreH18 : (x < n_pre)) (PreH19 : (0 <= y)) (PreH20 : (y < n_pre)) (PreH21 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH22 : (checked_neighbor_min_129 rows n_pre x y 0 min )) (PreH23 : ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n_pre)) (PreH24 : (cell = (Znth (y) ((Znth ((x - 1 )) (rows) ((@nil Z)))) (0)))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  (IntPtrArray2.missing_i grid_pre n_pre (x - 1 ) row_ptr rows )
  **  (((grid_pre + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.missing_i row_ptr y 0 n_pre (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  (((row_ptr + (y * sizeof(INT) ) )) # Int  |-> cell)
  **  (IntArray.undef_full data k_pre )
|--
  “ ((x - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (x - 1 )) ”
.

Definition minPath_safety_wit_13 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (row_ptr: Z) (cell: Z) (out: Z) (data: Z) (out_data: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (cell < min)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 100)) (PreH4 : (1 <= k_pre)) (PreH5 : (k_pre < INT_MAX)) (PreH6 : ((n_pre * n_pre ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n_pre)) (PreH8 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH9 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH10 : (0 <= one_x)) (PreH11 : (one_x < n_pre)) (PreH12 : (0 <= one_y)) (PreH13 : (one_y < n_pre)) (PreH14 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH15 : (out <> 0)) (PreH16 : (data = out_data)) (PreH17 : (0 < x)) (PreH18 : (x < n_pre)) (PreH19 : (0 <= y)) (PreH20 : (y < n_pre)) (PreH21 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH22 : (checked_neighbor_min_129 rows n_pre x y 0 min )) (PreH23 : ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n_pre)) (PreH24 : (cell = (Znth (y) ((Znth ((x - 1 )) (rows) ((@nil Z)))) (0)))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  (IntPtrArray2.missing_i grid_pre n_pre (x - 1 ) row_ptr rows )
  **  (((grid_pre + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.missing_i row_ptr y 0 n_pre (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  (((row_ptr + (y * sizeof(INT) ) )) # Int  |-> cell)
  **  (IntArray.undef_full data k_pre )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_14 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (out: Z) (data: Z) (out_data: Z) (y: Z) (x: Z) (min: Z)  __default__List_Z (PreH1 : (2 <= n_pre)) (PreH2 : (n_pre <= 100)) (PreH3 : (1 <= k_pre)) (PreH4 : (k_pre < INT_MAX)) (PreH5 : ((n_pre * n_pre ) < INT_MAX)) (PreH6 : ((Zlength (rows)) = n_pre)) (PreH7 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH8 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH9 : (0 <= one_x)) (PreH10 : (one_x < n_pre)) (PreH11 : (0 <= one_y)) (PreH12 : (one_y < n_pre)) (PreH13 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH14 : (out <> 0)) (PreH15 : (data = out_data)) (PreH16 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH17 : (checked_neighbor_min_129 rows n_pre x y 1 min )) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
|--
  “ ((n_pre - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n_pre - 1 )) ”
.

Definition minPath_safety_wit_15 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (out: Z) (data: Z) (out_data: Z) (y: Z) (x: Z) (min: Z)  __default__List_Z (PreH1 : (2 <= n_pre)) (PreH2 : (n_pre <= 100)) (PreH3 : (1 <= k_pre)) (PreH4 : (k_pre < INT_MAX)) (PreH5 : ((n_pre * n_pre ) < INT_MAX)) (PreH6 : ((Zlength (rows)) = n_pre)) (PreH7 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH8 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH9 : (0 <= one_x)) (PreH10 : (one_x < n_pre)) (PreH11 : (0 <= one_y)) (PreH12 : (one_y < n_pre)) (PreH13 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH14 : (out <> 0)) (PreH15 : (data = out_data)) (PreH16 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH17 : (checked_neighbor_min_129 rows n_pre x y 1 min )) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_16 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (row_ptr: Z) (cell: Z) (out: Z) (data: Z) (out_data: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (2 <= n_pre)) (PreH2 : (n_pre <= 100)) (PreH3 : (1 <= k_pre)) (PreH4 : (k_pre < INT_MAX)) (PreH5 : ((n_pre * n_pre ) < INT_MAX)) (PreH6 : ((Zlength (rows)) = n_pre)) (PreH7 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH8 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH9 : (0 <= one_x)) (PreH10 : (one_x < n_pre)) (PreH11 : (0 <= one_y)) (PreH12 : (one_y < n_pre)) (PreH13 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH14 : (out <> 0)) (PreH15 : (data = out_data)) (PreH16 : (0 <= x)) (PreH17 : ((x + 1 ) < n_pre)) (PreH18 : (0 <= y)) (PreH19 : (y < n_pre)) (PreH20 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH21 : (checked_neighbor_min_129 rows n_pre x y 1 min )) (PreH22 : ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n_pre)) (PreH23 : (cell = (Znth (y) ((Znth ((x + 1 )) (rows) ((@nil Z)))) (0)))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  (IntPtrArray2.missing_i grid_pre n_pre (x + 1 ) row_ptr rows )
  **  (((grid_pre + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.missing_i row_ptr y 0 n_pre (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  (((row_ptr + (y * sizeof(INT) ) )) # Int  |-> cell)
  **  (IntArray.undef_full data k_pre )
|--
  “ ((x + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (x + 1 )) ”
.

Definition minPath_safety_wit_17 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (row_ptr: Z) (cell: Z) (out: Z) (data: Z) (out_data: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (2 <= n_pre)) (PreH2 : (n_pre <= 100)) (PreH3 : (1 <= k_pre)) (PreH4 : (k_pre < INT_MAX)) (PreH5 : ((n_pre * n_pre ) < INT_MAX)) (PreH6 : ((Zlength (rows)) = n_pre)) (PreH7 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH8 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH9 : (0 <= one_x)) (PreH10 : (one_x < n_pre)) (PreH11 : (0 <= one_y)) (PreH12 : (one_y < n_pre)) (PreH13 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH14 : (out <> 0)) (PreH15 : (data = out_data)) (PreH16 : (0 <= x)) (PreH17 : ((x + 1 ) < n_pre)) (PreH18 : (0 <= y)) (PreH19 : (y < n_pre)) (PreH20 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH21 : (checked_neighbor_min_129 rows n_pre x y 1 min )) (PreH22 : ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n_pre)) (PreH23 : (cell = (Znth (y) ((Znth ((x + 1 )) (rows) ((@nil Z)))) (0)))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  (IntPtrArray2.missing_i grid_pre n_pre (x + 1 ) row_ptr rows )
  **  (((grid_pre + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.missing_i row_ptr y 0 n_pre (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  (((row_ptr + (y * sizeof(INT) ) )) # Int  |-> cell)
  **  (IntArray.undef_full data k_pre )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_18 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (row_ptr: Z) (cell: Z) (out: Z) (data: Z) (out_data: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (cell < min)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 100)) (PreH4 : (1 <= k_pre)) (PreH5 : (k_pre < INT_MAX)) (PreH6 : ((n_pre * n_pre ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n_pre)) (PreH8 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH9 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH10 : (0 <= one_x)) (PreH11 : (one_x < n_pre)) (PreH12 : (0 <= one_y)) (PreH13 : (one_y < n_pre)) (PreH14 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH15 : (out <> 0)) (PreH16 : (data = out_data)) (PreH17 : (0 <= x)) (PreH18 : ((x + 1 ) < n_pre)) (PreH19 : (0 <= y)) (PreH20 : (y < n_pre)) (PreH21 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH22 : (checked_neighbor_min_129 rows n_pre x y 1 min )) (PreH23 : ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n_pre)) (PreH24 : (cell = (Znth (y) ((Znth ((x + 1 )) (rows) ((@nil Z)))) (0)))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  (IntPtrArray2.missing_i grid_pre n_pre (x + 1 ) row_ptr rows )
  **  (((grid_pre + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.missing_i row_ptr y 0 n_pre (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  (((row_ptr + (y * sizeof(INT) ) )) # Int  |-> cell)
  **  (IntArray.undef_full data k_pre )
|--
  “ ((x + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (x + 1 )) ”
.

Definition minPath_safety_wit_19 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (row_ptr: Z) (cell: Z) (out: Z) (data: Z) (out_data: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (cell < min)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 100)) (PreH4 : (1 <= k_pre)) (PreH5 : (k_pre < INT_MAX)) (PreH6 : ((n_pre * n_pre ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n_pre)) (PreH8 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH9 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH10 : (0 <= one_x)) (PreH11 : (one_x < n_pre)) (PreH12 : (0 <= one_y)) (PreH13 : (one_y < n_pre)) (PreH14 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH15 : (out <> 0)) (PreH16 : (data = out_data)) (PreH17 : (0 <= x)) (PreH18 : ((x + 1 ) < n_pre)) (PreH19 : (0 <= y)) (PreH20 : (y < n_pre)) (PreH21 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH22 : (checked_neighbor_min_129 rows n_pre x y 1 min )) (PreH23 : ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n_pre)) (PreH24 : (cell = (Znth (y) ((Znth ((x + 1 )) (rows) ((@nil Z)))) (0)))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  (IntPtrArray2.missing_i grid_pre n_pre (x + 1 ) row_ptr rows )
  **  (((grid_pre + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.missing_i row_ptr y 0 n_pre (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  (((row_ptr + (y * sizeof(INT) ) )) # Int  |-> cell)
  **  (IntArray.undef_full data k_pre )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_20 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (out: Z) (data: Z) (out_data: Z) (y: Z) (x: Z) (min: Z)  __default__List_Z (PreH1 : (2 <= n_pre)) (PreH2 : (n_pre <= 100)) (PreH3 : (1 <= k_pre)) (PreH4 : (k_pre < INT_MAX)) (PreH5 : ((n_pre * n_pre ) < INT_MAX)) (PreH6 : ((Zlength (rows)) = n_pre)) (PreH7 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH8 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH9 : (0 <= one_x)) (PreH10 : (one_x < n_pre)) (PreH11 : (0 <= one_y)) (PreH12 : (one_y < n_pre)) (PreH13 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH14 : (out <> 0)) (PreH15 : (data = out_data)) (PreH16 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH17 : (checked_neighbor_min_129 rows n_pre x y 2 min )) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition minPath_safety_wit_21 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (row_ptr: Z) (cell: Z) (out: Z) (data: Z) (out_data: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (2 <= n_pre)) (PreH2 : (n_pre <= 100)) (PreH3 : (1 <= k_pre)) (PreH4 : (k_pre < INT_MAX)) (PreH5 : ((n_pre * n_pre ) < INT_MAX)) (PreH6 : ((Zlength (rows)) = n_pre)) (PreH7 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH8 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH9 : (0 <= one_x)) (PreH10 : (one_x < n_pre)) (PreH11 : (0 <= one_y)) (PreH12 : (one_y < n_pre)) (PreH13 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH14 : (out <> 0)) (PreH15 : (data = out_data)) (PreH16 : (0 <= x)) (PreH17 : (x < n_pre)) (PreH18 : (0 < y)) (PreH19 : (y < n_pre)) (PreH20 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH21 : (checked_neighbor_min_129 rows n_pre x y 2 min )) (PreH22 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n_pre)) (PreH23 : (cell = (Znth ((y - 1 )) ((Znth (x) (rows) ((@nil Z)))) (0)))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.missing_i row_ptr (y - 1 ) 0 n_pre (Znth (x) (rows) ((@nil Z))) )
  **  (((row_ptr + ((y - 1 ) * sizeof(INT) ) )) # Int  |-> cell)
  **  (IntArray.undef_full data k_pre )
|--
  “ ((y - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (y - 1 )) ”
.

Definition minPath_safety_wit_22 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (row_ptr: Z) (cell: Z) (out: Z) (data: Z) (out_data: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (2 <= n_pre)) (PreH2 : (n_pre <= 100)) (PreH3 : (1 <= k_pre)) (PreH4 : (k_pre < INT_MAX)) (PreH5 : ((n_pre * n_pre ) < INT_MAX)) (PreH6 : ((Zlength (rows)) = n_pre)) (PreH7 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH8 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH9 : (0 <= one_x)) (PreH10 : (one_x < n_pre)) (PreH11 : (0 <= one_y)) (PreH12 : (one_y < n_pre)) (PreH13 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH14 : (out <> 0)) (PreH15 : (data = out_data)) (PreH16 : (0 <= x)) (PreH17 : (x < n_pre)) (PreH18 : (0 < y)) (PreH19 : (y < n_pre)) (PreH20 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH21 : (checked_neighbor_min_129 rows n_pre x y 2 min )) (PreH22 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n_pre)) (PreH23 : (cell = (Znth ((y - 1 )) ((Znth (x) (rows) ((@nil Z)))) (0)))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.missing_i row_ptr (y - 1 ) 0 n_pre (Znth (x) (rows) ((@nil Z))) )
  **  (((row_ptr + ((y - 1 ) * sizeof(INT) ) )) # Int  |-> cell)
  **  (IntArray.undef_full data k_pre )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_23 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (row_ptr: Z) (cell: Z) (out: Z) (data: Z) (out_data: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (cell < min)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 100)) (PreH4 : (1 <= k_pre)) (PreH5 : (k_pre < INT_MAX)) (PreH6 : ((n_pre * n_pre ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n_pre)) (PreH8 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH9 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH10 : (0 <= one_x)) (PreH11 : (one_x < n_pre)) (PreH12 : (0 <= one_y)) (PreH13 : (one_y < n_pre)) (PreH14 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH15 : (out <> 0)) (PreH16 : (data = out_data)) (PreH17 : (0 <= x)) (PreH18 : (x < n_pre)) (PreH19 : (0 < y)) (PreH20 : (y < n_pre)) (PreH21 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH22 : (checked_neighbor_min_129 rows n_pre x y 2 min )) (PreH23 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n_pre)) (PreH24 : (cell = (Znth ((y - 1 )) ((Znth (x) (rows) ((@nil Z)))) (0)))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.missing_i row_ptr (y - 1 ) 0 n_pre (Znth (x) (rows) ((@nil Z))) )
  **  (((row_ptr + ((y - 1 ) * sizeof(INT) ) )) # Int  |-> cell)
  **  (IntArray.undef_full data k_pre )
|--
  “ ((y - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (y - 1 )) ”
.

Definition minPath_safety_wit_24 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (row_ptr: Z) (cell: Z) (out: Z) (data: Z) (out_data: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (cell < min)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 100)) (PreH4 : (1 <= k_pre)) (PreH5 : (k_pre < INT_MAX)) (PreH6 : ((n_pre * n_pre ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n_pre)) (PreH8 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH9 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH10 : (0 <= one_x)) (PreH11 : (one_x < n_pre)) (PreH12 : (0 <= one_y)) (PreH13 : (one_y < n_pre)) (PreH14 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH15 : (out <> 0)) (PreH16 : (data = out_data)) (PreH17 : (0 <= x)) (PreH18 : (x < n_pre)) (PreH19 : (0 < y)) (PreH20 : (y < n_pre)) (PreH21 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH22 : (checked_neighbor_min_129 rows n_pre x y 2 min )) (PreH23 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n_pre)) (PreH24 : (cell = (Znth ((y - 1 )) ((Znth (x) (rows) ((@nil Z)))) (0)))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.missing_i row_ptr (y - 1 ) 0 n_pre (Znth (x) (rows) ((@nil Z))) )
  **  (((row_ptr + ((y - 1 ) * sizeof(INT) ) )) # Int  |-> cell)
  **  (IntArray.undef_full data k_pre )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_25 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (out: Z) (data: Z) (out_data: Z) (y: Z) (x: Z) (min: Z)  __default__List_Z (PreH1 : (2 <= n_pre)) (PreH2 : (n_pre <= 100)) (PreH3 : (1 <= k_pre)) (PreH4 : (k_pre < INT_MAX)) (PreH5 : ((n_pre * n_pre ) < INT_MAX)) (PreH6 : ((Zlength (rows)) = n_pre)) (PreH7 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH8 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH9 : (0 <= one_x)) (PreH10 : (one_x < n_pre)) (PreH11 : (0 <= one_y)) (PreH12 : (one_y < n_pre)) (PreH13 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH14 : (out <> 0)) (PreH15 : (data = out_data)) (PreH16 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH17 : (checked_neighbor_min_129 rows n_pre x y 3 min )) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
|--
  “ ((n_pre - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (n_pre - 1 )) ”
.

Definition minPath_safety_wit_26 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (out: Z) (data: Z) (out_data: Z) (y: Z) (x: Z) (min: Z)  __default__List_Z (PreH1 : (2 <= n_pre)) (PreH2 : (n_pre <= 100)) (PreH3 : (1 <= k_pre)) (PreH4 : (k_pre < INT_MAX)) (PreH5 : ((n_pre * n_pre ) < INT_MAX)) (PreH6 : ((Zlength (rows)) = n_pre)) (PreH7 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH8 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH9 : (0 <= one_x)) (PreH10 : (one_x < n_pre)) (PreH11 : (0 <= one_y)) (PreH12 : (one_y < n_pre)) (PreH13 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH14 : (out <> 0)) (PreH15 : (data = out_data)) (PreH16 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH17 : (checked_neighbor_min_129 rows n_pre x y 3 min )) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_27 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (row_ptr: Z) (cell: Z) (out: Z) (data: Z) (out_data: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (2 <= n_pre)) (PreH2 : (n_pre <= 100)) (PreH3 : (1 <= k_pre)) (PreH4 : (k_pre < INT_MAX)) (PreH5 : ((n_pre * n_pre ) < INT_MAX)) (PreH6 : ((Zlength (rows)) = n_pre)) (PreH7 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH8 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH9 : (0 <= one_x)) (PreH10 : (one_x < n_pre)) (PreH11 : (0 <= one_y)) (PreH12 : (one_y < n_pre)) (PreH13 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH14 : (out <> 0)) (PreH15 : (data = out_data)) (PreH16 : (0 <= x)) (PreH17 : (x < n_pre)) (PreH18 : (0 <= y)) (PreH19 : ((y + 1 ) < n_pre)) (PreH20 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH21 : (checked_neighbor_min_129 rows n_pre x y 3 min )) (PreH22 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n_pre)) (PreH23 : (cell = (Znth ((y + 1 )) ((Znth (x) (rows) ((@nil Z)))) (0)))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.missing_i row_ptr (y + 1 ) 0 n_pre (Znth (x) (rows) ((@nil Z))) )
  **  (((row_ptr + ((y + 1 ) * sizeof(INT) ) )) # Int  |-> cell)
  **  (IntArray.undef_full data k_pre )
|--
  “ ((y + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (y + 1 )) ”
.

Definition minPath_safety_wit_28 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (row_ptr: Z) (cell: Z) (out: Z) (data: Z) (out_data: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (2 <= n_pre)) (PreH2 : (n_pre <= 100)) (PreH3 : (1 <= k_pre)) (PreH4 : (k_pre < INT_MAX)) (PreH5 : ((n_pre * n_pre ) < INT_MAX)) (PreH6 : ((Zlength (rows)) = n_pre)) (PreH7 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH8 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH9 : (0 <= one_x)) (PreH10 : (one_x < n_pre)) (PreH11 : (0 <= one_y)) (PreH12 : (one_y < n_pre)) (PreH13 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH14 : (out <> 0)) (PreH15 : (data = out_data)) (PreH16 : (0 <= x)) (PreH17 : (x < n_pre)) (PreH18 : (0 <= y)) (PreH19 : ((y + 1 ) < n_pre)) (PreH20 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH21 : (checked_neighbor_min_129 rows n_pre x y 3 min )) (PreH22 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n_pre)) (PreH23 : (cell = (Znth ((y + 1 )) ((Znth (x) (rows) ((@nil Z)))) (0)))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.missing_i row_ptr (y + 1 ) 0 n_pre (Znth (x) (rows) ((@nil Z))) )
  **  (((row_ptr + ((y + 1 ) * sizeof(INT) ) )) # Int  |-> cell)
  **  (IntArray.undef_full data k_pre )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_29 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (row_ptr: Z) (cell: Z) (out: Z) (data: Z) (out_data: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (cell < min)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 100)) (PreH4 : (1 <= k_pre)) (PreH5 : (k_pre < INT_MAX)) (PreH6 : ((n_pre * n_pre ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n_pre)) (PreH8 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH9 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH10 : (0 <= one_x)) (PreH11 : (one_x < n_pre)) (PreH12 : (0 <= one_y)) (PreH13 : (one_y < n_pre)) (PreH14 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH15 : (out <> 0)) (PreH16 : (data = out_data)) (PreH17 : (0 <= x)) (PreH18 : (x < n_pre)) (PreH19 : (0 <= y)) (PreH20 : ((y + 1 ) < n_pre)) (PreH21 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH22 : (checked_neighbor_min_129 rows n_pre x y 3 min )) (PreH23 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n_pre)) (PreH24 : (cell = (Znth ((y + 1 )) ((Znth (x) (rows) ((@nil Z)))) (0)))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.missing_i row_ptr (y + 1 ) 0 n_pre (Znth (x) (rows) ((@nil Z))) )
  **  (((row_ptr + ((y + 1 ) * sizeof(INT) ) )) # Int  |-> cell)
  **  (IntArray.undef_full data k_pre )
|--
  “ ((y + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (y + 1 )) ”
.

Definition minPath_safety_wit_30 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (row_ptr: Z) (cell: Z) (out: Z) (data: Z) (out_data: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (cell < min)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 100)) (PreH4 : (1 <= k_pre)) (PreH5 : (k_pre < INT_MAX)) (PreH6 : ((n_pre * n_pre ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n_pre)) (PreH8 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH9 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH10 : (0 <= one_x)) (PreH11 : (one_x < n_pre)) (PreH12 : (0 <= one_y)) (PreH13 : (one_y < n_pre)) (PreH14 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH15 : (out <> 0)) (PreH16 : (data = out_data)) (PreH17 : (0 <= x)) (PreH18 : (x < n_pre)) (PreH19 : (0 <= y)) (PreH20 : ((y + 1 ) < n_pre)) (PreH21 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH22 : (checked_neighbor_min_129 rows n_pre x y 3 min )) (PreH23 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n_pre)) (PreH24 : (cell = (Znth ((y + 1 )) ((Znth (x) (rows) ((@nil Z)))) (0)))) ,
  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.missing_i row_ptr (y + 1 ) 0 n_pre (Znth (x) (rows) ((@nil Z))) )
  **  (((row_ptr + ((y + 1 ) * sizeof(INT) ) )) # Int  |-> cell)
  **  (IntArray.undef_full data k_pre )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_31 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (out: Z) (data: Z) (out_data: Z) (min: Z) (y: Z) (x: Z)  __default__List_Z (PreH1 : (2 <= n_pre)) (PreH2 : (n_pre <= 100)) (PreH3 : (1 <= k_pre)) (PreH4 : (k_pre < INT_MAX)) (PreH5 : ((n_pre * n_pre ) < INT_MAX)) (PreH6 : ((Zlength (rows)) = n_pre)) (PreH7 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH8 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH9 : (0 <= one_x)) (PreH10 : (one_x < n_pre)) (PreH11 : (0 <= one_y)) (PreH12 : (one_y < n_pre)) (PreH13 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH14 : (out <> 0)) (PreH15 : (data = out_data)) (PreH16 : (min_neighbor_state_129 rows n_pre x y min )) ,
  ((( &( "t" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition minPath_safety_wit_32 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (output_l: (@list Z)) (t: Z) (out: Z) (data: Z) (out_data: Z) (min: Z) (y: Z) (x: Z)  __default__List_Z (PreH1 : (0 <= t)) (PreH2 : (t < k_pre)) (PreH3 : (2 <= n_pre)) (PreH4 : (n_pre <= 100)) (PreH5 : (1 <= k_pre)) (PreH6 : (k_pre < INT_MAX)) (PreH7 : ((n_pre * n_pre ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n_pre)) (PreH9 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH10 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH11 : (0 <= one_x)) (PreH12 : (one_x < n_pre)) (PreH13 : (0 <= one_y)) (PreH14 : (one_y < n_pre)) (PreH15 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH16 : (out <> 0)) (PreH17 : (data = out_data)) (PreH18 : (min_neighbor_state_129 rows n_pre x y min )) (PreH19 : (output_prefix_129 k_pre min t output_l )) ,
  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray.seg data 0 t output_l )
  **  (((data + (t * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg data (t + 1 ) k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
|--
  “ ((t <> (INT_MIN)) \/ (2 <> (-1))) ” 
  &&  “ (2 <> 0) ”
.

Definition minPath_safety_wit_33 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (output_l: (@list Z)) (t: Z) (out: Z) (data: Z) (out_data: Z) (min: Z) (y: Z) (x: Z)  __default__List_Z (PreH1 : (0 <= t)) (PreH2 : (t < k_pre)) (PreH3 : (2 <= n_pre)) (PreH4 : (n_pre <= 100)) (PreH5 : (1 <= k_pre)) (PreH6 : (k_pre < INT_MAX)) (PreH7 : ((n_pre * n_pre ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n_pre)) (PreH9 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH10 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH11 : (0 <= one_x)) (PreH12 : (one_x < n_pre)) (PreH13 : (0 <= one_y)) (PreH14 : (one_y < n_pre)) (PreH15 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH16 : (out <> 0)) (PreH17 : (data = out_data)) (PreH18 : (min_neighbor_state_129 rows n_pre x y min )) (PreH19 : (output_prefix_129 k_pre min t output_l )) ,
  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray.seg data 0 t output_l )
  **  (((data + (t * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg data (t + 1 ) k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition minPath_safety_wit_34 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (output_l: (@list Z)) (t: Z) (out: Z) (data: Z) (out_data: Z) (min: Z) (y: Z) (x: Z)  __default__List_Z (PreH1 : (0 <= t)) (PreH2 : (t < k_pre)) (PreH3 : (2 <= n_pre)) (PreH4 : (n_pre <= 100)) (PreH5 : (1 <= k_pre)) (PreH6 : (k_pre < INT_MAX)) (PreH7 : ((n_pre * n_pre ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n_pre)) (PreH9 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH10 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH11 : (0 <= one_x)) (PreH12 : (one_x < n_pre)) (PreH13 : (0 <= one_y)) (PreH14 : (one_y < n_pre)) (PreH15 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH16 : (out <> 0)) (PreH17 : (data = out_data)) (PreH18 : (min_neighbor_state_129 rows n_pre x y min )) (PreH19 : (output_prefix_129 k_pre min t output_l )) ,
  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray.seg data 0 t output_l )
  **  (((data + (t * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg data (t + 1 ) k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition minPath_safety_wit_35 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (output_l: (@list Z)) (t: Z) (out: Z) (data: Z) (out_data: Z) (min: Z) (y: Z) (x: Z)  __default__List_Z (PreH1 : ((t % ( 2 ) ) = 0)) (PreH2 : (0 <= t)) (PreH3 : (t < k_pre)) (PreH4 : (2 <= n_pre)) (PreH5 : (n_pre <= 100)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre < INT_MAX)) (PreH8 : ((n_pre * n_pre ) < INT_MAX)) (PreH9 : ((Zlength (rows)) = n_pre)) (PreH10 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH11 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH12 : (0 <= one_x)) (PreH13 : (one_x < n_pre)) (PreH14 : (0 <= one_y)) (PreH15 : (one_y < n_pre)) (PreH16 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH17 : (out <> 0)) (PreH18 : (data = out_data)) (PreH19 : (min_neighbor_state_129 rows n_pre x y min )) (PreH20 : (output_prefix_129 k_pre min t output_l )) ,
  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray.seg data 0 t output_l )
  **  (((data + (t * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg data (t + 1 ) k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minPath_safety_wit_36 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (output_l: (@list Z)) (t: Z) (out: Z) (data: Z) (out_data: Z) (min: Z) (y: Z) (x: Z)  __default__List_Z (PreH1 : ((t % ( 2 ) ) = 0)) (PreH2 : (0 <= t)) (PreH3 : (t < k_pre)) (PreH4 : (2 <= n_pre)) (PreH5 : (n_pre <= 100)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre < INT_MAX)) (PreH8 : ((n_pre * n_pre ) < INT_MAX)) (PreH9 : ((Zlength (rows)) = n_pre)) (PreH10 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH11 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH12 : (0 <= one_x)) (PreH13 : (one_x < n_pre)) (PreH14 : (0 <= one_y)) (PreH15 : (one_y < n_pre)) (PreH16 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH17 : (out <> 0)) (PreH18 : (data = out_data)) (PreH19 : (min_neighbor_state_129 rows n_pre x y min )) (PreH20 : (output_prefix_129 k_pre min t output_l )) ,
  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray.seg data 0 t output_l )
  **  (((data + (t * sizeof(INT) ) )) # Int  |-> 1)
  **  (IntArray.undef_seg data (t + 1 ) k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
|--
  “ ((t + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (t + 1 )) ”
.

Definition minPath_safety_wit_37 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (output_l: (@list Z)) (t: Z) (out: Z) (data: Z) (out_data: Z) (min: Z) (y: Z) (x: Z)  __default__List_Z (PreH1 : ((t % ( 2 ) ) <> 0)) (PreH2 : (0 <= t)) (PreH3 : (t < k_pre)) (PreH4 : (2 <= n_pre)) (PreH5 : (n_pre <= 100)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre < INT_MAX)) (PreH8 : ((n_pre * n_pre ) < INT_MAX)) (PreH9 : ((Zlength (rows)) = n_pre)) (PreH10 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH11 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH12 : (0 <= one_x)) (PreH13 : (one_x < n_pre)) (PreH14 : (0 <= one_y)) (PreH15 : (one_y < n_pre)) (PreH16 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH17 : (out <> 0)) (PreH18 : (data = out_data)) (PreH19 : (min_neighbor_state_129 rows n_pre x y min )) (PreH20 : (output_prefix_129 k_pre min t output_l )) ,
  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "n" ) )) # Int  |-> n_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
  **  ((( &( "grid" ) )) # Ptr  |-> grid_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray.seg data 0 t output_l )
  **  (((data + (t * sizeof(INT) ) )) # Int  |-> min)
  **  (IntArray.undef_seg data (t + 1 ) k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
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
  &&  “ ((n_pre * n_pre ) < INT_MAX) ” 
  &&  “ ((Zlength (rows)) = n_pre) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre)) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ” 
  &&  “ (0 <= one_x) ” 
  &&  “ (one_x < n_pre) ” 
  &&  “ (0 <= one_y) ” 
  &&  “ (one_y < n_pre) ” 
  &&  “ ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (retval_2 = out_data) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 < n_pre) ” 
  &&  “ (find_one_scan_state_129 rows n_pre 0 0 0 0 ) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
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
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (y: Z) (x: Z) (out_data_2: Z) (data: Z) (out: Z) (i: Z)  __default__List_Z (PreH1 : (i < n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (2 <= n_pre)) (PreH5 : (n_pre <= 100)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre < INT_MAX)) (PreH8 : ((n_pre * n_pre ) < INT_MAX)) (PreH9 : ((Zlength (rows)) = n_pre)) (PreH10 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH11 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH12 : (0 <= one_x)) (PreH13 : (one_x < n_pre)) (PreH14 : (0 <= one_y)) (PreH15 : (one_y < n_pre)) (PreH16 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH17 : (out <> 0)) (PreH18 : (data = out_data_2)) (PreH19 : (0 <= x)) (PreH20 : (x < n_pre)) (PreH21 : (0 <= y)) (PreH22 : (y < n_pre)) (PreH23 : (find_one_scan_state_129 rows n_pre i 0 x y )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
|--
  EX (out_data: Z) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= n_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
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
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ (find_one_scan_state_129 rows n_pre i 0 x y ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
.

Definition minPath_entail_wit_3 := 
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (y: Z) (x: Z) (out_data_2: Z) (data: Z) (out: Z) (i: Z) (j: Z)  __default__List_Z (PreH1 : (j < n_pre)) (PreH2 : (0 <= j)) (PreH3 : (j <= n_pre)) (PreH4 : (0 <= i)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= i)) (PreH7 : (i < n_pre)) (PreH8 : (2 <= n_pre)) (PreH9 : (n_pre <= 100)) (PreH10 : (1 <= k_pre)) (PreH11 : (k_pre < INT_MAX)) (PreH12 : ((n_pre * n_pre ) < INT_MAX)) (PreH13 : ((Zlength (rows)) = n_pre)) (PreH14 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH15 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH16 : (0 <= one_x)) (PreH17 : (one_x < n_pre)) (PreH18 : (0 <= one_y)) (PreH19 : (one_y < n_pre)) (PreH20 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH21 : (out <> 0)) (PreH22 : (data = out_data_2)) (PreH23 : (0 <= x)) (PreH24 : (x < n_pre)) (PreH25 : (0 <= y)) (PreH26 : (y < n_pre)) (PreH27 : (find_one_scan_state_129 rows n_pre i j x y )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
|--
  EX (row_ptr: Z)  (cell: Z)  (out_data: Z) ,
  “ (0 <= j) ” 
  &&  “ (j < n_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < n_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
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
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ (find_one_scan_state_129 rows n_pre i j x y ) ” 
  &&  “ ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre) ” 
  &&  “ (cell = (Znth (j) ((Znth (i) (rows) ((@nil Z)))) (0))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntPtrArray2.missing_i grid_pre n_pre i row_ptr rows )
  **  (((grid_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.missing_i row_ptr j 0 n_pre (Znth (i) (rows) ((@nil Z))) )
  **  (((row_ptr + (j * sizeof(INT) ) )) # Int  |-> cell)
  **  (IntArray.undef_full data k_pre )
) \/
(
forall (k_pre: Z) (n_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (y: Z) (x: Z) (out_data_2: Z) (data: Z) (out: Z) (i: Z) (j: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (j < n_pre)) (PreH2 : (0 <= j)) (PreH3 : (j <= n_pre)) (PreH4 : (0 <= i)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= i)) (PreH7 : (i < n_pre)) (PreH8 : (2 <= n_pre)) (PreH9 : (n_pre <= 100)) (PreH10 : (1 <= k_pre)) (PreH11 : (k_pre < INT_MAX)) (PreH12 : ((n_pre * n_pre ) < INT_MAX)) (PreH13 : ((Zlength (rows)) = n_pre)) (PreH14 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH15 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH16 : (0 <= one_x)) (PreH17 : (one_x < n_pre)) (PreH18 : (0 <= one_y)) (PreH19 : (one_y < n_pre)) (PreH20 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH21 : (out <> 0)) (PreH22 : (data = out_data_2)) (PreH23 : (0 <= x)) (PreH24 : (x < n_pre)) (PreH25 : (0 <= y)) (PreH26 : (y < n_pre)) (PreH27 : (find_one_scan_state_129 rows n_pre i j x y )) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (IntArray.undef_full data k_pre )
|--
  “ ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
  &&  (IntArray.missing_i row_ptr_2 j 0 n_pre (Znth (i) (rows) ((@nil Z))) )
  **  (((row_ptr_2 + (j * sizeof(INT) ) )) # Int  |-> (Znth (j) ((Znth (i) (rows) ((@nil Z)))) (0)))
  **  (IntArray.undef_full data k_pre )
).

Definition minPath_entail_wit_3_split_goal_1 := 
forall (k_pre: Z) (n_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (y: Z) (x: Z) (out_data_2: Z) (data: Z) (out: Z) (i: Z) (j: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (j < n_pre)) (PreH2 : (0 <= j)) (PreH3 : (j <= n_pre)) (PreH4 : (0 <= i)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= i)) (PreH7 : (i < n_pre)) (PreH8 : (2 <= n_pre)) (PreH9 : (n_pre <= 100)) (PreH10 : (1 <= k_pre)) (PreH11 : (k_pre < INT_MAX)) (PreH12 : ((n_pre * n_pre ) < INT_MAX)) (PreH13 : ((Zlength (rows)) = n_pre)) (PreH14 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH15 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH16 : (0 <= one_x)) (PreH17 : (one_x < n_pre)) (PreH18 : (0 <= one_y)) (PreH19 : (one_y < n_pre)) (PreH20 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH21 : (out <> 0)) (PreH22 : (data = out_data_2)) (PreH23 : (0 <= x)) (PreH24 : (x < n_pre)) (PreH25 : (0 <= y)) (PreH26 : (y < n_pre)) (PreH27 : (find_one_scan_state_129 rows n_pre i j x y )) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (IntArray.undef_full data k_pre )
|--
  “ ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre) ”
.

Definition minPath_entail_wit_3_split_goal_2 := 
forall (k_pre: Z) (n_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (y: Z) (x: Z) (out_data_2: Z) (data: Z) (out: Z) (i: Z) (j: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (j < n_pre)) (PreH2 : (0 <= j)) (PreH3 : (j <= n_pre)) (PreH4 : (0 <= i)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= i)) (PreH7 : (i < n_pre)) (PreH8 : (2 <= n_pre)) (PreH9 : (n_pre <= 100)) (PreH10 : (1 <= k_pre)) (PreH11 : (k_pre < INT_MAX)) (PreH12 : ((n_pre * n_pre ) < INT_MAX)) (PreH13 : ((Zlength (rows)) = n_pre)) (PreH14 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH15 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH16 : (0 <= one_x)) (PreH17 : (one_x < n_pre)) (PreH18 : (0 <= one_y)) (PreH19 : (one_y < n_pre)) (PreH20 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH21 : (out <> 0)) (PreH22 : (data = out_data_2)) (PreH23 : (0 <= x)) (PreH24 : (x < n_pre)) (PreH25 : (0 <= y)) (PreH26 : (y < n_pre)) (PreH27 : (find_one_scan_state_129 rows n_pre i j x y )) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (IntArray.undef_full data k_pre )
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
.

Definition minPath_entail_wit_3_split_goal_spatial := 
forall (k_pre: Z) (n_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (y: Z) (x: Z) (out_data_2: Z) (data: Z) (out: Z) (i: Z) (j: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (j < n_pre)) (PreH2 : (0 <= j)) (PreH3 : (j <= n_pre)) (PreH4 : (0 <= i)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= i)) (PreH7 : (i < n_pre)) (PreH8 : (2 <= n_pre)) (PreH9 : (n_pre <= 100)) (PreH10 : (1 <= k_pre)) (PreH11 : (k_pre < INT_MAX)) (PreH12 : ((n_pre * n_pre ) < INT_MAX)) (PreH13 : ((Zlength (rows)) = n_pre)) (PreH14 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH15 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH16 : (0 <= one_x)) (PreH17 : (one_x < n_pre)) (PreH18 : (0 <= one_y)) (PreH19 : (one_y < n_pre)) (PreH20 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH21 : (out <> 0)) (PreH22 : (data = out_data_2)) (PreH23 : (0 <= x)) (PreH24 : (x < n_pre)) (PreH25 : (0 <= y)) (PreH26 : (y < n_pre)) (PreH27 : (find_one_scan_state_129 rows n_pre i j x y )) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth i rows __default__List_Z))) (Znth i rows __default__List_Z) )
  **  (IntArray.undef_full data k_pre )
|--
  (IntArray.missing_i row_ptr_2 j 0 n_pre (Znth (i) (rows) ((@nil Z))) )
  **  (((row_ptr_2 + (j * sizeof(INT) ) )) # Int  |-> (Znth (j) ((Znth (i) (rows) ((@nil Z)))) (0)))
  **  (IntArray.undef_full data k_pre )
.

Definition minPath_entail_wit_4_1 := 
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (row_ptr: Z) (cell: Z) (j: Z) (i: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (cell <> 1)) (PreH2 : (0 <= j)) (PreH3 : (j < n_pre)) (PreH4 : (0 <= j)) (PreH5 : (j < n_pre)) (PreH6 : (0 <= i)) (PreH7 : (i < n_pre)) (PreH8 : (0 <= i)) (PreH9 : (i < n_pre)) (PreH10 : (2 <= n_pre)) (PreH11 : (n_pre <= 100)) (PreH12 : (1 <= k_pre)) (PreH13 : (k_pre < INT_MAX)) (PreH14 : ((n_pre * n_pre ) < INT_MAX)) (PreH15 : ((Zlength (rows)) = n_pre)) (PreH16 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH17 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH18 : (0 <= one_x)) (PreH19 : (one_x < n_pre)) (PreH20 : (0 <= one_y)) (PreH21 : (one_y < n_pre)) (PreH22 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH23 : (out <> 0)) (PreH24 : (data = out_data_2)) (PreH25 : (0 <= x)) (PreH26 : (x < n_pre)) (PreH27 : (0 <= y)) (PreH28 : (y < n_pre)) (PreH29 : (find_one_scan_state_129 rows n_pre i j x y )) (PreH30 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre)) (PreH31 : (cell = (Znth (j) ((Znth (i) (rows) ((@nil Z)))) (0)))) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntPtrArray2.missing_i grid_pre n_pre i row_ptr rows )
  **  (((grid_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.missing_i row_ptr j 0 n_pre (Znth (i) (rows) ((@nil Z))) )
  **  (((row_ptr + (j * sizeof(INT) ) )) # Int  |-> cell)
  **  (IntArray.undef_full data k_pre )
|--
  EX (out_data: Z) ,
  “ (0 <= j) ” 
  &&  “ (j < n_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < n_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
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
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ (find_one_scan_state_129 rows n_pre i (j + 1 ) x y ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
) \/
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (row_ptr: Z) (cell: Z) (j: Z) (i: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (cell <= INT_MAX)) (PreH2 : (cell >= INT_MIN)) (PreH3 : (cell <> 1)) (PreH4 : (0 <= j)) (PreH5 : (j < n_pre)) (PreH6 : (0 <= j)) (PreH7 : (j < n_pre)) (PreH8 : (0 <= i)) (PreH9 : (i < n_pre)) (PreH10 : (0 <= i)) (PreH11 : (i < n_pre)) (PreH12 : (2 <= n_pre)) (PreH13 : (n_pre <= 100)) (PreH14 : (1 <= k_pre)) (PreH15 : (k_pre < INT_MAX)) (PreH16 : ((n_pre * n_pre ) < INT_MAX)) (PreH17 : ((Zlength (rows)) = n_pre)) (PreH18 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH19 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH20 : (0 <= one_x)) (PreH21 : (one_x < n_pre)) (PreH22 : (0 <= one_y)) (PreH23 : (one_y < n_pre)) (PreH24 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH25 : (out <> 0)) (PreH26 : (data = out_data_2)) (PreH27 : (0 <= x)) (PreH28 : (x < n_pre)) (PreH29 : (0 <= y)) (PreH30 : (y < n_pre)) (PreH31 : (find_one_scan_state_129 rows n_pre i j x y )) (PreH32 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre)) (PreH33 : (cell = (Znth (j) ((Znth (i) (rows) ((@nil Z)))) (0)))) ,
  (IntPtrArray2.missing_i grid_pre n_pre i row_ptr rows )
  **  (((grid_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.missing_i row_ptr j 0 n_pre (Znth (i) (rows) ((@nil Z))) )
  **  (((row_ptr + (j * sizeof(INT) ) )) # Int  |-> cell)
  **  (IntArray.undef_full data k_pre )
|--
  “ (find_one_scan_state_129 rows n_pre i (j + 1 ) x y ) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
  &&  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
).

Definition minPath_entail_wit_4_1_split_goal_1 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (row_ptr: Z) (cell: Z) (j: Z) (i: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (cell <= INT_MAX)) (PreH2 : (cell >= INT_MIN)) (PreH3 : (cell <> 1)) (PreH4 : (0 <= j)) (PreH5 : (j < n_pre)) (PreH6 : (0 <= j)) (PreH7 : (j < n_pre)) (PreH8 : (0 <= i)) (PreH9 : (i < n_pre)) (PreH10 : (0 <= i)) (PreH11 : (i < n_pre)) (PreH12 : (2 <= n_pre)) (PreH13 : (n_pre <= 100)) (PreH14 : (1 <= k_pre)) (PreH15 : (k_pre < INT_MAX)) (PreH16 : ((n_pre * n_pre ) < INT_MAX)) (PreH17 : ((Zlength (rows)) = n_pre)) (PreH18 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH19 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH20 : (0 <= one_x)) (PreH21 : (one_x < n_pre)) (PreH22 : (0 <= one_y)) (PreH23 : (one_y < n_pre)) (PreH24 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH25 : (out <> 0)) (PreH26 : (data = out_data_2)) (PreH27 : (0 <= x)) (PreH28 : (x < n_pre)) (PreH29 : (0 <= y)) (PreH30 : (y < n_pre)) (PreH31 : (find_one_scan_state_129 rows n_pre i j x y )) (PreH32 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre)) (PreH33 : (cell = (Znth (j) ((Znth (i) (rows) ((@nil Z)))) (0)))) ,
  (IntPtrArray2.missing_i grid_pre n_pre i row_ptr rows )
  **  (((grid_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.missing_i row_ptr j 0 n_pre (Znth (i) (rows) ((@nil Z))) )
  **  (((row_ptr + (j * sizeof(INT) ) )) # Int  |-> cell)
  **  (IntArray.undef_full data k_pre )
|--
  “ (find_one_scan_state_129 rows n_pre i (j + 1 ) x y ) ”
.

Definition minPath_entail_wit_4_1_split_goal_2 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (row_ptr: Z) (cell: Z) (j: Z) (i: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (cell <= INT_MAX)) (PreH2 : (cell >= INT_MIN)) (PreH3 : (cell <> 1)) (PreH4 : (0 <= j)) (PreH5 : (j < n_pre)) (PreH6 : (0 <= j)) (PreH7 : (j < n_pre)) (PreH8 : (0 <= i)) (PreH9 : (i < n_pre)) (PreH10 : (0 <= i)) (PreH11 : (i < n_pre)) (PreH12 : (2 <= n_pre)) (PreH13 : (n_pre <= 100)) (PreH14 : (1 <= k_pre)) (PreH15 : (k_pre < INT_MAX)) (PreH16 : ((n_pre * n_pre ) < INT_MAX)) (PreH17 : ((Zlength (rows)) = n_pre)) (PreH18 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH19 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH20 : (0 <= one_x)) (PreH21 : (one_x < n_pre)) (PreH22 : (0 <= one_y)) (PreH23 : (one_y < n_pre)) (PreH24 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH25 : (out <> 0)) (PreH26 : (data = out_data_2)) (PreH27 : (0 <= x)) (PreH28 : (x < n_pre)) (PreH29 : (0 <= y)) (PreH30 : (y < n_pre)) (PreH31 : (find_one_scan_state_129 rows n_pre i j x y )) (PreH32 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre)) (PreH33 : (cell = (Znth (j) ((Znth (i) (rows) ((@nil Z)))) (0)))) ,
  (IntPtrArray2.missing_i grid_pre n_pre i row_ptr rows )
  **  (((grid_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.missing_i row_ptr j 0 n_pre (Znth (i) (rows) ((@nil Z))) )
  **  (((row_ptr + (j * sizeof(INT) ) )) # Int  |-> cell)
  **  (IntArray.undef_full data k_pre )
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
.

Definition minPath_entail_wit_4_1_split_goal_spatial := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (row_ptr: Z) (cell: Z) (j: Z) (i: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (cell <= INT_MAX)) (PreH2 : (cell >= INT_MIN)) (PreH3 : (cell <> 1)) (PreH4 : (0 <= j)) (PreH5 : (j < n_pre)) (PreH6 : (0 <= j)) (PreH7 : (j < n_pre)) (PreH8 : (0 <= i)) (PreH9 : (i < n_pre)) (PreH10 : (0 <= i)) (PreH11 : (i < n_pre)) (PreH12 : (2 <= n_pre)) (PreH13 : (n_pre <= 100)) (PreH14 : (1 <= k_pre)) (PreH15 : (k_pre < INT_MAX)) (PreH16 : ((n_pre * n_pre ) < INT_MAX)) (PreH17 : ((Zlength (rows)) = n_pre)) (PreH18 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH19 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH20 : (0 <= one_x)) (PreH21 : (one_x < n_pre)) (PreH22 : (0 <= one_y)) (PreH23 : (one_y < n_pre)) (PreH24 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH25 : (out <> 0)) (PreH26 : (data = out_data_2)) (PreH27 : (0 <= x)) (PreH28 : (x < n_pre)) (PreH29 : (0 <= y)) (PreH30 : (y < n_pre)) (PreH31 : (find_one_scan_state_129 rows n_pre i j x y )) (PreH32 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre)) (PreH33 : (cell = (Znth (j) ((Znth (i) (rows) ((@nil Z)))) (0)))) ,
  (IntPtrArray2.missing_i grid_pre n_pre i row_ptr rows )
  **  (((grid_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.missing_i row_ptr j 0 n_pre (Znth (i) (rows) ((@nil Z))) )
  **  (((row_ptr + (j * sizeof(INT) ) )) # Int  |-> cell)
  **  (IntArray.undef_full data k_pre )
|--
  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
.

Definition minPath_entail_wit_4_2 := 
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (row_ptr: Z) (cell: Z) (j: Z) (i: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (cell = 1)) (PreH2 : (0 <= j)) (PreH3 : (j < n_pre)) (PreH4 : (0 <= j)) (PreH5 : (j < n_pre)) (PreH6 : (0 <= i)) (PreH7 : (i < n_pre)) (PreH8 : (0 <= i)) (PreH9 : (i < n_pre)) (PreH10 : (2 <= n_pre)) (PreH11 : (n_pre <= 100)) (PreH12 : (1 <= k_pre)) (PreH13 : (k_pre < INT_MAX)) (PreH14 : ((n_pre * n_pre ) < INT_MAX)) (PreH15 : ((Zlength (rows)) = n_pre)) (PreH16 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH17 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH18 : (0 <= one_x)) (PreH19 : (one_x < n_pre)) (PreH20 : (0 <= one_y)) (PreH21 : (one_y < n_pre)) (PreH22 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH23 : (out <> 0)) (PreH24 : (data = out_data_2)) (PreH25 : (0 <= x)) (PreH26 : (x < n_pre)) (PreH27 : (0 <= y)) (PreH28 : (y < n_pre)) (PreH29 : (find_one_scan_state_129 rows n_pre i j x y )) (PreH30 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre)) (PreH31 : (cell = (Znth (j) ((Znth (i) (rows) ((@nil Z)))) (0)))) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntPtrArray2.missing_i grid_pre n_pre i row_ptr rows )
  **  (((grid_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.missing_i row_ptr j 0 n_pre (Znth (i) (rows) ((@nil Z))) )
  **  (((row_ptr + (j * sizeof(INT) ) )) # Int  |-> cell)
  **  (IntArray.undef_full data k_pre )
|--
  EX (out_data: Z) ,
  “ (0 <= j) ” 
  &&  “ (j < n_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < n_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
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
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j < n_pre) ” 
  &&  “ (find_one_scan_state_129 rows n_pre i (j + 1 ) i j ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
) \/
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (row_ptr: Z) (cell: Z) (j: Z) (i: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (cell <= INT_MAX)) (PreH2 : (cell >= INT_MIN)) (PreH3 : (cell = 1)) (PreH4 : (0 <= j)) (PreH5 : (j < n_pre)) (PreH6 : (0 <= j)) (PreH7 : (j < n_pre)) (PreH8 : (0 <= i)) (PreH9 : (i < n_pre)) (PreH10 : (0 <= i)) (PreH11 : (i < n_pre)) (PreH12 : (2 <= n_pre)) (PreH13 : (n_pre <= 100)) (PreH14 : (1 <= k_pre)) (PreH15 : (k_pre < INT_MAX)) (PreH16 : ((n_pre * n_pre ) < INT_MAX)) (PreH17 : ((Zlength (rows)) = n_pre)) (PreH18 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH19 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH20 : (0 <= one_x)) (PreH21 : (one_x < n_pre)) (PreH22 : (0 <= one_y)) (PreH23 : (one_y < n_pre)) (PreH24 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH25 : (out <> 0)) (PreH26 : (data = out_data_2)) (PreH27 : (0 <= x)) (PreH28 : (x < n_pre)) (PreH29 : (0 <= y)) (PreH30 : (y < n_pre)) (PreH31 : (find_one_scan_state_129 rows n_pre i j x y )) (PreH32 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre)) (PreH33 : (cell = (Znth (j) ((Znth (i) (rows) ((@nil Z)))) (0)))) ,
  (IntPtrArray2.missing_i grid_pre n_pre i row_ptr rows )
  **  (((grid_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.missing_i row_ptr j 0 n_pre (Znth (i) (rows) ((@nil Z))) )
  **  (((row_ptr + (j * sizeof(INT) ) )) # Int  |-> cell)
  **  (IntArray.undef_full data k_pre )
|--
  “ (find_one_scan_state_129 rows n_pre i (j + 1 ) i j ) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
  &&  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
).

Definition minPath_entail_wit_4_2_split_goal_1 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (row_ptr: Z) (cell: Z) (j: Z) (i: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (cell <= INT_MAX)) (PreH2 : (cell >= INT_MIN)) (PreH3 : (cell = 1)) (PreH4 : (0 <= j)) (PreH5 : (j < n_pre)) (PreH6 : (0 <= j)) (PreH7 : (j < n_pre)) (PreH8 : (0 <= i)) (PreH9 : (i < n_pre)) (PreH10 : (0 <= i)) (PreH11 : (i < n_pre)) (PreH12 : (2 <= n_pre)) (PreH13 : (n_pre <= 100)) (PreH14 : (1 <= k_pre)) (PreH15 : (k_pre < INT_MAX)) (PreH16 : ((n_pre * n_pre ) < INT_MAX)) (PreH17 : ((Zlength (rows)) = n_pre)) (PreH18 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH19 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH20 : (0 <= one_x)) (PreH21 : (one_x < n_pre)) (PreH22 : (0 <= one_y)) (PreH23 : (one_y < n_pre)) (PreH24 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH25 : (out <> 0)) (PreH26 : (data = out_data_2)) (PreH27 : (0 <= x)) (PreH28 : (x < n_pre)) (PreH29 : (0 <= y)) (PreH30 : (y < n_pre)) (PreH31 : (find_one_scan_state_129 rows n_pre i j x y )) (PreH32 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre)) (PreH33 : (cell = (Znth (j) ((Znth (i) (rows) ((@nil Z)))) (0)))) ,
  (IntPtrArray2.missing_i grid_pre n_pre i row_ptr rows )
  **  (((grid_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.missing_i row_ptr j 0 n_pre (Znth (i) (rows) ((@nil Z))) )
  **  (((row_ptr + (j * sizeof(INT) ) )) # Int  |-> cell)
  **  (IntArray.undef_full data k_pre )
|--
  “ (find_one_scan_state_129 rows n_pre i (j + 1 ) i j ) ”
.

Definition minPath_entail_wit_4_2_split_goal_2 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (row_ptr: Z) (cell: Z) (j: Z) (i: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (cell <= INT_MAX)) (PreH2 : (cell >= INT_MIN)) (PreH3 : (cell = 1)) (PreH4 : (0 <= j)) (PreH5 : (j < n_pre)) (PreH6 : (0 <= j)) (PreH7 : (j < n_pre)) (PreH8 : (0 <= i)) (PreH9 : (i < n_pre)) (PreH10 : (0 <= i)) (PreH11 : (i < n_pre)) (PreH12 : (2 <= n_pre)) (PreH13 : (n_pre <= 100)) (PreH14 : (1 <= k_pre)) (PreH15 : (k_pre < INT_MAX)) (PreH16 : ((n_pre * n_pre ) < INT_MAX)) (PreH17 : ((Zlength (rows)) = n_pre)) (PreH18 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH19 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH20 : (0 <= one_x)) (PreH21 : (one_x < n_pre)) (PreH22 : (0 <= one_y)) (PreH23 : (one_y < n_pre)) (PreH24 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH25 : (out <> 0)) (PreH26 : (data = out_data_2)) (PreH27 : (0 <= x)) (PreH28 : (x < n_pre)) (PreH29 : (0 <= y)) (PreH30 : (y < n_pre)) (PreH31 : (find_one_scan_state_129 rows n_pre i j x y )) (PreH32 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre)) (PreH33 : (cell = (Znth (j) ((Znth (i) (rows) ((@nil Z)))) (0)))) ,
  (IntPtrArray2.missing_i grid_pre n_pre i row_ptr rows )
  **  (((grid_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.missing_i row_ptr j 0 n_pre (Znth (i) (rows) ((@nil Z))) )
  **  (((row_ptr + (j * sizeof(INT) ) )) # Int  |-> cell)
  **  (IntArray.undef_full data k_pre )
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
.

Definition minPath_entail_wit_4_2_split_goal_spatial := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (row_ptr: Z) (cell: Z) (j: Z) (i: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (cell <= INT_MAX)) (PreH2 : (cell >= INT_MIN)) (PreH3 : (cell = 1)) (PreH4 : (0 <= j)) (PreH5 : (j < n_pre)) (PreH6 : (0 <= j)) (PreH7 : (j < n_pre)) (PreH8 : (0 <= i)) (PreH9 : (i < n_pre)) (PreH10 : (0 <= i)) (PreH11 : (i < n_pre)) (PreH12 : (2 <= n_pre)) (PreH13 : (n_pre <= 100)) (PreH14 : (1 <= k_pre)) (PreH15 : (k_pre < INT_MAX)) (PreH16 : ((n_pre * n_pre ) < INT_MAX)) (PreH17 : ((Zlength (rows)) = n_pre)) (PreH18 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH19 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH20 : (0 <= one_x)) (PreH21 : (one_x < n_pre)) (PreH22 : (0 <= one_y)) (PreH23 : (one_y < n_pre)) (PreH24 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH25 : (out <> 0)) (PreH26 : (data = out_data_2)) (PreH27 : (0 <= x)) (PreH28 : (x < n_pre)) (PreH29 : (0 <= y)) (PreH30 : (y < n_pre)) (PreH31 : (find_one_scan_state_129 rows n_pre i j x y )) (PreH32 : ((Zlength ((Znth (i) (rows) ((@nil Z))))) = n_pre)) (PreH33 : (cell = (Znth (j) ((Znth (i) (rows) ((@nil Z)))) (0)))) ,
  (IntPtrArray2.missing_i grid_pre n_pre i row_ptr rows )
  **  (((grid_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.missing_i row_ptr j 0 n_pre (Znth (i) (rows) ((@nil Z))) )
  **  (((row_ptr + (j * sizeof(INT) ) )) # Int  |-> cell)
  **  (IntArray.undef_full data k_pre )
|--
  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
.

Definition minPath_entail_wit_5 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (j: Z) (i: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (0 <= j)) (PreH2 : (j < n_pre)) (PreH3 : (0 <= j)) (PreH4 : (j < n_pre)) (PreH5 : (0 <= i)) (PreH6 : (i < n_pre)) (PreH7 : (0 <= i)) (PreH8 : (i < n_pre)) (PreH9 : (2 <= n_pre)) (PreH10 : (n_pre <= 100)) (PreH11 : (1 <= k_pre)) (PreH12 : (k_pre < INT_MAX)) (PreH13 : ((n_pre * n_pre ) < INT_MAX)) (PreH14 : ((Zlength (rows)) = n_pre)) (PreH15 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH16 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH17 : (0 <= one_x)) (PreH18 : (one_x < n_pre)) (PreH19 : (0 <= one_y)) (PreH20 : (one_y < n_pre)) (PreH21 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH22 : (out <> 0)) (PreH23 : (data = out_data_2)) (PreH24 : (0 <= x)) (PreH25 : (x < n_pre)) (PreH26 : (0 <= y)) (PreH27 : (y < n_pre)) (PreH28 : (find_one_scan_state_129 rows n_pre i (j + 1 ) x y )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
|--
  EX (out_data: Z) ,
  “ (0 <= (j + 1 )) ” 
  &&  “ ((j + 1 ) <= n_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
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
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ (find_one_scan_state_129 rows n_pre i (j + 1 ) x y ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
.

Definition minPath_entail_wit_6 := 
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (y: Z) (x: Z) (out_data_2: Z) (data: Z) (out: Z) (i: Z) (j: Z)  __default__List_Z (PreH1 : (j >= n_pre)) (PreH2 : (0 <= j)) (PreH3 : (j <= n_pre)) (PreH4 : (0 <= i)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= i)) (PreH7 : (i < n_pre)) (PreH8 : (2 <= n_pre)) (PreH9 : (n_pre <= 100)) (PreH10 : (1 <= k_pre)) (PreH11 : (k_pre < INT_MAX)) (PreH12 : ((n_pre * n_pre ) < INT_MAX)) (PreH13 : ((Zlength (rows)) = n_pre)) (PreH14 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH15 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH16 : (0 <= one_x)) (PreH17 : (one_x < n_pre)) (PreH18 : (0 <= one_y)) (PreH19 : (one_y < n_pre)) (PreH20 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH21 : (out <> 0)) (PreH22 : (data = out_data_2)) (PreH23 : (0 <= x)) (PreH24 : (x < n_pre)) (PreH25 : (0 <= y)) (PreH26 : (y < n_pre)) (PreH27 : (find_one_scan_state_129 rows n_pre i j x y )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
|--
  EX (out_data: Z) ,
  “ (0 <= i) ” 
  &&  “ (i < n_pre) ” 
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
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ (find_one_scan_state_129 rows n_pre (i + 1 ) 0 x y ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
) \/
(
forall (k_pre: Z) (n_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (y: Z) (x: Z) (out_data_2: Z) (data: Z) (out: Z) (i: Z) (j: Z)  __default__List_Z (PreH1 : (j >= n_pre)) (PreH2 : (0 <= j)) (PreH3 : (j <= n_pre)) (PreH4 : (0 <= i)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= i)) (PreH7 : (i < n_pre)) (PreH8 : (2 <= n_pre)) (PreH9 : (n_pre <= 100)) (PreH10 : (1 <= k_pre)) (PreH11 : (k_pre < INT_MAX)) (PreH12 : ((n_pre * n_pre ) < INT_MAX)) (PreH13 : ((Zlength (rows)) = n_pre)) (PreH14 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH15 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH16 : (0 <= one_x)) (PreH17 : (one_x < n_pre)) (PreH18 : (0 <= one_y)) (PreH19 : (one_y < n_pre)) (PreH20 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH21 : (out <> 0)) (PreH22 : (data = out_data_2)) (PreH23 : (0 <= x)) (PreH24 : (x < n_pre)) (PreH25 : (0 <= y)) (PreH26 : (y < n_pre)) (PreH27 : (find_one_scan_state_129 rows n_pre i j x y )) ,
  (IntArray.undef_full data k_pre )
|--
  “ (find_one_scan_state_129 rows n_pre (i + 1 ) 0 x y ) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
  &&  (IntArray.undef_full data k_pre )
).

Definition minPath_entail_wit_6_split_goal_1 := 
forall (k_pre: Z) (n_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (y: Z) (x: Z) (out_data_2: Z) (data: Z) (out: Z) (i: Z) (j: Z)  __default__List_Z (PreH1 : (j >= n_pre)) (PreH2 : (0 <= j)) (PreH3 : (j <= n_pre)) (PreH4 : (0 <= i)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= i)) (PreH7 : (i < n_pre)) (PreH8 : (2 <= n_pre)) (PreH9 : (n_pre <= 100)) (PreH10 : (1 <= k_pre)) (PreH11 : (k_pre < INT_MAX)) (PreH12 : ((n_pre * n_pre ) < INT_MAX)) (PreH13 : ((Zlength (rows)) = n_pre)) (PreH14 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH15 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH16 : (0 <= one_x)) (PreH17 : (one_x < n_pre)) (PreH18 : (0 <= one_y)) (PreH19 : (one_y < n_pre)) (PreH20 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH21 : (out <> 0)) (PreH22 : (data = out_data_2)) (PreH23 : (0 <= x)) (PreH24 : (x < n_pre)) (PreH25 : (0 <= y)) (PreH26 : (y < n_pre)) (PreH27 : (find_one_scan_state_129 rows n_pre i j x y )) ,
  (IntArray.undef_full data k_pre )
|--
  “ (find_one_scan_state_129 rows n_pre (i + 1 ) 0 x y ) ”
.

Definition minPath_entail_wit_6_split_goal_2 := 
forall (k_pre: Z) (n_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (y: Z) (x: Z) (out_data_2: Z) (data: Z) (out: Z) (i: Z) (j: Z)  __default__List_Z (PreH1 : (j >= n_pre)) (PreH2 : (0 <= j)) (PreH3 : (j <= n_pre)) (PreH4 : (0 <= i)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= i)) (PreH7 : (i < n_pre)) (PreH8 : (2 <= n_pre)) (PreH9 : (n_pre <= 100)) (PreH10 : (1 <= k_pre)) (PreH11 : (k_pre < INT_MAX)) (PreH12 : ((n_pre * n_pre ) < INT_MAX)) (PreH13 : ((Zlength (rows)) = n_pre)) (PreH14 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH15 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH16 : (0 <= one_x)) (PreH17 : (one_x < n_pre)) (PreH18 : (0 <= one_y)) (PreH19 : (one_y < n_pre)) (PreH20 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH21 : (out <> 0)) (PreH22 : (data = out_data_2)) (PreH23 : (0 <= x)) (PreH24 : (x < n_pre)) (PreH25 : (0 <= y)) (PreH26 : (y < n_pre)) (PreH27 : (find_one_scan_state_129 rows n_pre i j x y )) ,
  (IntArray.undef_full data k_pre )
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
.

Definition minPath_entail_wit_6_split_goal_spatial := 
forall (k_pre: Z) (n_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (y: Z) (x: Z) (out_data_2: Z) (data: Z) (out: Z) (i: Z) (j: Z)  __default__List_Z (PreH1 : (j >= n_pre)) (PreH2 : (0 <= j)) (PreH3 : (j <= n_pre)) (PreH4 : (0 <= i)) (PreH5 : (i < n_pre)) (PreH6 : (0 <= i)) (PreH7 : (i < n_pre)) (PreH8 : (2 <= n_pre)) (PreH9 : (n_pre <= 100)) (PreH10 : (1 <= k_pre)) (PreH11 : (k_pre < INT_MAX)) (PreH12 : ((n_pre * n_pre ) < INT_MAX)) (PreH13 : ((Zlength (rows)) = n_pre)) (PreH14 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH15 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH16 : (0 <= one_x)) (PreH17 : (one_x < n_pre)) (PreH18 : (0 <= one_y)) (PreH19 : (one_y < n_pre)) (PreH20 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH21 : (out <> 0)) (PreH22 : (data = out_data_2)) (PreH23 : (0 <= x)) (PreH24 : (x < n_pre)) (PreH25 : (0 <= y)) (PreH26 : (y < n_pre)) (PreH27 : (find_one_scan_state_129 rows n_pre i j x y )) ,
  (IntArray.undef_full data k_pre )
|--
  (IntArray.undef_full data k_pre )
.

Definition minPath_entail_wit_7 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (i: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z)  __default__List_Z (PreH1 : (0 <= i)) (PreH2 : (i < n_pre)) (PreH3 : (2 <= n_pre)) (PreH4 : (n_pre <= 100)) (PreH5 : (1 <= k_pre)) (PreH6 : (k_pre < INT_MAX)) (PreH7 : ((n_pre * n_pre ) < INT_MAX)) (PreH8 : ((Zlength (rows)) = n_pre)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH11 : (0 <= one_x)) (PreH12 : (one_x < n_pre)) (PreH13 : (0 <= one_y)) (PreH14 : (one_y < n_pre)) (PreH15 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH16 : (out <> 0)) (PreH17 : (data = out_data_2)) (PreH18 : (0 <= x)) (PreH19 : (x < n_pre)) (PreH20 : (0 <= y)) (PreH21 : (y < n_pre)) (PreH22 : (find_one_scan_state_129 rows n_pre (i + 1 ) 0 x y )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
|--
  EX (out_data: Z) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= n_pre) ” 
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
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ (find_one_scan_state_129 rows n_pre (i + 1 ) 0 x y ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
.

Definition minPath_entail_wit_8 := 
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (y: Z) (x: Z) (out_data_2: Z) (data: Z) (out: Z) (i: Z)  __default__List_Z (PreH1 : (i >= n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (2 <= n_pre)) (PreH5 : (n_pre <= 100)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre < INT_MAX)) (PreH8 : ((n_pre * n_pre ) < INT_MAX)) (PreH9 : ((Zlength (rows)) = n_pre)) (PreH10 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH11 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH12 : (0 <= one_x)) (PreH13 : (one_x < n_pre)) (PreH14 : (0 <= one_y)) (PreH15 : (one_y < n_pre)) (PreH16 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH17 : (out <> 0)) (PreH18 : (data = out_data_2)) (PreH19 : (0 <= x)) (PreH20 : (x < n_pre)) (PreH21 : (0 <= y)) (PreH22 : (y < n_pre)) (PreH23 : (find_one_scan_state_129 rows n_pre i 0 x y )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
|--
  EX (out_data: Z) ,
  “ (2 <= n_pre) ” 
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
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (find_one_state_129 rows n_pre n_pre 0 x y ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
) \/
(
forall (k_pre: Z) (n_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (y: Z) (x: Z) (out_data_2: Z) (data: Z) (out: Z) (i: Z)  __default__List_Z (PreH1 : (i >= n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (2 <= n_pre)) (PreH5 : (n_pre <= 100)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre < INT_MAX)) (PreH8 : ((n_pre * n_pre ) < INT_MAX)) (PreH9 : ((Zlength (rows)) = n_pre)) (PreH10 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH11 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH12 : (0 <= one_x)) (PreH13 : (one_x < n_pre)) (PreH14 : (0 <= one_y)) (PreH15 : (one_y < n_pre)) (PreH16 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH17 : (out <> 0)) (PreH18 : (data = out_data_2)) (PreH19 : (0 <= x)) (PreH20 : (x < n_pre)) (PreH21 : (0 <= y)) (PreH22 : (y < n_pre)) (PreH23 : (find_one_scan_state_129 rows n_pre i 0 x y )) ,
  (IntArray.undef_full data k_pre )
|--
  “ (find_one_state_129 rows n_pre n_pre 0 x y ) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
  &&  (IntArray.undef_full data k_pre )
).

Definition minPath_entail_wit_8_split_goal_1 := 
forall (k_pre: Z) (n_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (y: Z) (x: Z) (out_data_2: Z) (data: Z) (out: Z) (i: Z)  __default__List_Z (PreH1 : (i >= n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (2 <= n_pre)) (PreH5 : (n_pre <= 100)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre < INT_MAX)) (PreH8 : ((n_pre * n_pre ) < INT_MAX)) (PreH9 : ((Zlength (rows)) = n_pre)) (PreH10 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH11 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH12 : (0 <= one_x)) (PreH13 : (one_x < n_pre)) (PreH14 : (0 <= one_y)) (PreH15 : (one_y < n_pre)) (PreH16 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH17 : (out <> 0)) (PreH18 : (data = out_data_2)) (PreH19 : (0 <= x)) (PreH20 : (x < n_pre)) (PreH21 : (0 <= y)) (PreH22 : (y < n_pre)) (PreH23 : (find_one_scan_state_129 rows n_pre i 0 x y )) ,
  (IntArray.undef_full data k_pre )
|--
  “ (find_one_state_129 rows n_pre n_pre 0 x y ) ”
.

Definition minPath_entail_wit_8_split_goal_2 := 
forall (k_pre: Z) (n_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (y: Z) (x: Z) (out_data_2: Z) (data: Z) (out: Z) (i: Z)  __default__List_Z (PreH1 : (i >= n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (2 <= n_pre)) (PreH5 : (n_pre <= 100)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre < INT_MAX)) (PreH8 : ((n_pre * n_pre ) < INT_MAX)) (PreH9 : ((Zlength (rows)) = n_pre)) (PreH10 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH11 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH12 : (0 <= one_x)) (PreH13 : (one_x < n_pre)) (PreH14 : (0 <= one_y)) (PreH15 : (one_y < n_pre)) (PreH16 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH17 : (out <> 0)) (PreH18 : (data = out_data_2)) (PreH19 : (0 <= x)) (PreH20 : (x < n_pre)) (PreH21 : (0 <= y)) (PreH22 : (y < n_pre)) (PreH23 : (find_one_scan_state_129 rows n_pre i 0 x y )) ,
  (IntArray.undef_full data k_pre )
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
.

Definition minPath_entail_wit_8_split_goal_spatial := 
forall (k_pre: Z) (n_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (y: Z) (x: Z) (out_data_2: Z) (data: Z) (out: Z) (i: Z)  __default__List_Z (PreH1 : (i >= n_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= n_pre)) (PreH4 : (2 <= n_pre)) (PreH5 : (n_pre <= 100)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre < INT_MAX)) (PreH8 : ((n_pre * n_pre ) < INT_MAX)) (PreH9 : ((Zlength (rows)) = n_pre)) (PreH10 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH11 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH12 : (0 <= one_x)) (PreH13 : (one_x < n_pre)) (PreH14 : (0 <= one_y)) (PreH15 : (one_y < n_pre)) (PreH16 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH17 : (out <> 0)) (PreH18 : (data = out_data_2)) (PreH19 : (0 <= x)) (PreH20 : (x < n_pre)) (PreH21 : (0 <= y)) (PreH22 : (y < n_pre)) (PreH23 : (find_one_scan_state_129 rows n_pre i 0 x y )) ,
  (IntArray.undef_full data k_pre )
|--
  (IntArray.undef_full data k_pre )
.

Definition minPath_entail_wit_9 := 
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (out: Z) (data: Z) (out_data_2: Z) (y: Z) (x: Z)  __default__List_Z (PreH1 : (2 <= n_pre)) (PreH2 : (n_pre <= 100)) (PreH3 : (1 <= k_pre)) (PreH4 : (k_pre < INT_MAX)) (PreH5 : ((n_pre * n_pre ) < INT_MAX)) (PreH6 : ((Zlength (rows)) = n_pre)) (PreH7 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH8 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH9 : (0 <= one_x)) (PreH10 : (one_x < n_pre)) (PreH11 : (0 <= one_y)) (PreH12 : (one_y < n_pre)) (PreH13 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH14 : (out <> 0)) (PreH15 : (data = out_data_2)) (PreH16 : (find_one_state_129 rows n_pre n_pre 0 x y )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
|--
  EX (out_data: Z) ,
  “ (2 <= n_pre) ” 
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
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (find_one_state_129 rows n_pre n_pre 0 x y ) ” 
  &&  “ (checked_neighbor_min_129 rows n_pre x y 0 (n_pre * n_pre ) ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
) \/
(
forall (k_pre: Z) (n_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (out: Z) (data: Z) (out_data_2: Z) (y: Z) (x: Z)  __default__List_Z (PreH1 : (2 <= n_pre)) (PreH2 : (n_pre <= 100)) (PreH3 : (1 <= k_pre)) (PreH4 : (k_pre < INT_MAX)) (PreH5 : ((n_pre * n_pre ) < INT_MAX)) (PreH6 : ((Zlength (rows)) = n_pre)) (PreH7 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH8 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH9 : (0 <= one_x)) (PreH10 : (one_x < n_pre)) (PreH11 : (0 <= one_y)) (PreH12 : (one_y < n_pre)) (PreH13 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH14 : (out <> 0)) (PreH15 : (data = out_data_2)) (PreH16 : (find_one_state_129 rows n_pre n_pre 0 x y )) ,
  (IntArray.undef_full data k_pre )
|--
  “ (checked_neighbor_min_129 rows n_pre x y 0 (n_pre * n_pre ) ) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
  &&  (IntArray.undef_full data k_pre )
).

Definition minPath_entail_wit_9_split_goal_1 := 
forall (k_pre: Z) (n_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (out: Z) (data: Z) (out_data_2: Z) (y: Z) (x: Z)  __default__List_Z (PreH1 : (2 <= n_pre)) (PreH2 : (n_pre <= 100)) (PreH3 : (1 <= k_pre)) (PreH4 : (k_pre < INT_MAX)) (PreH5 : ((n_pre * n_pre ) < INT_MAX)) (PreH6 : ((Zlength (rows)) = n_pre)) (PreH7 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH8 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH9 : (0 <= one_x)) (PreH10 : (one_x < n_pre)) (PreH11 : (0 <= one_y)) (PreH12 : (one_y < n_pre)) (PreH13 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH14 : (out <> 0)) (PreH15 : (data = out_data_2)) (PreH16 : (find_one_state_129 rows n_pre n_pre 0 x y )) ,
  (IntArray.undef_full data k_pre )
|--
  “ (checked_neighbor_min_129 rows n_pre x y 0 (n_pre * n_pre ) ) ”
.

Definition minPath_entail_wit_9_split_goal_2 := 
forall (k_pre: Z) (n_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (out: Z) (data: Z) (out_data_2: Z) (y: Z) (x: Z)  __default__List_Z (PreH1 : (2 <= n_pre)) (PreH2 : (n_pre <= 100)) (PreH3 : (1 <= k_pre)) (PreH4 : (k_pre < INT_MAX)) (PreH5 : ((n_pre * n_pre ) < INT_MAX)) (PreH6 : ((Zlength (rows)) = n_pre)) (PreH7 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH8 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH9 : (0 <= one_x)) (PreH10 : (one_x < n_pre)) (PreH11 : (0 <= one_y)) (PreH12 : (one_y < n_pre)) (PreH13 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH14 : (out <> 0)) (PreH15 : (data = out_data_2)) (PreH16 : (find_one_state_129 rows n_pre n_pre 0 x y )) ,
  (IntArray.undef_full data k_pre )
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
.

Definition minPath_entail_wit_9_split_goal_spatial := 
forall (k_pre: Z) (n_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (out: Z) (data: Z) (out_data_2: Z) (y: Z) (x: Z)  __default__List_Z (PreH1 : (2 <= n_pre)) (PreH2 : (n_pre <= 100)) (PreH3 : (1 <= k_pre)) (PreH4 : (k_pre < INT_MAX)) (PreH5 : ((n_pre * n_pre ) < INT_MAX)) (PreH6 : ((Zlength (rows)) = n_pre)) (PreH7 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH8 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH9 : (0 <= one_x)) (PreH10 : (one_x < n_pre)) (PreH11 : (0 <= one_y)) (PreH12 : (one_y < n_pre)) (PreH13 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH14 : (out <> 0)) (PreH15 : (data = out_data_2)) (PreH16 : (find_one_state_129 rows n_pre n_pre 0 x y )) ,
  (IntArray.undef_full data k_pre )
|--
  (IntArray.undef_full data k_pre )
.

Definition minPath_entail_wit_10 := 
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (out: Z) (data: Z) (out_data_2: Z) (y: Z) (x: Z) (min: Z)  __default__List_Z (PreH1 : (x > 0)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 100)) (PreH4 : (1 <= k_pre)) (PreH5 : (k_pre < INT_MAX)) (PreH6 : ((n_pre * n_pre ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n_pre)) (PreH8 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH9 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH10 : (0 <= one_x)) (PreH11 : (one_x < n_pre)) (PreH12 : (0 <= one_y)) (PreH13 : (one_y < n_pre)) (PreH14 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH15 : (out <> 0)) (PreH16 : (data = out_data_2)) (PreH17 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH18 : (checked_neighbor_min_129 rows n_pre x y 0 min )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
|--
  EX (row_ptr: Z)  (cell: Z)  (out_data: Z) ,
  “ (2 <= n_pre) ” 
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
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (0 < x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ (find_one_state_129 rows n_pre n_pre 0 x y ) ” 
  &&  “ (checked_neighbor_min_129 rows n_pre x y 0 min ) ” 
  &&  “ ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n_pre) ” 
  &&  “ (cell = (Znth (y) ((Znth ((x - 1 )) (rows) ((@nil Z)))) (0))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntPtrArray2.missing_i grid_pre n_pre (x - 1 ) row_ptr rows )
  **  (((grid_pre + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.missing_i row_ptr y 0 n_pre (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  (((row_ptr + (y * sizeof(INT) ) )) # Int  |-> cell)
  **  (IntArray.undef_full data k_pre )
) \/
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (out: Z) (data: Z) (out_data_2: Z) (y: Z) (x: Z) (min: Z)  __default__List_Z (PreH1 : (x > 0)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 100)) (PreH4 : (1 <= k_pre)) (PreH5 : (k_pre < INT_MAX)) (PreH6 : ((n_pre * n_pre ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n_pre)) (PreH8 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH9 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH10 : (0 <= one_x)) (PreH11 : (one_x < n_pre)) (PreH12 : (0 <= one_y)) (PreH13 : (one_y < n_pre)) (PreH14 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH15 : (out <> 0)) (PreH16 : (data = out_data_2)) (PreH17 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH18 : (checked_neighbor_min_129 rows n_pre x y 0 min )) ,
  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
|--
  EX (row_ptr: Z) ,
  “ (2 <= n_pre) ” 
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
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data_2) ” 
  &&  “ (0 < x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ (find_one_state_129 rows n_pre n_pre 0 x y ) ” 
  &&  “ (checked_neighbor_min_129 rows n_pre x y 0 min ) ” 
  &&  “ ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n_pre) ”
  &&  (IntPtrArray2.missing_i grid_pre n_pre (x - 1 ) row_ptr rows )
  **  (((grid_pre + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.missing_i row_ptr y 0 n_pre (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  (((row_ptr + (y * sizeof(INT) ) )) # Int  |-> (Znth (y) ((Znth ((x - 1 )) (rows) ((@nil Z)))) (0)))
  **  (IntArray.undef_full data k_pre )
).

Definition minPath_entail_wit_11_1 := 
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (out: Z) (data: Z) (out_data_2: Z) (y: Z) (x: Z) (min: Z)  __default__List_Z (PreH1 : (x <= 0)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 100)) (PreH4 : (1 <= k_pre)) (PreH5 : (k_pre < INT_MAX)) (PreH6 : ((n_pre * n_pre ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n_pre)) (PreH8 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH9 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH10 : (0 <= one_x)) (PreH11 : (one_x < n_pre)) (PreH12 : (0 <= one_y)) (PreH13 : (one_y < n_pre)) (PreH14 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH15 : (out <> 0)) (PreH16 : (data = out_data_2)) (PreH17 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH18 : (checked_neighbor_min_129 rows n_pre x y 0 min )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
|--
  EX (out_data: Z) ,
  “ (2 <= n_pre) ” 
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
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (find_one_state_129 rows n_pre n_pre 0 x y ) ” 
  &&  “ (checked_neighbor_min_129 rows n_pre x y 1 min ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
) \/
(
forall (k_pre: Z) (n_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (out: Z) (data: Z) (out_data_2: Z) (y: Z) (x: Z) (min: Z)  __default__List_Z (PreH1 : (x <= 0)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 100)) (PreH4 : (1 <= k_pre)) (PreH5 : (k_pre < INT_MAX)) (PreH6 : ((n_pre * n_pre ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n_pre)) (PreH8 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH9 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH10 : (0 <= one_x)) (PreH11 : (one_x < n_pre)) (PreH12 : (0 <= one_y)) (PreH13 : (one_y < n_pre)) (PreH14 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH15 : (out <> 0)) (PreH16 : (data = out_data_2)) (PreH17 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH18 : (checked_neighbor_min_129 rows n_pre x y 0 min )) ,
  (IntArray.undef_full data k_pre )
|--
  “ (checked_neighbor_min_129 rows n_pre x y 1 min ) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
  &&  (IntArray.undef_full data k_pre )
).

Definition minPath_entail_wit_11_1_split_goal_1 := 
forall (k_pre: Z) (n_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (out: Z) (data: Z) (out_data_2: Z) (y: Z) (x: Z) (min: Z)  __default__List_Z (PreH1 : (x <= 0)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 100)) (PreH4 : (1 <= k_pre)) (PreH5 : (k_pre < INT_MAX)) (PreH6 : ((n_pre * n_pre ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n_pre)) (PreH8 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH9 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH10 : (0 <= one_x)) (PreH11 : (one_x < n_pre)) (PreH12 : (0 <= one_y)) (PreH13 : (one_y < n_pre)) (PreH14 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH15 : (out <> 0)) (PreH16 : (data = out_data_2)) (PreH17 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH18 : (checked_neighbor_min_129 rows n_pre x y 0 min )) ,
  (IntArray.undef_full data k_pre )
|--
  “ (checked_neighbor_min_129 rows n_pre x y 1 min ) ”
.

Definition minPath_entail_wit_11_1_split_goal_2 := 
forall (k_pre: Z) (n_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (out: Z) (data: Z) (out_data_2: Z) (y: Z) (x: Z) (min: Z)  __default__List_Z (PreH1 : (x <= 0)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 100)) (PreH4 : (1 <= k_pre)) (PreH5 : (k_pre < INT_MAX)) (PreH6 : ((n_pre * n_pre ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n_pre)) (PreH8 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH9 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH10 : (0 <= one_x)) (PreH11 : (one_x < n_pre)) (PreH12 : (0 <= one_y)) (PreH13 : (one_y < n_pre)) (PreH14 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH15 : (out <> 0)) (PreH16 : (data = out_data_2)) (PreH17 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH18 : (checked_neighbor_min_129 rows n_pre x y 0 min )) ,
  (IntArray.undef_full data k_pre )
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
.

Definition minPath_entail_wit_11_1_split_goal_spatial := 
forall (k_pre: Z) (n_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (out: Z) (data: Z) (out_data_2: Z) (y: Z) (x: Z) (min: Z)  __default__List_Z (PreH1 : (x <= 0)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 100)) (PreH4 : (1 <= k_pre)) (PreH5 : (k_pre < INT_MAX)) (PreH6 : ((n_pre * n_pre ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n_pre)) (PreH8 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH9 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH10 : (0 <= one_x)) (PreH11 : (one_x < n_pre)) (PreH12 : (0 <= one_y)) (PreH13 : (one_y < n_pre)) (PreH14 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH15 : (out <> 0)) (PreH16 : (data = out_data_2)) (PreH17 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH18 : (checked_neighbor_min_129 rows n_pre x y 0 min )) ,
  (IntArray.undef_full data k_pre )
|--
  (IntArray.undef_full data k_pre )
.

Definition minPath_entail_wit_11_2 := 
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (row_ptr: Z) (cell: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (cell >= min)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 100)) (PreH4 : (1 <= k_pre)) (PreH5 : (k_pre < INT_MAX)) (PreH6 : ((n_pre * n_pre ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n_pre)) (PreH8 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH9 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH10 : (0 <= one_x)) (PreH11 : (one_x < n_pre)) (PreH12 : (0 <= one_y)) (PreH13 : (one_y < n_pre)) (PreH14 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH15 : (out <> 0)) (PreH16 : (data = out_data_2)) (PreH17 : (0 < x)) (PreH18 : (x < n_pre)) (PreH19 : (0 <= y)) (PreH20 : (y < n_pre)) (PreH21 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH22 : (checked_neighbor_min_129 rows n_pre x y 0 min )) (PreH23 : ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n_pre)) (PreH24 : (cell = (Znth (y) ((Znth ((x - 1 )) (rows) ((@nil Z)))) (0)))) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntPtrArray2.missing_i grid_pre n_pre (x - 1 ) row_ptr rows )
  **  (((grid_pre + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.missing_i row_ptr y 0 n_pre (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  (((row_ptr + (y * sizeof(INT) ) )) # Int  |-> cell)
  **  (IntArray.undef_full data k_pre )
|--
  EX (out_data: Z) ,
  “ (2 <= n_pre) ” 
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
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (find_one_state_129 rows n_pre n_pre 0 x y ) ” 
  &&  “ (checked_neighbor_min_129 rows n_pre x y 1 min ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
) \/
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (row_ptr: Z) (cell: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (cell <= INT_MAX)) (PreH2 : (cell >= INT_MIN)) (PreH3 : (cell >= min)) (PreH4 : (2 <= n_pre)) (PreH5 : (n_pre <= 100)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre < INT_MAX)) (PreH8 : ((n_pre * n_pre ) < INT_MAX)) (PreH9 : ((Zlength (rows)) = n_pre)) (PreH10 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH11 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH12 : (0 <= one_x)) (PreH13 : (one_x < n_pre)) (PreH14 : (0 <= one_y)) (PreH15 : (one_y < n_pre)) (PreH16 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH17 : (out <> 0)) (PreH18 : (data = out_data_2)) (PreH19 : (0 < x)) (PreH20 : (x < n_pre)) (PreH21 : (0 <= y)) (PreH22 : (y < n_pre)) (PreH23 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH24 : (checked_neighbor_min_129 rows n_pre x y 0 min )) (PreH25 : ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n_pre)) (PreH26 : (cell = (Znth (y) ((Znth ((x - 1 )) (rows) ((@nil Z)))) (0)))) ,
  (IntPtrArray2.missing_i grid_pre n_pre (x - 1 ) row_ptr rows )
  **  (((grid_pre + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.missing_i row_ptr y 0 n_pre (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  (((row_ptr + (y * sizeof(INT) ) )) # Int  |-> cell)
  **  (IntArray.undef_full data k_pre )
|--
  “ (checked_neighbor_min_129 rows n_pre x y 1 min ) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
  &&  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
).

Definition minPath_entail_wit_11_2_split_goal_1 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (row_ptr: Z) (cell: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (cell <= INT_MAX)) (PreH2 : (cell >= INT_MIN)) (PreH3 : (cell >= min)) (PreH4 : (2 <= n_pre)) (PreH5 : (n_pre <= 100)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre < INT_MAX)) (PreH8 : ((n_pre * n_pre ) < INT_MAX)) (PreH9 : ((Zlength (rows)) = n_pre)) (PreH10 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH11 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH12 : (0 <= one_x)) (PreH13 : (one_x < n_pre)) (PreH14 : (0 <= one_y)) (PreH15 : (one_y < n_pre)) (PreH16 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH17 : (out <> 0)) (PreH18 : (data = out_data_2)) (PreH19 : (0 < x)) (PreH20 : (x < n_pre)) (PreH21 : (0 <= y)) (PreH22 : (y < n_pre)) (PreH23 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH24 : (checked_neighbor_min_129 rows n_pre x y 0 min )) (PreH25 : ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n_pre)) (PreH26 : (cell = (Znth (y) ((Znth ((x - 1 )) (rows) ((@nil Z)))) (0)))) ,
  (IntPtrArray2.missing_i grid_pre n_pre (x - 1 ) row_ptr rows )
  **  (((grid_pre + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.missing_i row_ptr y 0 n_pre (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  (((row_ptr + (y * sizeof(INT) ) )) # Int  |-> cell)
  **  (IntArray.undef_full data k_pre )
|--
  “ (checked_neighbor_min_129 rows n_pre x y 1 min ) ”
.

Definition minPath_entail_wit_11_2_split_goal_2 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (row_ptr: Z) (cell: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (cell <= INT_MAX)) (PreH2 : (cell >= INT_MIN)) (PreH3 : (cell >= min)) (PreH4 : (2 <= n_pre)) (PreH5 : (n_pre <= 100)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre < INT_MAX)) (PreH8 : ((n_pre * n_pre ) < INT_MAX)) (PreH9 : ((Zlength (rows)) = n_pre)) (PreH10 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH11 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH12 : (0 <= one_x)) (PreH13 : (one_x < n_pre)) (PreH14 : (0 <= one_y)) (PreH15 : (one_y < n_pre)) (PreH16 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH17 : (out <> 0)) (PreH18 : (data = out_data_2)) (PreH19 : (0 < x)) (PreH20 : (x < n_pre)) (PreH21 : (0 <= y)) (PreH22 : (y < n_pre)) (PreH23 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH24 : (checked_neighbor_min_129 rows n_pre x y 0 min )) (PreH25 : ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n_pre)) (PreH26 : (cell = (Znth (y) ((Znth ((x - 1 )) (rows) ((@nil Z)))) (0)))) ,
  (IntPtrArray2.missing_i grid_pre n_pre (x - 1 ) row_ptr rows )
  **  (((grid_pre + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.missing_i row_ptr y 0 n_pre (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  (((row_ptr + (y * sizeof(INT) ) )) # Int  |-> cell)
  **  (IntArray.undef_full data k_pre )
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
.

Definition minPath_entail_wit_11_2_split_goal_spatial := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (row_ptr: Z) (cell: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (cell <= INT_MAX)) (PreH2 : (cell >= INT_MIN)) (PreH3 : (cell >= min)) (PreH4 : (2 <= n_pre)) (PreH5 : (n_pre <= 100)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre < INT_MAX)) (PreH8 : ((n_pre * n_pre ) < INT_MAX)) (PreH9 : ((Zlength (rows)) = n_pre)) (PreH10 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH11 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH12 : (0 <= one_x)) (PreH13 : (one_x < n_pre)) (PreH14 : (0 <= one_y)) (PreH15 : (one_y < n_pre)) (PreH16 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH17 : (out <> 0)) (PreH18 : (data = out_data_2)) (PreH19 : (0 < x)) (PreH20 : (x < n_pre)) (PreH21 : (0 <= y)) (PreH22 : (y < n_pre)) (PreH23 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH24 : (checked_neighbor_min_129 rows n_pre x y 0 min )) (PreH25 : ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n_pre)) (PreH26 : (cell = (Znth (y) ((Znth ((x - 1 )) (rows) ((@nil Z)))) (0)))) ,
  (IntPtrArray2.missing_i grid_pre n_pre (x - 1 ) row_ptr rows )
  **  (((grid_pre + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.missing_i row_ptr y 0 n_pre (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  (((row_ptr + (y * sizeof(INT) ) )) # Int  |-> cell)
  **  (IntArray.undef_full data k_pre )
|--
  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
.

Definition minPath_entail_wit_11_3 := 
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (row_ptr: Z) (cell: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (cell < min)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 100)) (PreH4 : (1 <= k_pre)) (PreH5 : (k_pre < INT_MAX)) (PreH6 : ((n_pre * n_pre ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n_pre)) (PreH8 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH9 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH10 : (0 <= one_x)) (PreH11 : (one_x < n_pre)) (PreH12 : (0 <= one_y)) (PreH13 : (one_y < n_pre)) (PreH14 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH15 : (out <> 0)) (PreH16 : (data = out_data_2)) (PreH17 : (0 < x)) (PreH18 : (x < n_pre)) (PreH19 : (0 <= y)) (PreH20 : (y < n_pre)) (PreH21 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH22 : (checked_neighbor_min_129 rows n_pre x y 0 min )) (PreH23 : ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n_pre)) (PreH24 : (cell = (Znth (y) ((Znth ((x - 1 )) (rows) ((@nil Z)))) (0)))) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntPtrArray2.missing_i grid_pre n_pre (x - 1 ) row_ptr rows )
  **  (((grid_pre + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.missing_i row_ptr y 0 n_pre (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  (((row_ptr + (y * sizeof(INT) ) )) # Int  |-> cell)
  **  (IntArray.undef_full data k_pre )
|--
  EX (out_data: Z) ,
  “ (2 <= n_pre) ” 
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
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (find_one_state_129 rows n_pre n_pre 0 x y ) ” 
  &&  “ (checked_neighbor_min_129 rows n_pre x y 1 cell ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
) \/
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (row_ptr: Z) (cell: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (cell <= INT_MAX)) (PreH2 : (cell >= INT_MIN)) (PreH3 : (cell < min)) (PreH4 : (2 <= n_pre)) (PreH5 : (n_pre <= 100)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre < INT_MAX)) (PreH8 : ((n_pre * n_pre ) < INT_MAX)) (PreH9 : ((Zlength (rows)) = n_pre)) (PreH10 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH11 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH12 : (0 <= one_x)) (PreH13 : (one_x < n_pre)) (PreH14 : (0 <= one_y)) (PreH15 : (one_y < n_pre)) (PreH16 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH17 : (out <> 0)) (PreH18 : (data = out_data_2)) (PreH19 : (0 < x)) (PreH20 : (x < n_pre)) (PreH21 : (0 <= y)) (PreH22 : (y < n_pre)) (PreH23 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH24 : (checked_neighbor_min_129 rows n_pre x y 0 min )) (PreH25 : ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n_pre)) (PreH26 : (cell = (Znth (y) ((Znth ((x - 1 )) (rows) ((@nil Z)))) (0)))) ,
  (IntPtrArray2.missing_i grid_pre n_pre (x - 1 ) row_ptr rows )
  **  (((grid_pre + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.missing_i row_ptr y 0 n_pre (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  (((row_ptr + (y * sizeof(INT) ) )) # Int  |-> cell)
  **  (IntArray.undef_full data k_pre )
|--
  “ (checked_neighbor_min_129 rows n_pre x y 1 cell ) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
  &&  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
).

Definition minPath_entail_wit_11_3_split_goal_1 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (row_ptr: Z) (cell: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (cell <= INT_MAX)) (PreH2 : (cell >= INT_MIN)) (PreH3 : (cell < min)) (PreH4 : (2 <= n_pre)) (PreH5 : (n_pre <= 100)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre < INT_MAX)) (PreH8 : ((n_pre * n_pre ) < INT_MAX)) (PreH9 : ((Zlength (rows)) = n_pre)) (PreH10 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH11 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH12 : (0 <= one_x)) (PreH13 : (one_x < n_pre)) (PreH14 : (0 <= one_y)) (PreH15 : (one_y < n_pre)) (PreH16 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH17 : (out <> 0)) (PreH18 : (data = out_data_2)) (PreH19 : (0 < x)) (PreH20 : (x < n_pre)) (PreH21 : (0 <= y)) (PreH22 : (y < n_pre)) (PreH23 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH24 : (checked_neighbor_min_129 rows n_pre x y 0 min )) (PreH25 : ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n_pre)) (PreH26 : (cell = (Znth (y) ((Znth ((x - 1 )) (rows) ((@nil Z)))) (0)))) ,
  (IntPtrArray2.missing_i grid_pre n_pre (x - 1 ) row_ptr rows )
  **  (((grid_pre + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.missing_i row_ptr y 0 n_pre (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  (((row_ptr + (y * sizeof(INT) ) )) # Int  |-> cell)
  **  (IntArray.undef_full data k_pre )
|--
  “ (checked_neighbor_min_129 rows n_pre x y 1 cell ) ”
.

Definition minPath_entail_wit_11_3_split_goal_2 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (row_ptr: Z) (cell: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (cell <= INT_MAX)) (PreH2 : (cell >= INT_MIN)) (PreH3 : (cell < min)) (PreH4 : (2 <= n_pre)) (PreH5 : (n_pre <= 100)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre < INT_MAX)) (PreH8 : ((n_pre * n_pre ) < INT_MAX)) (PreH9 : ((Zlength (rows)) = n_pre)) (PreH10 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH11 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH12 : (0 <= one_x)) (PreH13 : (one_x < n_pre)) (PreH14 : (0 <= one_y)) (PreH15 : (one_y < n_pre)) (PreH16 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH17 : (out <> 0)) (PreH18 : (data = out_data_2)) (PreH19 : (0 < x)) (PreH20 : (x < n_pre)) (PreH21 : (0 <= y)) (PreH22 : (y < n_pre)) (PreH23 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH24 : (checked_neighbor_min_129 rows n_pre x y 0 min )) (PreH25 : ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n_pre)) (PreH26 : (cell = (Znth (y) ((Znth ((x - 1 )) (rows) ((@nil Z)))) (0)))) ,
  (IntPtrArray2.missing_i grid_pre n_pre (x - 1 ) row_ptr rows )
  **  (((grid_pre + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.missing_i row_ptr y 0 n_pre (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  (((row_ptr + (y * sizeof(INT) ) )) # Int  |-> cell)
  **  (IntArray.undef_full data k_pre )
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
.

Definition minPath_entail_wit_11_3_split_goal_spatial := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (row_ptr: Z) (cell: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (cell <= INT_MAX)) (PreH2 : (cell >= INT_MIN)) (PreH3 : (cell < min)) (PreH4 : (2 <= n_pre)) (PreH5 : (n_pre <= 100)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre < INT_MAX)) (PreH8 : ((n_pre * n_pre ) < INT_MAX)) (PreH9 : ((Zlength (rows)) = n_pre)) (PreH10 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH11 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH12 : (0 <= one_x)) (PreH13 : (one_x < n_pre)) (PreH14 : (0 <= one_y)) (PreH15 : (one_y < n_pre)) (PreH16 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH17 : (out <> 0)) (PreH18 : (data = out_data_2)) (PreH19 : (0 < x)) (PreH20 : (x < n_pre)) (PreH21 : (0 <= y)) (PreH22 : (y < n_pre)) (PreH23 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH24 : (checked_neighbor_min_129 rows n_pre x y 0 min )) (PreH25 : ((Zlength ((Znth ((x - 1 )) (rows) ((@nil Z))))) = n_pre)) (PreH26 : (cell = (Znth (y) ((Znth ((x - 1 )) (rows) ((@nil Z)))) (0)))) ,
  (IntPtrArray2.missing_i grid_pre n_pre (x - 1 ) row_ptr rows )
  **  (((grid_pre + ((x - 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.missing_i row_ptr y 0 n_pre (Znth ((x - 1 )) (rows) ((@nil Z))) )
  **  (((row_ptr + (y * sizeof(INT) ) )) # Int  |-> cell)
  **  (IntArray.undef_full data k_pre )
|--
  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
.

Definition minPath_entail_wit_12 := 
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (out: Z) (data: Z) (out_data_2: Z) (y: Z) (x: Z) (min: Z)  __default__List_Z (PreH1 : (x < (n_pre - 1 ))) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 100)) (PreH4 : (1 <= k_pre)) (PreH5 : (k_pre < INT_MAX)) (PreH6 : ((n_pre * n_pre ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n_pre)) (PreH8 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH9 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH10 : (0 <= one_x)) (PreH11 : (one_x < n_pre)) (PreH12 : (0 <= one_y)) (PreH13 : (one_y < n_pre)) (PreH14 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH15 : (out <> 0)) (PreH16 : (data = out_data_2)) (PreH17 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH18 : (checked_neighbor_min_129 rows n_pre x y 1 min )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
|--
  EX (row_ptr: Z)  (cell: Z)  (out_data: Z) ,
  “ (2 <= n_pre) ” 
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
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (0 <= x) ” 
  &&  “ ((x + 1 ) < n_pre) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ (find_one_state_129 rows n_pre n_pre 0 x y ) ” 
  &&  “ (checked_neighbor_min_129 rows n_pre x y 1 min ) ” 
  &&  “ ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n_pre) ” 
  &&  “ (cell = (Znth (y) ((Znth ((x + 1 )) (rows) ((@nil Z)))) (0))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntPtrArray2.missing_i grid_pre n_pre (x + 1 ) row_ptr rows )
  **  (((grid_pre + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.missing_i row_ptr y 0 n_pre (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  (((row_ptr + (y * sizeof(INT) ) )) # Int  |-> cell)
  **  (IntArray.undef_full data k_pre )
) \/
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (out: Z) (data: Z) (out_data_2: Z) (y: Z) (x: Z) (min: Z)  __default__List_Z (PreH1 : (x < (n_pre - 1 ))) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 100)) (PreH4 : (1 <= k_pre)) (PreH5 : (k_pre < INT_MAX)) (PreH6 : ((n_pre * n_pre ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n_pre)) (PreH8 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH9 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH10 : (0 <= one_x)) (PreH11 : (one_x < n_pre)) (PreH12 : (0 <= one_y)) (PreH13 : (one_y < n_pre)) (PreH14 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH15 : (out <> 0)) (PreH16 : (data = out_data_2)) (PreH17 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH18 : (checked_neighbor_min_129 rows n_pre x y 1 min )) ,
  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
|--
  EX (row_ptr: Z) ,
  “ (2 <= n_pre) ” 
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
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data_2) ” 
  &&  “ (0 <= x) ” 
  &&  “ ((x + 1 ) < n_pre) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ (find_one_state_129 rows n_pre n_pre 0 x y ) ” 
  &&  “ (checked_neighbor_min_129 rows n_pre x y 1 min ) ” 
  &&  “ ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n_pre) ”
  &&  (IntPtrArray2.missing_i grid_pre n_pre (x + 1 ) row_ptr rows )
  **  (((grid_pre + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.missing_i row_ptr y 0 n_pre (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  (((row_ptr + (y * sizeof(INT) ) )) # Int  |-> (Znth (y) ((Znth ((x + 1 )) (rows) ((@nil Z)))) (0)))
  **  (IntArray.undef_full data k_pre )
).

Definition minPath_entail_wit_13_1 := 
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (out: Z) (data: Z) (out_data_2: Z) (y: Z) (x: Z) (min: Z)  __default__List_Z (PreH1 : (x >= (n_pre - 1 ))) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 100)) (PreH4 : (1 <= k_pre)) (PreH5 : (k_pre < INT_MAX)) (PreH6 : ((n_pre * n_pre ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n_pre)) (PreH8 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH9 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH10 : (0 <= one_x)) (PreH11 : (one_x < n_pre)) (PreH12 : (0 <= one_y)) (PreH13 : (one_y < n_pre)) (PreH14 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH15 : (out <> 0)) (PreH16 : (data = out_data_2)) (PreH17 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH18 : (checked_neighbor_min_129 rows n_pre x y 1 min )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
|--
  EX (out_data: Z) ,
  “ (2 <= n_pre) ” 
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
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (find_one_state_129 rows n_pre n_pre 0 x y ) ” 
  &&  “ (checked_neighbor_min_129 rows n_pre x y 2 min ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
) \/
(
forall (k_pre: Z) (n_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (out: Z) (data: Z) (out_data_2: Z) (y: Z) (x: Z) (min: Z)  __default__List_Z (PreH1 : (x >= (n_pre - 1 ))) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 100)) (PreH4 : (1 <= k_pre)) (PreH5 : (k_pre < INT_MAX)) (PreH6 : ((n_pre * n_pre ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n_pre)) (PreH8 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH9 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH10 : (0 <= one_x)) (PreH11 : (one_x < n_pre)) (PreH12 : (0 <= one_y)) (PreH13 : (one_y < n_pre)) (PreH14 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH15 : (out <> 0)) (PreH16 : (data = out_data_2)) (PreH17 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH18 : (checked_neighbor_min_129 rows n_pre x y 1 min )) ,
  (IntArray.undef_full data k_pre )
|--
  “ (checked_neighbor_min_129 rows n_pre x y 2 min ) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
  &&  (IntArray.undef_full data k_pre )
).

Definition minPath_entail_wit_13_1_split_goal_1 := 
forall (k_pre: Z) (n_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (out: Z) (data: Z) (out_data_2: Z) (y: Z) (x: Z) (min: Z)  __default__List_Z (PreH1 : (x >= (n_pre - 1 ))) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 100)) (PreH4 : (1 <= k_pre)) (PreH5 : (k_pre < INT_MAX)) (PreH6 : ((n_pre * n_pre ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n_pre)) (PreH8 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH9 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH10 : (0 <= one_x)) (PreH11 : (one_x < n_pre)) (PreH12 : (0 <= one_y)) (PreH13 : (one_y < n_pre)) (PreH14 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH15 : (out <> 0)) (PreH16 : (data = out_data_2)) (PreH17 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH18 : (checked_neighbor_min_129 rows n_pre x y 1 min )) ,
  (IntArray.undef_full data k_pre )
|--
  “ (checked_neighbor_min_129 rows n_pre x y 2 min ) ”
.

Definition minPath_entail_wit_13_1_split_goal_2 := 
forall (k_pre: Z) (n_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (out: Z) (data: Z) (out_data_2: Z) (y: Z) (x: Z) (min: Z)  __default__List_Z (PreH1 : (x >= (n_pre - 1 ))) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 100)) (PreH4 : (1 <= k_pre)) (PreH5 : (k_pre < INT_MAX)) (PreH6 : ((n_pre * n_pre ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n_pre)) (PreH8 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH9 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH10 : (0 <= one_x)) (PreH11 : (one_x < n_pre)) (PreH12 : (0 <= one_y)) (PreH13 : (one_y < n_pre)) (PreH14 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH15 : (out <> 0)) (PreH16 : (data = out_data_2)) (PreH17 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH18 : (checked_neighbor_min_129 rows n_pre x y 1 min )) ,
  (IntArray.undef_full data k_pre )
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
.

Definition minPath_entail_wit_13_1_split_goal_spatial := 
forall (k_pre: Z) (n_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (out: Z) (data: Z) (out_data_2: Z) (y: Z) (x: Z) (min: Z)  __default__List_Z (PreH1 : (x >= (n_pre - 1 ))) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 100)) (PreH4 : (1 <= k_pre)) (PreH5 : (k_pre < INT_MAX)) (PreH6 : ((n_pre * n_pre ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n_pre)) (PreH8 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH9 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH10 : (0 <= one_x)) (PreH11 : (one_x < n_pre)) (PreH12 : (0 <= one_y)) (PreH13 : (one_y < n_pre)) (PreH14 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH15 : (out <> 0)) (PreH16 : (data = out_data_2)) (PreH17 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH18 : (checked_neighbor_min_129 rows n_pre x y 1 min )) ,
  (IntArray.undef_full data k_pre )
|--
  (IntArray.undef_full data k_pre )
.

Definition minPath_entail_wit_13_2 := 
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (row_ptr: Z) (cell: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (cell >= min)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 100)) (PreH4 : (1 <= k_pre)) (PreH5 : (k_pre < INT_MAX)) (PreH6 : ((n_pre * n_pre ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n_pre)) (PreH8 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH9 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH10 : (0 <= one_x)) (PreH11 : (one_x < n_pre)) (PreH12 : (0 <= one_y)) (PreH13 : (one_y < n_pre)) (PreH14 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH15 : (out <> 0)) (PreH16 : (data = out_data_2)) (PreH17 : (0 <= x)) (PreH18 : ((x + 1 ) < n_pre)) (PreH19 : (0 <= y)) (PreH20 : (y < n_pre)) (PreH21 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH22 : (checked_neighbor_min_129 rows n_pre x y 1 min )) (PreH23 : ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n_pre)) (PreH24 : (cell = (Znth (y) ((Znth ((x + 1 )) (rows) ((@nil Z)))) (0)))) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntPtrArray2.missing_i grid_pre n_pre (x + 1 ) row_ptr rows )
  **  (((grid_pre + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.missing_i row_ptr y 0 n_pre (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  (((row_ptr + (y * sizeof(INT) ) )) # Int  |-> cell)
  **  (IntArray.undef_full data k_pre )
|--
  EX (out_data: Z) ,
  “ (2 <= n_pre) ” 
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
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (find_one_state_129 rows n_pre n_pre 0 x y ) ” 
  &&  “ (checked_neighbor_min_129 rows n_pre x y 2 min ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
) \/
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (row_ptr: Z) (cell: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (cell <= INT_MAX)) (PreH2 : (cell >= INT_MIN)) (PreH3 : (cell >= min)) (PreH4 : (2 <= n_pre)) (PreH5 : (n_pre <= 100)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre < INT_MAX)) (PreH8 : ((n_pre * n_pre ) < INT_MAX)) (PreH9 : ((Zlength (rows)) = n_pre)) (PreH10 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH11 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH12 : (0 <= one_x)) (PreH13 : (one_x < n_pre)) (PreH14 : (0 <= one_y)) (PreH15 : (one_y < n_pre)) (PreH16 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH17 : (out <> 0)) (PreH18 : (data = out_data_2)) (PreH19 : (0 <= x)) (PreH20 : ((x + 1 ) < n_pre)) (PreH21 : (0 <= y)) (PreH22 : (y < n_pre)) (PreH23 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH24 : (checked_neighbor_min_129 rows n_pre x y 1 min )) (PreH25 : ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n_pre)) (PreH26 : (cell = (Znth (y) ((Znth ((x + 1 )) (rows) ((@nil Z)))) (0)))) ,
  (IntPtrArray2.missing_i grid_pre n_pre (x + 1 ) row_ptr rows )
  **  (((grid_pre + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.missing_i row_ptr y 0 n_pre (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  (((row_ptr + (y * sizeof(INT) ) )) # Int  |-> cell)
  **  (IntArray.undef_full data k_pre )
|--
  “ (checked_neighbor_min_129 rows n_pre x y 2 min ) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
  &&  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
).

Definition minPath_entail_wit_13_2_split_goal_1 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (row_ptr: Z) (cell: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (cell <= INT_MAX)) (PreH2 : (cell >= INT_MIN)) (PreH3 : (cell >= min)) (PreH4 : (2 <= n_pre)) (PreH5 : (n_pre <= 100)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre < INT_MAX)) (PreH8 : ((n_pre * n_pre ) < INT_MAX)) (PreH9 : ((Zlength (rows)) = n_pre)) (PreH10 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH11 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH12 : (0 <= one_x)) (PreH13 : (one_x < n_pre)) (PreH14 : (0 <= one_y)) (PreH15 : (one_y < n_pre)) (PreH16 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH17 : (out <> 0)) (PreH18 : (data = out_data_2)) (PreH19 : (0 <= x)) (PreH20 : ((x + 1 ) < n_pre)) (PreH21 : (0 <= y)) (PreH22 : (y < n_pre)) (PreH23 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH24 : (checked_neighbor_min_129 rows n_pre x y 1 min )) (PreH25 : ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n_pre)) (PreH26 : (cell = (Znth (y) ((Znth ((x + 1 )) (rows) ((@nil Z)))) (0)))) ,
  (IntPtrArray2.missing_i grid_pre n_pre (x + 1 ) row_ptr rows )
  **  (((grid_pre + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.missing_i row_ptr y 0 n_pre (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  (((row_ptr + (y * sizeof(INT) ) )) # Int  |-> cell)
  **  (IntArray.undef_full data k_pre )
|--
  “ (checked_neighbor_min_129 rows n_pre x y 2 min ) ”
.

Definition minPath_entail_wit_13_2_split_goal_2 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (row_ptr: Z) (cell: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (cell <= INT_MAX)) (PreH2 : (cell >= INT_MIN)) (PreH3 : (cell >= min)) (PreH4 : (2 <= n_pre)) (PreH5 : (n_pre <= 100)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre < INT_MAX)) (PreH8 : ((n_pre * n_pre ) < INT_MAX)) (PreH9 : ((Zlength (rows)) = n_pre)) (PreH10 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH11 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH12 : (0 <= one_x)) (PreH13 : (one_x < n_pre)) (PreH14 : (0 <= one_y)) (PreH15 : (one_y < n_pre)) (PreH16 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH17 : (out <> 0)) (PreH18 : (data = out_data_2)) (PreH19 : (0 <= x)) (PreH20 : ((x + 1 ) < n_pre)) (PreH21 : (0 <= y)) (PreH22 : (y < n_pre)) (PreH23 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH24 : (checked_neighbor_min_129 rows n_pre x y 1 min )) (PreH25 : ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n_pre)) (PreH26 : (cell = (Znth (y) ((Znth ((x + 1 )) (rows) ((@nil Z)))) (0)))) ,
  (IntPtrArray2.missing_i grid_pre n_pre (x + 1 ) row_ptr rows )
  **  (((grid_pre + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.missing_i row_ptr y 0 n_pre (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  (((row_ptr + (y * sizeof(INT) ) )) # Int  |-> cell)
  **  (IntArray.undef_full data k_pre )
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
.

Definition minPath_entail_wit_13_2_split_goal_spatial := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (row_ptr: Z) (cell: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (cell <= INT_MAX)) (PreH2 : (cell >= INT_MIN)) (PreH3 : (cell >= min)) (PreH4 : (2 <= n_pre)) (PreH5 : (n_pre <= 100)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre < INT_MAX)) (PreH8 : ((n_pre * n_pre ) < INT_MAX)) (PreH9 : ((Zlength (rows)) = n_pre)) (PreH10 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH11 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH12 : (0 <= one_x)) (PreH13 : (one_x < n_pre)) (PreH14 : (0 <= one_y)) (PreH15 : (one_y < n_pre)) (PreH16 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH17 : (out <> 0)) (PreH18 : (data = out_data_2)) (PreH19 : (0 <= x)) (PreH20 : ((x + 1 ) < n_pre)) (PreH21 : (0 <= y)) (PreH22 : (y < n_pre)) (PreH23 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH24 : (checked_neighbor_min_129 rows n_pre x y 1 min )) (PreH25 : ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n_pre)) (PreH26 : (cell = (Znth (y) ((Znth ((x + 1 )) (rows) ((@nil Z)))) (0)))) ,
  (IntPtrArray2.missing_i grid_pre n_pre (x + 1 ) row_ptr rows )
  **  (((grid_pre + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.missing_i row_ptr y 0 n_pre (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  (((row_ptr + (y * sizeof(INT) ) )) # Int  |-> cell)
  **  (IntArray.undef_full data k_pre )
|--
  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
.

Definition minPath_entail_wit_13_3 := 
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (row_ptr: Z) (cell: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (cell < min)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 100)) (PreH4 : (1 <= k_pre)) (PreH5 : (k_pre < INT_MAX)) (PreH6 : ((n_pre * n_pre ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n_pre)) (PreH8 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH9 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH10 : (0 <= one_x)) (PreH11 : (one_x < n_pre)) (PreH12 : (0 <= one_y)) (PreH13 : (one_y < n_pre)) (PreH14 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH15 : (out <> 0)) (PreH16 : (data = out_data_2)) (PreH17 : (0 <= x)) (PreH18 : ((x + 1 ) < n_pre)) (PreH19 : (0 <= y)) (PreH20 : (y < n_pre)) (PreH21 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH22 : (checked_neighbor_min_129 rows n_pre x y 1 min )) (PreH23 : ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n_pre)) (PreH24 : (cell = (Znth (y) ((Znth ((x + 1 )) (rows) ((@nil Z)))) (0)))) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntPtrArray2.missing_i grid_pre n_pre (x + 1 ) row_ptr rows )
  **  (((grid_pre + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.missing_i row_ptr y 0 n_pre (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  (((row_ptr + (y * sizeof(INT) ) )) # Int  |-> cell)
  **  (IntArray.undef_full data k_pre )
|--
  EX (out_data: Z) ,
  “ (2 <= n_pre) ” 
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
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (find_one_state_129 rows n_pre n_pre 0 x y ) ” 
  &&  “ (checked_neighbor_min_129 rows n_pre x y 2 cell ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
) \/
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (row_ptr: Z) (cell: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (cell <= INT_MAX)) (PreH2 : (cell >= INT_MIN)) (PreH3 : (cell < min)) (PreH4 : (2 <= n_pre)) (PreH5 : (n_pre <= 100)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre < INT_MAX)) (PreH8 : ((n_pre * n_pre ) < INT_MAX)) (PreH9 : ((Zlength (rows)) = n_pre)) (PreH10 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH11 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH12 : (0 <= one_x)) (PreH13 : (one_x < n_pre)) (PreH14 : (0 <= one_y)) (PreH15 : (one_y < n_pre)) (PreH16 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH17 : (out <> 0)) (PreH18 : (data = out_data_2)) (PreH19 : (0 <= x)) (PreH20 : ((x + 1 ) < n_pre)) (PreH21 : (0 <= y)) (PreH22 : (y < n_pre)) (PreH23 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH24 : (checked_neighbor_min_129 rows n_pre x y 1 min )) (PreH25 : ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n_pre)) (PreH26 : (cell = (Znth (y) ((Znth ((x + 1 )) (rows) ((@nil Z)))) (0)))) ,
  (IntPtrArray2.missing_i grid_pre n_pre (x + 1 ) row_ptr rows )
  **  (((grid_pre + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.missing_i row_ptr y 0 n_pre (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  (((row_ptr + (y * sizeof(INT) ) )) # Int  |-> cell)
  **  (IntArray.undef_full data k_pre )
|--
  “ (checked_neighbor_min_129 rows n_pre x y 2 cell ) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
  &&  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
).

Definition minPath_entail_wit_13_3_split_goal_1 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (row_ptr: Z) (cell: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (cell <= INT_MAX)) (PreH2 : (cell >= INT_MIN)) (PreH3 : (cell < min)) (PreH4 : (2 <= n_pre)) (PreH5 : (n_pre <= 100)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre < INT_MAX)) (PreH8 : ((n_pre * n_pre ) < INT_MAX)) (PreH9 : ((Zlength (rows)) = n_pre)) (PreH10 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH11 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH12 : (0 <= one_x)) (PreH13 : (one_x < n_pre)) (PreH14 : (0 <= one_y)) (PreH15 : (one_y < n_pre)) (PreH16 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH17 : (out <> 0)) (PreH18 : (data = out_data_2)) (PreH19 : (0 <= x)) (PreH20 : ((x + 1 ) < n_pre)) (PreH21 : (0 <= y)) (PreH22 : (y < n_pre)) (PreH23 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH24 : (checked_neighbor_min_129 rows n_pre x y 1 min )) (PreH25 : ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n_pre)) (PreH26 : (cell = (Znth (y) ((Znth ((x + 1 )) (rows) ((@nil Z)))) (0)))) ,
  (IntPtrArray2.missing_i grid_pre n_pre (x + 1 ) row_ptr rows )
  **  (((grid_pre + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.missing_i row_ptr y 0 n_pre (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  (((row_ptr + (y * sizeof(INT) ) )) # Int  |-> cell)
  **  (IntArray.undef_full data k_pre )
|--
  “ (checked_neighbor_min_129 rows n_pre x y 2 cell ) ”
.

Definition minPath_entail_wit_13_3_split_goal_2 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (row_ptr: Z) (cell: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (cell <= INT_MAX)) (PreH2 : (cell >= INT_MIN)) (PreH3 : (cell < min)) (PreH4 : (2 <= n_pre)) (PreH5 : (n_pre <= 100)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre < INT_MAX)) (PreH8 : ((n_pre * n_pre ) < INT_MAX)) (PreH9 : ((Zlength (rows)) = n_pre)) (PreH10 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH11 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH12 : (0 <= one_x)) (PreH13 : (one_x < n_pre)) (PreH14 : (0 <= one_y)) (PreH15 : (one_y < n_pre)) (PreH16 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH17 : (out <> 0)) (PreH18 : (data = out_data_2)) (PreH19 : (0 <= x)) (PreH20 : ((x + 1 ) < n_pre)) (PreH21 : (0 <= y)) (PreH22 : (y < n_pre)) (PreH23 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH24 : (checked_neighbor_min_129 rows n_pre x y 1 min )) (PreH25 : ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n_pre)) (PreH26 : (cell = (Znth (y) ((Znth ((x + 1 )) (rows) ((@nil Z)))) (0)))) ,
  (IntPtrArray2.missing_i grid_pre n_pre (x + 1 ) row_ptr rows )
  **  (((grid_pre + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.missing_i row_ptr y 0 n_pre (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  (((row_ptr + (y * sizeof(INT) ) )) # Int  |-> cell)
  **  (IntArray.undef_full data k_pre )
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
.

Definition minPath_entail_wit_13_3_split_goal_spatial := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (row_ptr: Z) (cell: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (cell <= INT_MAX)) (PreH2 : (cell >= INT_MIN)) (PreH3 : (cell < min)) (PreH4 : (2 <= n_pre)) (PreH5 : (n_pre <= 100)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre < INT_MAX)) (PreH8 : ((n_pre * n_pre ) < INT_MAX)) (PreH9 : ((Zlength (rows)) = n_pre)) (PreH10 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH11 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH12 : (0 <= one_x)) (PreH13 : (one_x < n_pre)) (PreH14 : (0 <= one_y)) (PreH15 : (one_y < n_pre)) (PreH16 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH17 : (out <> 0)) (PreH18 : (data = out_data_2)) (PreH19 : (0 <= x)) (PreH20 : ((x + 1 ) < n_pre)) (PreH21 : (0 <= y)) (PreH22 : (y < n_pre)) (PreH23 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH24 : (checked_neighbor_min_129 rows n_pre x y 1 min )) (PreH25 : ((Zlength ((Znth ((x + 1 )) (rows) ((@nil Z))))) = n_pre)) (PreH26 : (cell = (Znth (y) ((Znth ((x + 1 )) (rows) ((@nil Z)))) (0)))) ,
  (IntPtrArray2.missing_i grid_pre n_pre (x + 1 ) row_ptr rows )
  **  (((grid_pre + ((x + 1 ) * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.missing_i row_ptr y 0 n_pre (Znth ((x + 1 )) (rows) ((@nil Z))) )
  **  (((row_ptr + (y * sizeof(INT) ) )) # Int  |-> cell)
  **  (IntArray.undef_full data k_pre )
|--
  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
.

Definition minPath_entail_wit_14 := 
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (out: Z) (data: Z) (out_data_2: Z) (y: Z) (x: Z) (min: Z)  __default__List_Z (PreH1 : (y > 0)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 100)) (PreH4 : (1 <= k_pre)) (PreH5 : (k_pre < INT_MAX)) (PreH6 : ((n_pre * n_pre ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n_pre)) (PreH8 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH9 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH10 : (0 <= one_x)) (PreH11 : (one_x < n_pre)) (PreH12 : (0 <= one_y)) (PreH13 : (one_y < n_pre)) (PreH14 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH15 : (out <> 0)) (PreH16 : (data = out_data_2)) (PreH17 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH18 : (checked_neighbor_min_129 rows n_pre x y 2 min )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
|--
  EX (row_ptr: Z)  (cell: Z)  (out_data: Z) ,
  “ (2 <= n_pre) ” 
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
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 < y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ (find_one_state_129 rows n_pre n_pre 0 x y ) ” 
  &&  “ (checked_neighbor_min_129 rows n_pre x y 2 min ) ” 
  &&  “ ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n_pre) ” 
  &&  “ (cell = (Znth ((y - 1 )) ((Znth (x) (rows) ((@nil Z)))) (0))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.missing_i row_ptr (y - 1 ) 0 n_pre (Znth (x) (rows) ((@nil Z))) )
  **  (((row_ptr + ((y - 1 ) * sizeof(INT) ) )) # Int  |-> cell)
  **  (IntArray.undef_full data k_pre )
) \/
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (out: Z) (data: Z) (out_data_2: Z) (y: Z) (x: Z) (min: Z)  __default__List_Z (PreH1 : (y > 0)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 100)) (PreH4 : (1 <= k_pre)) (PreH5 : (k_pre < INT_MAX)) (PreH6 : ((n_pre * n_pre ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n_pre)) (PreH8 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH9 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH10 : (0 <= one_x)) (PreH11 : (one_x < n_pre)) (PreH12 : (0 <= one_y)) (PreH13 : (one_y < n_pre)) (PreH14 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH15 : (out <> 0)) (PreH16 : (data = out_data_2)) (PreH17 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH18 : (checked_neighbor_min_129 rows n_pre x y 2 min )) ,
  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
|--
  EX (row_ptr: Z) ,
  “ (2 <= n_pre) ” 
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
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data_2) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 < y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ (find_one_state_129 rows n_pre n_pre 0 x y ) ” 
  &&  “ (checked_neighbor_min_129 rows n_pre x y 2 min ) ” 
  &&  “ ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n_pre) ”
  &&  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.missing_i row_ptr (y - 1 ) 0 n_pre (Znth (x) (rows) ((@nil Z))) )
  **  (((row_ptr + ((y - 1 ) * sizeof(INT) ) )) # Int  |-> (Znth ((y - 1 )) ((Znth (x) (rows) ((@nil Z)))) (0)))
  **  (IntArray.undef_full data k_pre )
).

Definition minPath_entail_wit_15_1 := 
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (out: Z) (data: Z) (out_data_2: Z) (y: Z) (x: Z) (min: Z)  __default__List_Z (PreH1 : (y <= 0)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 100)) (PreH4 : (1 <= k_pre)) (PreH5 : (k_pre < INT_MAX)) (PreH6 : ((n_pre * n_pre ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n_pre)) (PreH8 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH9 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH10 : (0 <= one_x)) (PreH11 : (one_x < n_pre)) (PreH12 : (0 <= one_y)) (PreH13 : (one_y < n_pre)) (PreH14 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH15 : (out <> 0)) (PreH16 : (data = out_data_2)) (PreH17 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH18 : (checked_neighbor_min_129 rows n_pre x y 2 min )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
|--
  EX (out_data: Z) ,
  “ (2 <= n_pre) ” 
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
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (find_one_state_129 rows n_pre n_pre 0 x y ) ” 
  &&  “ (checked_neighbor_min_129 rows n_pre x y 3 min ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
) \/
(
forall (k_pre: Z) (n_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (out: Z) (data: Z) (out_data_2: Z) (y: Z) (x: Z) (min: Z)  __default__List_Z (PreH1 : (y <= 0)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 100)) (PreH4 : (1 <= k_pre)) (PreH5 : (k_pre < INT_MAX)) (PreH6 : ((n_pre * n_pre ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n_pre)) (PreH8 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH9 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH10 : (0 <= one_x)) (PreH11 : (one_x < n_pre)) (PreH12 : (0 <= one_y)) (PreH13 : (one_y < n_pre)) (PreH14 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH15 : (out <> 0)) (PreH16 : (data = out_data_2)) (PreH17 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH18 : (checked_neighbor_min_129 rows n_pre x y 2 min )) ,
  (IntArray.undef_full data k_pre )
|--
  “ (checked_neighbor_min_129 rows n_pre x y 3 min ) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
  &&  (IntArray.undef_full data k_pre )
).

Definition minPath_entail_wit_15_1_split_goal_1 := 
forall (k_pre: Z) (n_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (out: Z) (data: Z) (out_data_2: Z) (y: Z) (x: Z) (min: Z)  __default__List_Z (PreH1 : (y <= 0)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 100)) (PreH4 : (1 <= k_pre)) (PreH5 : (k_pre < INT_MAX)) (PreH6 : ((n_pre * n_pre ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n_pre)) (PreH8 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH9 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH10 : (0 <= one_x)) (PreH11 : (one_x < n_pre)) (PreH12 : (0 <= one_y)) (PreH13 : (one_y < n_pre)) (PreH14 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH15 : (out <> 0)) (PreH16 : (data = out_data_2)) (PreH17 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH18 : (checked_neighbor_min_129 rows n_pre x y 2 min )) ,
  (IntArray.undef_full data k_pre )
|--
  “ (checked_neighbor_min_129 rows n_pre x y 3 min ) ”
.

Definition minPath_entail_wit_15_1_split_goal_2 := 
forall (k_pre: Z) (n_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (out: Z) (data: Z) (out_data_2: Z) (y: Z) (x: Z) (min: Z)  __default__List_Z (PreH1 : (y <= 0)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 100)) (PreH4 : (1 <= k_pre)) (PreH5 : (k_pre < INT_MAX)) (PreH6 : ((n_pre * n_pre ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n_pre)) (PreH8 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH9 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH10 : (0 <= one_x)) (PreH11 : (one_x < n_pre)) (PreH12 : (0 <= one_y)) (PreH13 : (one_y < n_pre)) (PreH14 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH15 : (out <> 0)) (PreH16 : (data = out_data_2)) (PreH17 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH18 : (checked_neighbor_min_129 rows n_pre x y 2 min )) ,
  (IntArray.undef_full data k_pre )
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
.

Definition minPath_entail_wit_15_1_split_goal_spatial := 
forall (k_pre: Z) (n_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (out: Z) (data: Z) (out_data_2: Z) (y: Z) (x: Z) (min: Z)  __default__List_Z (PreH1 : (y <= 0)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 100)) (PreH4 : (1 <= k_pre)) (PreH5 : (k_pre < INT_MAX)) (PreH6 : ((n_pre * n_pre ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n_pre)) (PreH8 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH9 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH10 : (0 <= one_x)) (PreH11 : (one_x < n_pre)) (PreH12 : (0 <= one_y)) (PreH13 : (one_y < n_pre)) (PreH14 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH15 : (out <> 0)) (PreH16 : (data = out_data_2)) (PreH17 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH18 : (checked_neighbor_min_129 rows n_pre x y 2 min )) ,
  (IntArray.undef_full data k_pre )
|--
  (IntArray.undef_full data k_pre )
.

Definition minPath_entail_wit_15_2 := 
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (row_ptr: Z) (cell: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (cell >= min)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 100)) (PreH4 : (1 <= k_pre)) (PreH5 : (k_pre < INT_MAX)) (PreH6 : ((n_pre * n_pre ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n_pre)) (PreH8 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH9 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH10 : (0 <= one_x)) (PreH11 : (one_x < n_pre)) (PreH12 : (0 <= one_y)) (PreH13 : (one_y < n_pre)) (PreH14 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH15 : (out <> 0)) (PreH16 : (data = out_data_2)) (PreH17 : (0 <= x)) (PreH18 : (x < n_pre)) (PreH19 : (0 < y)) (PreH20 : (y < n_pre)) (PreH21 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH22 : (checked_neighbor_min_129 rows n_pre x y 2 min )) (PreH23 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n_pre)) (PreH24 : (cell = (Znth ((y - 1 )) ((Znth (x) (rows) ((@nil Z)))) (0)))) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.missing_i row_ptr (y - 1 ) 0 n_pre (Znth (x) (rows) ((@nil Z))) )
  **  (((row_ptr + ((y - 1 ) * sizeof(INT) ) )) # Int  |-> cell)
  **  (IntArray.undef_full data k_pre )
|--
  EX (out_data: Z) ,
  “ (2 <= n_pre) ” 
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
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (find_one_state_129 rows n_pre n_pre 0 x y ) ” 
  &&  “ (checked_neighbor_min_129 rows n_pre x y 3 min ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
) \/
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (row_ptr: Z) (cell: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (cell <= INT_MAX)) (PreH2 : (cell >= INT_MIN)) (PreH3 : (cell >= min)) (PreH4 : (2 <= n_pre)) (PreH5 : (n_pre <= 100)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre < INT_MAX)) (PreH8 : ((n_pre * n_pre ) < INT_MAX)) (PreH9 : ((Zlength (rows)) = n_pre)) (PreH10 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH11 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH12 : (0 <= one_x)) (PreH13 : (one_x < n_pre)) (PreH14 : (0 <= one_y)) (PreH15 : (one_y < n_pre)) (PreH16 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH17 : (out <> 0)) (PreH18 : (data = out_data_2)) (PreH19 : (0 <= x)) (PreH20 : (x < n_pre)) (PreH21 : (0 < y)) (PreH22 : (y < n_pre)) (PreH23 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH24 : (checked_neighbor_min_129 rows n_pre x y 2 min )) (PreH25 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n_pre)) (PreH26 : (cell = (Znth ((y - 1 )) ((Znth (x) (rows) ((@nil Z)))) (0)))) ,
  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.missing_i row_ptr (y - 1 ) 0 n_pre (Znth (x) (rows) ((@nil Z))) )
  **  (((row_ptr + ((y - 1 ) * sizeof(INT) ) )) # Int  |-> cell)
  **  (IntArray.undef_full data k_pre )
|--
  “ (checked_neighbor_min_129 rows n_pre x y 3 min ) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
  &&  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
).

Definition minPath_entail_wit_15_2_split_goal_1 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (row_ptr: Z) (cell: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (cell <= INT_MAX)) (PreH2 : (cell >= INT_MIN)) (PreH3 : (cell >= min)) (PreH4 : (2 <= n_pre)) (PreH5 : (n_pre <= 100)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre < INT_MAX)) (PreH8 : ((n_pre * n_pre ) < INT_MAX)) (PreH9 : ((Zlength (rows)) = n_pre)) (PreH10 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH11 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH12 : (0 <= one_x)) (PreH13 : (one_x < n_pre)) (PreH14 : (0 <= one_y)) (PreH15 : (one_y < n_pre)) (PreH16 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH17 : (out <> 0)) (PreH18 : (data = out_data_2)) (PreH19 : (0 <= x)) (PreH20 : (x < n_pre)) (PreH21 : (0 < y)) (PreH22 : (y < n_pre)) (PreH23 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH24 : (checked_neighbor_min_129 rows n_pre x y 2 min )) (PreH25 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n_pre)) (PreH26 : (cell = (Znth ((y - 1 )) ((Znth (x) (rows) ((@nil Z)))) (0)))) ,
  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.missing_i row_ptr (y - 1 ) 0 n_pre (Znth (x) (rows) ((@nil Z))) )
  **  (((row_ptr + ((y - 1 ) * sizeof(INT) ) )) # Int  |-> cell)
  **  (IntArray.undef_full data k_pre )
|--
  “ (checked_neighbor_min_129 rows n_pre x y 3 min ) ”
.

Definition minPath_entail_wit_15_2_split_goal_2 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (row_ptr: Z) (cell: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (cell <= INT_MAX)) (PreH2 : (cell >= INT_MIN)) (PreH3 : (cell >= min)) (PreH4 : (2 <= n_pre)) (PreH5 : (n_pre <= 100)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre < INT_MAX)) (PreH8 : ((n_pre * n_pre ) < INT_MAX)) (PreH9 : ((Zlength (rows)) = n_pre)) (PreH10 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH11 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH12 : (0 <= one_x)) (PreH13 : (one_x < n_pre)) (PreH14 : (0 <= one_y)) (PreH15 : (one_y < n_pre)) (PreH16 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH17 : (out <> 0)) (PreH18 : (data = out_data_2)) (PreH19 : (0 <= x)) (PreH20 : (x < n_pre)) (PreH21 : (0 < y)) (PreH22 : (y < n_pre)) (PreH23 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH24 : (checked_neighbor_min_129 rows n_pre x y 2 min )) (PreH25 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n_pre)) (PreH26 : (cell = (Znth ((y - 1 )) ((Znth (x) (rows) ((@nil Z)))) (0)))) ,
  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.missing_i row_ptr (y - 1 ) 0 n_pre (Znth (x) (rows) ((@nil Z))) )
  **  (((row_ptr + ((y - 1 ) * sizeof(INT) ) )) # Int  |-> cell)
  **  (IntArray.undef_full data k_pre )
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
.

Definition minPath_entail_wit_15_2_split_goal_spatial := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (row_ptr: Z) (cell: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (cell <= INT_MAX)) (PreH2 : (cell >= INT_MIN)) (PreH3 : (cell >= min)) (PreH4 : (2 <= n_pre)) (PreH5 : (n_pre <= 100)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre < INT_MAX)) (PreH8 : ((n_pre * n_pre ) < INT_MAX)) (PreH9 : ((Zlength (rows)) = n_pre)) (PreH10 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH11 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH12 : (0 <= one_x)) (PreH13 : (one_x < n_pre)) (PreH14 : (0 <= one_y)) (PreH15 : (one_y < n_pre)) (PreH16 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH17 : (out <> 0)) (PreH18 : (data = out_data_2)) (PreH19 : (0 <= x)) (PreH20 : (x < n_pre)) (PreH21 : (0 < y)) (PreH22 : (y < n_pre)) (PreH23 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH24 : (checked_neighbor_min_129 rows n_pre x y 2 min )) (PreH25 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n_pre)) (PreH26 : (cell = (Znth ((y - 1 )) ((Znth (x) (rows) ((@nil Z)))) (0)))) ,
  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.missing_i row_ptr (y - 1 ) 0 n_pre (Znth (x) (rows) ((@nil Z))) )
  **  (((row_ptr + ((y - 1 ) * sizeof(INT) ) )) # Int  |-> cell)
  **  (IntArray.undef_full data k_pre )
|--
  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
.

Definition minPath_entail_wit_15_3 := 
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (row_ptr: Z) (cell: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (cell < min)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 100)) (PreH4 : (1 <= k_pre)) (PreH5 : (k_pre < INT_MAX)) (PreH6 : ((n_pre * n_pre ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n_pre)) (PreH8 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH9 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH10 : (0 <= one_x)) (PreH11 : (one_x < n_pre)) (PreH12 : (0 <= one_y)) (PreH13 : (one_y < n_pre)) (PreH14 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH15 : (out <> 0)) (PreH16 : (data = out_data_2)) (PreH17 : (0 <= x)) (PreH18 : (x < n_pre)) (PreH19 : (0 < y)) (PreH20 : (y < n_pre)) (PreH21 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH22 : (checked_neighbor_min_129 rows n_pre x y 2 min )) (PreH23 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n_pre)) (PreH24 : (cell = (Znth ((y - 1 )) ((Znth (x) (rows) ((@nil Z)))) (0)))) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.missing_i row_ptr (y - 1 ) 0 n_pre (Znth (x) (rows) ((@nil Z))) )
  **  (((row_ptr + ((y - 1 ) * sizeof(INT) ) )) # Int  |-> cell)
  **  (IntArray.undef_full data k_pre )
|--
  EX (out_data: Z) ,
  “ (2 <= n_pre) ” 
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
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (find_one_state_129 rows n_pre n_pre 0 x y ) ” 
  &&  “ (checked_neighbor_min_129 rows n_pre x y 3 cell ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
) \/
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (row_ptr: Z) (cell: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (cell <= INT_MAX)) (PreH2 : (cell >= INT_MIN)) (PreH3 : (cell < min)) (PreH4 : (2 <= n_pre)) (PreH5 : (n_pre <= 100)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre < INT_MAX)) (PreH8 : ((n_pre * n_pre ) < INT_MAX)) (PreH9 : ((Zlength (rows)) = n_pre)) (PreH10 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH11 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH12 : (0 <= one_x)) (PreH13 : (one_x < n_pre)) (PreH14 : (0 <= one_y)) (PreH15 : (one_y < n_pre)) (PreH16 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH17 : (out <> 0)) (PreH18 : (data = out_data_2)) (PreH19 : (0 <= x)) (PreH20 : (x < n_pre)) (PreH21 : (0 < y)) (PreH22 : (y < n_pre)) (PreH23 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH24 : (checked_neighbor_min_129 rows n_pre x y 2 min )) (PreH25 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n_pre)) (PreH26 : (cell = (Znth ((y - 1 )) ((Znth (x) (rows) ((@nil Z)))) (0)))) ,
  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.missing_i row_ptr (y - 1 ) 0 n_pre (Znth (x) (rows) ((@nil Z))) )
  **  (((row_ptr + ((y - 1 ) * sizeof(INT) ) )) # Int  |-> cell)
  **  (IntArray.undef_full data k_pre )
|--
  “ (checked_neighbor_min_129 rows n_pre x y 3 cell ) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
  &&  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
).

Definition minPath_entail_wit_15_3_split_goal_1 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (row_ptr: Z) (cell: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (cell <= INT_MAX)) (PreH2 : (cell >= INT_MIN)) (PreH3 : (cell < min)) (PreH4 : (2 <= n_pre)) (PreH5 : (n_pre <= 100)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre < INT_MAX)) (PreH8 : ((n_pre * n_pre ) < INT_MAX)) (PreH9 : ((Zlength (rows)) = n_pre)) (PreH10 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH11 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH12 : (0 <= one_x)) (PreH13 : (one_x < n_pre)) (PreH14 : (0 <= one_y)) (PreH15 : (one_y < n_pre)) (PreH16 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH17 : (out <> 0)) (PreH18 : (data = out_data_2)) (PreH19 : (0 <= x)) (PreH20 : (x < n_pre)) (PreH21 : (0 < y)) (PreH22 : (y < n_pre)) (PreH23 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH24 : (checked_neighbor_min_129 rows n_pre x y 2 min )) (PreH25 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n_pre)) (PreH26 : (cell = (Znth ((y - 1 )) ((Znth (x) (rows) ((@nil Z)))) (0)))) ,
  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.missing_i row_ptr (y - 1 ) 0 n_pre (Znth (x) (rows) ((@nil Z))) )
  **  (((row_ptr + ((y - 1 ) * sizeof(INT) ) )) # Int  |-> cell)
  **  (IntArray.undef_full data k_pre )
|--
  “ (checked_neighbor_min_129 rows n_pre x y 3 cell ) ”
.

Definition minPath_entail_wit_15_3_split_goal_2 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (row_ptr: Z) (cell: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (cell <= INT_MAX)) (PreH2 : (cell >= INT_MIN)) (PreH3 : (cell < min)) (PreH4 : (2 <= n_pre)) (PreH5 : (n_pre <= 100)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre < INT_MAX)) (PreH8 : ((n_pre * n_pre ) < INT_MAX)) (PreH9 : ((Zlength (rows)) = n_pre)) (PreH10 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH11 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH12 : (0 <= one_x)) (PreH13 : (one_x < n_pre)) (PreH14 : (0 <= one_y)) (PreH15 : (one_y < n_pre)) (PreH16 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH17 : (out <> 0)) (PreH18 : (data = out_data_2)) (PreH19 : (0 <= x)) (PreH20 : (x < n_pre)) (PreH21 : (0 < y)) (PreH22 : (y < n_pre)) (PreH23 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH24 : (checked_neighbor_min_129 rows n_pre x y 2 min )) (PreH25 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n_pre)) (PreH26 : (cell = (Znth ((y - 1 )) ((Znth (x) (rows) ((@nil Z)))) (0)))) ,
  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.missing_i row_ptr (y - 1 ) 0 n_pre (Znth (x) (rows) ((@nil Z))) )
  **  (((row_ptr + ((y - 1 ) * sizeof(INT) ) )) # Int  |-> cell)
  **  (IntArray.undef_full data k_pre )
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
.

Definition minPath_entail_wit_15_3_split_goal_spatial := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (row_ptr: Z) (cell: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (cell <= INT_MAX)) (PreH2 : (cell >= INT_MIN)) (PreH3 : (cell < min)) (PreH4 : (2 <= n_pre)) (PreH5 : (n_pre <= 100)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre < INT_MAX)) (PreH8 : ((n_pre * n_pre ) < INT_MAX)) (PreH9 : ((Zlength (rows)) = n_pre)) (PreH10 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH11 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH12 : (0 <= one_x)) (PreH13 : (one_x < n_pre)) (PreH14 : (0 <= one_y)) (PreH15 : (one_y < n_pre)) (PreH16 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH17 : (out <> 0)) (PreH18 : (data = out_data_2)) (PreH19 : (0 <= x)) (PreH20 : (x < n_pre)) (PreH21 : (0 < y)) (PreH22 : (y < n_pre)) (PreH23 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH24 : (checked_neighbor_min_129 rows n_pre x y 2 min )) (PreH25 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n_pre)) (PreH26 : (cell = (Znth ((y - 1 )) ((Znth (x) (rows) ((@nil Z)))) (0)))) ,
  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.missing_i row_ptr (y - 1 ) 0 n_pre (Znth (x) (rows) ((@nil Z))) )
  **  (((row_ptr + ((y - 1 ) * sizeof(INT) ) )) # Int  |-> cell)
  **  (IntArray.undef_full data k_pre )
|--
  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
.

Definition minPath_entail_wit_16 := 
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (out: Z) (data: Z) (out_data_2: Z) (y: Z) (x: Z) (min: Z)  __default__List_Z (PreH1 : (y < (n_pre - 1 ))) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 100)) (PreH4 : (1 <= k_pre)) (PreH5 : (k_pre < INT_MAX)) (PreH6 : ((n_pre * n_pre ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n_pre)) (PreH8 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH9 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH10 : (0 <= one_x)) (PreH11 : (one_x < n_pre)) (PreH12 : (0 <= one_y)) (PreH13 : (one_y < n_pre)) (PreH14 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH15 : (out <> 0)) (PreH16 : (data = out_data_2)) (PreH17 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH18 : (checked_neighbor_min_129 rows n_pre x y 3 min )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
|--
  EX (row_ptr: Z)  (cell: Z)  (out_data: Z) ,
  “ (2 <= n_pre) ” 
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
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= y) ” 
  &&  “ ((y + 1 ) < n_pre) ” 
  &&  “ (find_one_state_129 rows n_pre n_pre 0 x y ) ” 
  &&  “ (checked_neighbor_min_129 rows n_pre x y 3 min ) ” 
  &&  “ ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n_pre) ” 
  &&  “ (cell = (Znth ((y + 1 )) ((Znth (x) (rows) ((@nil Z)))) (0))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.missing_i row_ptr (y + 1 ) 0 n_pre (Znth (x) (rows) ((@nil Z))) )
  **  (((row_ptr + ((y + 1 ) * sizeof(INT) ) )) # Int  |-> cell)
  **  (IntArray.undef_full data k_pre )
) \/
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (out: Z) (data: Z) (out_data_2: Z) (y: Z) (x: Z) (min: Z)  __default__List_Z (PreH1 : (y < (n_pre - 1 ))) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 100)) (PreH4 : (1 <= k_pre)) (PreH5 : (k_pre < INT_MAX)) (PreH6 : ((n_pre * n_pre ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n_pre)) (PreH8 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH9 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH10 : (0 <= one_x)) (PreH11 : (one_x < n_pre)) (PreH12 : (0 <= one_y)) (PreH13 : (one_y < n_pre)) (PreH14 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH15 : (out <> 0)) (PreH16 : (data = out_data_2)) (PreH17 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH18 : (checked_neighbor_min_129 rows n_pre x y 3 min )) ,
  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
|--
  EX (row_ptr: Z) ,
  “ (2 <= n_pre) ” 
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
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data_2) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= y) ” 
  &&  “ ((y + 1 ) < n_pre) ” 
  &&  “ (find_one_state_129 rows n_pre n_pre 0 x y ) ” 
  &&  “ (checked_neighbor_min_129 rows n_pre x y 3 min ) ” 
  &&  “ ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n_pre) ”
  &&  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.missing_i row_ptr (y + 1 ) 0 n_pre (Znth (x) (rows) ((@nil Z))) )
  **  (((row_ptr + ((y + 1 ) * sizeof(INT) ) )) # Int  |-> (Znth ((y + 1 )) ((Znth (x) (rows) ((@nil Z)))) (0)))
  **  (IntArray.undef_full data k_pre )
).

Definition minPath_entail_wit_17_1 := 
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (out: Z) (data: Z) (out_data_2: Z) (y: Z) (x: Z) (min: Z)  __default__List_Z (PreH1 : (y >= (n_pre - 1 ))) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 100)) (PreH4 : (1 <= k_pre)) (PreH5 : (k_pre < INT_MAX)) (PreH6 : ((n_pre * n_pre ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n_pre)) (PreH8 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH9 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH10 : (0 <= one_x)) (PreH11 : (one_x < n_pre)) (PreH12 : (0 <= one_y)) (PreH13 : (one_y < n_pre)) (PreH14 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH15 : (out <> 0)) (PreH16 : (data = out_data_2)) (PreH17 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH18 : (checked_neighbor_min_129 rows n_pre x y 3 min )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
|--
  EX (out_data: Z) ,
  “ (2 <= n_pre) ” 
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
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (min_neighbor_state_129 rows n_pre x y min ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
) \/
(
forall (k_pre: Z) (n_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (out: Z) (data: Z) (out_data_2: Z) (y: Z) (x: Z) (min: Z)  __default__List_Z (PreH1 : (y >= (n_pre - 1 ))) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 100)) (PreH4 : (1 <= k_pre)) (PreH5 : (k_pre < INT_MAX)) (PreH6 : ((n_pre * n_pre ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n_pre)) (PreH8 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH9 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH10 : (0 <= one_x)) (PreH11 : (one_x < n_pre)) (PreH12 : (0 <= one_y)) (PreH13 : (one_y < n_pre)) (PreH14 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH15 : (out <> 0)) (PreH16 : (data = out_data_2)) (PreH17 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH18 : (checked_neighbor_min_129 rows n_pre x y 3 min )) ,
  (IntArray.undef_full data k_pre )
|--
  “ (min_neighbor_state_129 rows n_pre x y min ) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
  &&  (IntArray.undef_full data k_pre )
).

Definition minPath_entail_wit_17_1_split_goal_1 := 
forall (k_pre: Z) (n_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (out: Z) (data: Z) (out_data_2: Z) (y: Z) (x: Z) (min: Z)  __default__List_Z (PreH1 : (y >= (n_pre - 1 ))) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 100)) (PreH4 : (1 <= k_pre)) (PreH5 : (k_pre < INT_MAX)) (PreH6 : ((n_pre * n_pre ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n_pre)) (PreH8 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH9 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH10 : (0 <= one_x)) (PreH11 : (one_x < n_pre)) (PreH12 : (0 <= one_y)) (PreH13 : (one_y < n_pre)) (PreH14 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH15 : (out <> 0)) (PreH16 : (data = out_data_2)) (PreH17 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH18 : (checked_neighbor_min_129 rows n_pre x y 3 min )) ,
  (IntArray.undef_full data k_pre )
|--
  “ (min_neighbor_state_129 rows n_pre x y min ) ”
.

Definition minPath_entail_wit_17_1_split_goal_2 := 
forall (k_pre: Z) (n_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (out: Z) (data: Z) (out_data_2: Z) (y: Z) (x: Z) (min: Z)  __default__List_Z (PreH1 : (y >= (n_pre - 1 ))) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 100)) (PreH4 : (1 <= k_pre)) (PreH5 : (k_pre < INT_MAX)) (PreH6 : ((n_pre * n_pre ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n_pre)) (PreH8 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH9 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH10 : (0 <= one_x)) (PreH11 : (one_x < n_pre)) (PreH12 : (0 <= one_y)) (PreH13 : (one_y < n_pre)) (PreH14 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH15 : (out <> 0)) (PreH16 : (data = out_data_2)) (PreH17 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH18 : (checked_neighbor_min_129 rows n_pre x y 3 min )) ,
  (IntArray.undef_full data k_pre )
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
.

Definition minPath_entail_wit_17_1_split_goal_spatial := 
forall (k_pre: Z) (n_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (out: Z) (data: Z) (out_data_2: Z) (y: Z) (x: Z) (min: Z)  __default__List_Z (PreH1 : (y >= (n_pre - 1 ))) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 100)) (PreH4 : (1 <= k_pre)) (PreH5 : (k_pre < INT_MAX)) (PreH6 : ((n_pre * n_pre ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n_pre)) (PreH8 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH9 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH10 : (0 <= one_x)) (PreH11 : (one_x < n_pre)) (PreH12 : (0 <= one_y)) (PreH13 : (one_y < n_pre)) (PreH14 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH15 : (out <> 0)) (PreH16 : (data = out_data_2)) (PreH17 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH18 : (checked_neighbor_min_129 rows n_pre x y 3 min )) ,
  (IntArray.undef_full data k_pre )
|--
  (IntArray.undef_full data k_pre )
.

Definition minPath_entail_wit_17_2 := 
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (row_ptr: Z) (cell: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (cell >= min)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 100)) (PreH4 : (1 <= k_pre)) (PreH5 : (k_pre < INT_MAX)) (PreH6 : ((n_pre * n_pre ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n_pre)) (PreH8 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH9 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH10 : (0 <= one_x)) (PreH11 : (one_x < n_pre)) (PreH12 : (0 <= one_y)) (PreH13 : (one_y < n_pre)) (PreH14 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH15 : (out <> 0)) (PreH16 : (data = out_data_2)) (PreH17 : (0 <= x)) (PreH18 : (x < n_pre)) (PreH19 : (0 <= y)) (PreH20 : ((y + 1 ) < n_pre)) (PreH21 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH22 : (checked_neighbor_min_129 rows n_pre x y 3 min )) (PreH23 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n_pre)) (PreH24 : (cell = (Znth ((y + 1 )) ((Znth (x) (rows) ((@nil Z)))) (0)))) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.missing_i row_ptr (y + 1 ) 0 n_pre (Znth (x) (rows) ((@nil Z))) )
  **  (((row_ptr + ((y + 1 ) * sizeof(INT) ) )) # Int  |-> cell)
  **  (IntArray.undef_full data k_pre )
|--
  EX (out_data: Z) ,
  “ (2 <= n_pre) ” 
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
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (min_neighbor_state_129 rows n_pre x y min ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
) \/
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (row_ptr: Z) (cell: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (cell <= INT_MAX)) (PreH2 : (cell >= INT_MIN)) (PreH3 : (cell >= min)) (PreH4 : (2 <= n_pre)) (PreH5 : (n_pre <= 100)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre < INT_MAX)) (PreH8 : ((n_pre * n_pre ) < INT_MAX)) (PreH9 : ((Zlength (rows)) = n_pre)) (PreH10 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH11 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH12 : (0 <= one_x)) (PreH13 : (one_x < n_pre)) (PreH14 : (0 <= one_y)) (PreH15 : (one_y < n_pre)) (PreH16 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH17 : (out <> 0)) (PreH18 : (data = out_data_2)) (PreH19 : (0 <= x)) (PreH20 : (x < n_pre)) (PreH21 : (0 <= y)) (PreH22 : ((y + 1 ) < n_pre)) (PreH23 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH24 : (checked_neighbor_min_129 rows n_pre x y 3 min )) (PreH25 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n_pre)) (PreH26 : (cell = (Znth ((y + 1 )) ((Znth (x) (rows) ((@nil Z)))) (0)))) ,
  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.missing_i row_ptr (y + 1 ) 0 n_pre (Znth (x) (rows) ((@nil Z))) )
  **  (((row_ptr + ((y + 1 ) * sizeof(INT) ) )) # Int  |-> cell)
  **  (IntArray.undef_full data k_pre )
|--
  “ (min_neighbor_state_129 rows n_pre x y min ) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
  &&  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
).

Definition minPath_entail_wit_17_2_split_goal_1 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (row_ptr: Z) (cell: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (cell <= INT_MAX)) (PreH2 : (cell >= INT_MIN)) (PreH3 : (cell >= min)) (PreH4 : (2 <= n_pre)) (PreH5 : (n_pre <= 100)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre < INT_MAX)) (PreH8 : ((n_pre * n_pre ) < INT_MAX)) (PreH9 : ((Zlength (rows)) = n_pre)) (PreH10 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH11 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH12 : (0 <= one_x)) (PreH13 : (one_x < n_pre)) (PreH14 : (0 <= one_y)) (PreH15 : (one_y < n_pre)) (PreH16 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH17 : (out <> 0)) (PreH18 : (data = out_data_2)) (PreH19 : (0 <= x)) (PreH20 : (x < n_pre)) (PreH21 : (0 <= y)) (PreH22 : ((y + 1 ) < n_pre)) (PreH23 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH24 : (checked_neighbor_min_129 rows n_pre x y 3 min )) (PreH25 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n_pre)) (PreH26 : (cell = (Znth ((y + 1 )) ((Znth (x) (rows) ((@nil Z)))) (0)))) ,
  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.missing_i row_ptr (y + 1 ) 0 n_pre (Znth (x) (rows) ((@nil Z))) )
  **  (((row_ptr + ((y + 1 ) * sizeof(INT) ) )) # Int  |-> cell)
  **  (IntArray.undef_full data k_pre )
|--
  “ (min_neighbor_state_129 rows n_pre x y min ) ”
.

Definition minPath_entail_wit_17_2_split_goal_2 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (row_ptr: Z) (cell: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (cell <= INT_MAX)) (PreH2 : (cell >= INT_MIN)) (PreH3 : (cell >= min)) (PreH4 : (2 <= n_pre)) (PreH5 : (n_pre <= 100)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre < INT_MAX)) (PreH8 : ((n_pre * n_pre ) < INT_MAX)) (PreH9 : ((Zlength (rows)) = n_pre)) (PreH10 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH11 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH12 : (0 <= one_x)) (PreH13 : (one_x < n_pre)) (PreH14 : (0 <= one_y)) (PreH15 : (one_y < n_pre)) (PreH16 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH17 : (out <> 0)) (PreH18 : (data = out_data_2)) (PreH19 : (0 <= x)) (PreH20 : (x < n_pre)) (PreH21 : (0 <= y)) (PreH22 : ((y + 1 ) < n_pre)) (PreH23 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH24 : (checked_neighbor_min_129 rows n_pre x y 3 min )) (PreH25 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n_pre)) (PreH26 : (cell = (Znth ((y + 1 )) ((Znth (x) (rows) ((@nil Z)))) (0)))) ,
  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.missing_i row_ptr (y + 1 ) 0 n_pre (Znth (x) (rows) ((@nil Z))) )
  **  (((row_ptr + ((y + 1 ) * sizeof(INT) ) )) # Int  |-> cell)
  **  (IntArray.undef_full data k_pre )
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
.

Definition minPath_entail_wit_17_2_split_goal_spatial := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (row_ptr: Z) (cell: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (cell <= INT_MAX)) (PreH2 : (cell >= INT_MIN)) (PreH3 : (cell >= min)) (PreH4 : (2 <= n_pre)) (PreH5 : (n_pre <= 100)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre < INT_MAX)) (PreH8 : ((n_pre * n_pre ) < INT_MAX)) (PreH9 : ((Zlength (rows)) = n_pre)) (PreH10 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH11 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH12 : (0 <= one_x)) (PreH13 : (one_x < n_pre)) (PreH14 : (0 <= one_y)) (PreH15 : (one_y < n_pre)) (PreH16 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH17 : (out <> 0)) (PreH18 : (data = out_data_2)) (PreH19 : (0 <= x)) (PreH20 : (x < n_pre)) (PreH21 : (0 <= y)) (PreH22 : ((y + 1 ) < n_pre)) (PreH23 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH24 : (checked_neighbor_min_129 rows n_pre x y 3 min )) (PreH25 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n_pre)) (PreH26 : (cell = (Znth ((y + 1 )) ((Znth (x) (rows) ((@nil Z)))) (0)))) ,
  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.missing_i row_ptr (y + 1 ) 0 n_pre (Znth (x) (rows) ((@nil Z))) )
  **  (((row_ptr + ((y + 1 ) * sizeof(INT) ) )) # Int  |-> cell)
  **  (IntArray.undef_full data k_pre )
|--
  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
.

Definition minPath_entail_wit_17_3 := 
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (row_ptr: Z) (cell: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (cell < min)) (PreH2 : (2 <= n_pre)) (PreH3 : (n_pre <= 100)) (PreH4 : (1 <= k_pre)) (PreH5 : (k_pre < INT_MAX)) (PreH6 : ((n_pre * n_pre ) < INT_MAX)) (PreH7 : ((Zlength (rows)) = n_pre)) (PreH8 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH9 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH10 : (0 <= one_x)) (PreH11 : (one_x < n_pre)) (PreH12 : (0 <= one_y)) (PreH13 : (one_y < n_pre)) (PreH14 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH15 : (out <> 0)) (PreH16 : (data = out_data_2)) (PreH17 : (0 <= x)) (PreH18 : (x < n_pre)) (PreH19 : (0 <= y)) (PreH20 : ((y + 1 ) < n_pre)) (PreH21 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH22 : (checked_neighbor_min_129 rows n_pre x y 3 min )) (PreH23 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n_pre)) (PreH24 : (cell = (Znth ((y + 1 )) ((Znth (x) (rows) ((@nil Z)))) (0)))) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.missing_i row_ptr (y + 1 ) 0 n_pre (Znth (x) (rows) ((@nil Z))) )
  **  (((row_ptr + ((y + 1 ) * sizeof(INT) ) )) # Int  |-> cell)
  **  (IntArray.undef_full data k_pre )
|--
  EX (out_data: Z) ,
  “ (2 <= n_pre) ” 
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
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (min_neighbor_state_129 rows n_pre x y cell ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
) \/
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (row_ptr: Z) (cell: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (cell <= INT_MAX)) (PreH2 : (cell >= INT_MIN)) (PreH3 : (cell < min)) (PreH4 : (2 <= n_pre)) (PreH5 : (n_pre <= 100)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre < INT_MAX)) (PreH8 : ((n_pre * n_pre ) < INT_MAX)) (PreH9 : ((Zlength (rows)) = n_pre)) (PreH10 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH11 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH12 : (0 <= one_x)) (PreH13 : (one_x < n_pre)) (PreH14 : (0 <= one_y)) (PreH15 : (one_y < n_pre)) (PreH16 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH17 : (out <> 0)) (PreH18 : (data = out_data_2)) (PreH19 : (0 <= x)) (PreH20 : (x < n_pre)) (PreH21 : (0 <= y)) (PreH22 : ((y + 1 ) < n_pre)) (PreH23 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH24 : (checked_neighbor_min_129 rows n_pre x y 3 min )) (PreH25 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n_pre)) (PreH26 : (cell = (Znth ((y + 1 )) ((Znth (x) (rows) ((@nil Z)))) (0)))) ,
  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.missing_i row_ptr (y + 1 ) 0 n_pre (Znth (x) (rows) ((@nil Z))) )
  **  (((row_ptr + ((y + 1 ) * sizeof(INT) ) )) # Int  |-> cell)
  **  (IntArray.undef_full data k_pre )
|--
  “ (min_neighbor_state_129 rows n_pre x y cell ) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
  &&  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
).

Definition minPath_entail_wit_17_3_split_goal_1 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (row_ptr: Z) (cell: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (cell <= INT_MAX)) (PreH2 : (cell >= INT_MIN)) (PreH3 : (cell < min)) (PreH4 : (2 <= n_pre)) (PreH5 : (n_pre <= 100)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre < INT_MAX)) (PreH8 : ((n_pre * n_pre ) < INT_MAX)) (PreH9 : ((Zlength (rows)) = n_pre)) (PreH10 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH11 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH12 : (0 <= one_x)) (PreH13 : (one_x < n_pre)) (PreH14 : (0 <= one_y)) (PreH15 : (one_y < n_pre)) (PreH16 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH17 : (out <> 0)) (PreH18 : (data = out_data_2)) (PreH19 : (0 <= x)) (PreH20 : (x < n_pre)) (PreH21 : (0 <= y)) (PreH22 : ((y + 1 ) < n_pre)) (PreH23 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH24 : (checked_neighbor_min_129 rows n_pre x y 3 min )) (PreH25 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n_pre)) (PreH26 : (cell = (Znth ((y + 1 )) ((Znth (x) (rows) ((@nil Z)))) (0)))) ,
  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.missing_i row_ptr (y + 1 ) 0 n_pre (Znth (x) (rows) ((@nil Z))) )
  **  (((row_ptr + ((y + 1 ) * sizeof(INT) ) )) # Int  |-> cell)
  **  (IntArray.undef_full data k_pre )
|--
  “ (min_neighbor_state_129 rows n_pre x y cell ) ”
.

Definition minPath_entail_wit_17_3_split_goal_2 := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (row_ptr: Z) (cell: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (cell <= INT_MAX)) (PreH2 : (cell >= INT_MIN)) (PreH3 : (cell < min)) (PreH4 : (2 <= n_pre)) (PreH5 : (n_pre <= 100)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre < INT_MAX)) (PreH8 : ((n_pre * n_pre ) < INT_MAX)) (PreH9 : ((Zlength (rows)) = n_pre)) (PreH10 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH11 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH12 : (0 <= one_x)) (PreH13 : (one_x < n_pre)) (PreH14 : (0 <= one_y)) (PreH15 : (one_y < n_pre)) (PreH16 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH17 : (out <> 0)) (PreH18 : (data = out_data_2)) (PreH19 : (0 <= x)) (PreH20 : (x < n_pre)) (PreH21 : (0 <= y)) (PreH22 : ((y + 1 ) < n_pre)) (PreH23 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH24 : (checked_neighbor_min_129 rows n_pre x y 3 min )) (PreH25 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n_pre)) (PreH26 : (cell = (Znth ((y + 1 )) ((Znth (x) (rows) ((@nil Z)))) (0)))) ,
  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.missing_i row_ptr (y + 1 ) 0 n_pre (Znth (x) (rows) ((@nil Z))) )
  **  (((row_ptr + ((y + 1 ) * sizeof(INT) ) )) # Int  |-> cell)
  **  (IntArray.undef_full data k_pre )
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
.

Definition minPath_entail_wit_17_3_split_goal_spatial := 
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (row_ptr: Z) (cell: Z) (out: Z) (data: Z) (out_data_2: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (cell <= INT_MAX)) (PreH2 : (cell >= INT_MIN)) (PreH3 : (cell < min)) (PreH4 : (2 <= n_pre)) (PreH5 : (n_pre <= 100)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre < INT_MAX)) (PreH8 : ((n_pre * n_pre ) < INT_MAX)) (PreH9 : ((Zlength (rows)) = n_pre)) (PreH10 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH11 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH12 : (0 <= one_x)) (PreH13 : (one_x < n_pre)) (PreH14 : (0 <= one_y)) (PreH15 : (one_y < n_pre)) (PreH16 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH17 : (out <> 0)) (PreH18 : (data = out_data_2)) (PreH19 : (0 <= x)) (PreH20 : (x < n_pre)) (PreH21 : (0 <= y)) (PreH22 : ((y + 1 ) < n_pre)) (PreH23 : (find_one_state_129 rows n_pre n_pre 0 x y )) (PreH24 : (checked_neighbor_min_129 rows n_pre x y 3 min )) (PreH25 : ((Zlength ((Znth (x) (rows) ((@nil Z))))) = n_pre)) (PreH26 : (cell = (Znth ((y + 1 )) ((Znth (x) (rows) ((@nil Z)))) (0)))) ,
  (IntPtrArray2.missing_i grid_pre n_pre x row_ptr rows )
  **  (((grid_pre + (x * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.missing_i row_ptr (y + 1 ) 0 n_pre (Znth (x) (rows) ((@nil Z))) )
  **  (((row_ptr + ((y + 1 ) * sizeof(INT) ) )) # Int  |-> cell)
  **  (IntArray.undef_full data k_pre )
|--
  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
.

Definition minPath_entail_wit_18 := 
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (out: Z) (data: Z) (out_data_2: Z) (min: Z) (y: Z) (x: Z)  __default__List_Z (PreH1 : (2 <= n_pre)) (PreH2 : (n_pre <= 100)) (PreH3 : (1 <= k_pre)) (PreH4 : (k_pre < INT_MAX)) (PreH5 : ((n_pre * n_pre ) < INT_MAX)) (PreH6 : ((Zlength (rows)) = n_pre)) (PreH7 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH8 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH9 : (0 <= one_x)) (PreH10 : (one_x < n_pre)) (PreH11 : (0 <= one_y)) (PreH12 : (one_y < n_pre)) (PreH13 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH14 : (out <> 0)) (PreH15 : (data = out_data_2)) (PreH16 : (min_neighbor_state_129 rows n_pre x y min )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntArray.undef_full data k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
|--
  EX (output_l: (@list Z))  (out_data: Z) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= k_pre) ” 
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
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (min_neighbor_state_129 rows n_pre x y min ) ” 
  &&  “ (output_prefix_129 k_pre min 0 output_l ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntArray.seg data 0 0 output_l )
  **  (IntArray.undef_seg data 0 k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
) \/
(
forall (k_pre: Z) (n_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (out: Z) (data: Z) (out_data_2: Z) (min: Z) (y: Z) (x: Z)  __default__List_Z (PreH1 : (2 <= n_pre)) (PreH2 : (n_pre <= 100)) (PreH3 : (1 <= k_pre)) (PreH4 : (k_pre < INT_MAX)) (PreH5 : ((n_pre * n_pre ) < INT_MAX)) (PreH6 : ((Zlength (rows)) = n_pre)) (PreH7 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH8 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH9 : (0 <= one_x)) (PreH10 : (one_x < n_pre)) (PreH11 : (0 <= one_y)) (PreH12 : (one_y < n_pre)) (PreH13 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH14 : (out <> 0)) (PreH15 : (data = out_data_2)) (PreH16 : (min_neighbor_state_129 rows n_pre x y min )) ,
  TT && emp 
|--
  “ (output_prefix_129 k_pre min 0 (@nil Z) ) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
  &&  emp
).

Definition minPath_entail_wit_18_split_goal_1 := 
forall (k_pre: Z) (n_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (out: Z) (data: Z) (out_data_2: Z) (min: Z) (y: Z) (x: Z)  __default__List_Z (PreH1 : (2 <= n_pre)) (PreH2 : (n_pre <= 100)) (PreH3 : (1 <= k_pre)) (PreH4 : (k_pre < INT_MAX)) (PreH5 : ((n_pre * n_pre ) < INT_MAX)) (PreH6 : ((Zlength (rows)) = n_pre)) (PreH7 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH8 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH9 : (0 <= one_x)) (PreH10 : (one_x < n_pre)) (PreH11 : (0 <= one_y)) (PreH12 : (one_y < n_pre)) (PreH13 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH14 : (out <> 0)) (PreH15 : (data = out_data_2)) (PreH16 : (min_neighbor_state_129 rows n_pre x y min )) ,
  TT && emp 
|--
  “ (output_prefix_129 k_pre min 0 (@nil Z) ) ”
.

Definition minPath_entail_wit_18_split_goal_2 := 
forall (k_pre: Z) (n_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (out: Z) (data: Z) (out_data_2: Z) (min: Z) (y: Z) (x: Z)  __default__List_Z (PreH1 : (2 <= n_pre)) (PreH2 : (n_pre <= 100)) (PreH3 : (1 <= k_pre)) (PreH4 : (k_pre < INT_MAX)) (PreH5 : ((n_pre * n_pre ) < INT_MAX)) (PreH6 : ((Zlength (rows)) = n_pre)) (PreH7 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH8 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH9 : (0 <= one_x)) (PreH10 : (one_x < n_pre)) (PreH11 : (0 <= one_y)) (PreH12 : (one_y < n_pre)) (PreH13 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH14 : (out <> 0)) (PreH15 : (data = out_data_2)) (PreH16 : (min_neighbor_state_129 rows n_pre x y min )) ,
  TT && emp 
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
.

Definition minPath_entail_wit_19 := 
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (output_l_2: (@list Z)) (x: Z) (y: Z) (min: Z) (out_data_2: Z) (data: Z) (out: Z) (t: Z)  __default__List_Z (PreH1 : (t < k_pre)) (PreH2 : (0 <= t)) (PreH3 : (t <= k_pre)) (PreH4 : (2 <= n_pre)) (PreH5 : (n_pre <= 100)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre < INT_MAX)) (PreH8 : ((n_pre * n_pre ) < INT_MAX)) (PreH9 : ((Zlength (rows)) = n_pre)) (PreH10 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH11 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH12 : (0 <= one_x)) (PreH13 : (one_x < n_pre)) (PreH14 : (0 <= one_y)) (PreH15 : (one_y < n_pre)) (PreH16 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH17 : (out <> 0)) (PreH18 : (data = out_data_2)) (PreH19 : (min_neighbor_state_129 rows n_pre x y min )) (PreH20 : (output_prefix_129 k_pre min t output_l_2 )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntArray.seg data 0 t output_l_2 )
  **  (IntArray.undef_seg data t k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
|--
  EX (output_l: (@list Z))  (out_data: Z) ,
  “ (0 <= t) ” 
  &&  “ (t < k_pre) ” 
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
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (min_neighbor_state_129 rows n_pre x y min ) ” 
  &&  “ (output_prefix_129 k_pre min t output_l ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntArray.seg data 0 t output_l )
  **  (((data + (t * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg data (t + 1 ) k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
) \/
(
forall (k_pre: Z) (n_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (output_l_2: (@list Z)) (x: Z) (y: Z) (min: Z) (out_data_2: Z) (data: Z) (out: Z) (t: Z)  __default__List_Z (PreH1 : (t < k_pre)) (PreH2 : (0 <= t)) (PreH3 : (t <= k_pre)) (PreH4 : (2 <= n_pre)) (PreH5 : (n_pre <= 100)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre < INT_MAX)) (PreH8 : ((n_pre * n_pre ) < INT_MAX)) (PreH9 : ((Zlength (rows)) = n_pre)) (PreH10 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH11 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH12 : (0 <= one_x)) (PreH13 : (one_x < n_pre)) (PreH14 : (0 <= one_y)) (PreH15 : (one_y < n_pre)) (PreH16 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH17 : (out <> 0)) (PreH18 : (data = out_data_2)) (PreH19 : (min_neighbor_state_129 rows n_pre x y min )) (PreH20 : (output_prefix_129 k_pre min t output_l_2 )) ,
  TT && emp 
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
  &&  emp
).

Definition minPath_entail_wit_19_split_goal_1 := 
forall (k_pre: Z) (n_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (output_l_2: (@list Z)) (x: Z) (y: Z) (min: Z) (out_data_2: Z) (data: Z) (out: Z) (t: Z)  __default__List_Z (PreH1 : (t < k_pre)) (PreH2 : (0 <= t)) (PreH3 : (t <= k_pre)) (PreH4 : (2 <= n_pre)) (PreH5 : (n_pre <= 100)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre < INT_MAX)) (PreH8 : ((n_pre * n_pre ) < INT_MAX)) (PreH9 : ((Zlength (rows)) = n_pre)) (PreH10 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH11 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH12 : (0 <= one_x)) (PreH13 : (one_x < n_pre)) (PreH14 : (0 <= one_y)) (PreH15 : (one_y < n_pre)) (PreH16 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH17 : (out <> 0)) (PreH18 : (data = out_data_2)) (PreH19 : (min_neighbor_state_129 rows n_pre x y min )) (PreH20 : (output_prefix_129 k_pre min t output_l_2 )) ,
  TT && emp 
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre )))) ”
.

Definition minPath_entail_wit_20_1 := 
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (output_l_2: (@list Z)) (t: Z) (out: Z) (data: Z) (out_data_2: Z) (min: Z) (y: Z) (x: Z)  __default__List_Z (PreH1 : ((t % ( 2 ) ) = 0)) (PreH2 : (0 <= t)) (PreH3 : (t < k_pre)) (PreH4 : (2 <= n_pre)) (PreH5 : (n_pre <= 100)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre < INT_MAX)) (PreH8 : ((n_pre * n_pre ) < INT_MAX)) (PreH9 : ((Zlength (rows)) = n_pre)) (PreH10 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH11 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH12 : (0 <= one_x)) (PreH13 : (one_x < n_pre)) (PreH14 : (0 <= one_y)) (PreH15 : (one_y < n_pre)) (PreH16 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH17 : (out <> 0)) (PreH18 : (data = out_data_2)) (PreH19 : (min_neighbor_state_129 rows n_pre x y min )) (PreH20 : (output_prefix_129 k_pre min t output_l_2 )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntArray.seg data 0 t output_l_2 )
  **  (((data + (t * sizeof(INT) ) )) # Int  |-> 1)
  **  (IntArray.undef_seg data (t + 1 ) k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
|--
  EX (output_l: (@list Z))  (out_data: Z) ,
  “ (0 <= (t + 1 )) ” 
  &&  “ ((t + 1 ) <= k_pre) ” 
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
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (min_neighbor_state_129 rows n_pre x y min ) ” 
  &&  “ (output_prefix_129 k_pre min (t + 1 ) output_l ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntArray.seg data 0 (t + 1 ) output_l )
  **  (IntArray.undef_seg data (t + 1 ) k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
) \/
(
forall (k_pre: Z) (n_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (output_l_2: (@list Z)) (t: Z) (out: Z) (data: Z) (out_data_2: Z) (min: Z) (y: Z) (x: Z)  __default__List_Z (PreH1 : (1 <= INT_MAX)) (PreH2 : (1 >= INT_MIN)) (PreH3 : ((t % ( 2 ) ) = 0)) (PreH4 : (0 <= t)) (PreH5 : (t < k_pre)) (PreH6 : (2 <= n_pre)) (PreH7 : (n_pre <= 100)) (PreH8 : (1 <= k_pre)) (PreH9 : (k_pre < INT_MAX)) (PreH10 : ((n_pre * n_pre ) < INT_MAX)) (PreH11 : ((Zlength (rows)) = n_pre)) (PreH12 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH13 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH14 : (0 <= one_x)) (PreH15 : (one_x < n_pre)) (PreH16 : (0 <= one_y)) (PreH17 : (one_y < n_pre)) (PreH18 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH19 : (out <> 0)) (PreH20 : (data = out_data_2)) (PreH21 : (min_neighbor_state_129 rows n_pre x y min )) (PreH22 : (output_prefix_129 k_pre min t output_l_2 )) ,
  (IntArray.seg data 0 t output_l_2 )
  **  (((data + (t * sizeof(INT) ) )) # Int  |-> 1)
|--
  EX (output_l: (@list Z)) ,
  “ (0 <= (t + 1 )) ” 
  &&  “ ((t + 1 ) <= k_pre) ” 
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
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data_2) ” 
  &&  “ (min_neighbor_state_129 rows n_pre x y min ) ” 
  &&  “ (output_prefix_129 k_pre min (t + 1 ) output_l ) ”
  &&  (IntArray.seg data 0 (t + 1 ) output_l )
).

Definition minPath_entail_wit_20_2 := 
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (output_l_2: (@list Z)) (t: Z) (out: Z) (data: Z) (out_data_2: Z) (min: Z) (y: Z) (x: Z)  __default__List_Z (PreH1 : ((t % ( 2 ) ) <> 0)) (PreH2 : (0 <= t)) (PreH3 : (t < k_pre)) (PreH4 : (2 <= n_pre)) (PreH5 : (n_pre <= 100)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre < INT_MAX)) (PreH8 : ((n_pre * n_pre ) < INT_MAX)) (PreH9 : ((Zlength (rows)) = n_pre)) (PreH10 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH11 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH12 : (0 <= one_x)) (PreH13 : (one_x < n_pre)) (PreH14 : (0 <= one_y)) (PreH15 : (one_y < n_pre)) (PreH16 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH17 : (out <> 0)) (PreH18 : (data = out_data_2)) (PreH19 : (min_neighbor_state_129 rows n_pre x y min )) (PreH20 : (output_prefix_129 k_pre min t output_l_2 )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntArray.seg data 0 t output_l_2 )
  **  (((data + (t * sizeof(INT) ) )) # Int  |-> min)
  **  (IntArray.undef_seg data (t + 1 ) k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
|--
  EX (output_l: (@list Z))  (out_data: Z) ,
  “ (0 <= (t + 1 )) ” 
  &&  “ ((t + 1 ) <= k_pre) ” 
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
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (min_neighbor_state_129 rows n_pre x y min ) ” 
  &&  “ (output_prefix_129 k_pre min (t + 1 ) output_l ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntArray.seg data 0 (t + 1 ) output_l )
  **  (IntArray.undef_seg data (t + 1 ) k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
) \/
(
forall (k_pre: Z) (n_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (output_l_2: (@list Z)) (t: Z) (out: Z) (data: Z) (out_data_2: Z) (min: Z) (y: Z) (x: Z)  __default__List_Z (PreH1 : (min <= INT_MAX)) (PreH2 : (min >= INT_MIN)) (PreH3 : ((t % ( 2 ) ) <> 0)) (PreH4 : (0 <= t)) (PreH5 : (t < k_pre)) (PreH6 : (2 <= n_pre)) (PreH7 : (n_pre <= 100)) (PreH8 : (1 <= k_pre)) (PreH9 : (k_pre < INT_MAX)) (PreH10 : ((n_pre * n_pre ) < INT_MAX)) (PreH11 : ((Zlength (rows)) = n_pre)) (PreH12 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH13 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH14 : (0 <= one_x)) (PreH15 : (one_x < n_pre)) (PreH16 : (0 <= one_y)) (PreH17 : (one_y < n_pre)) (PreH18 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH19 : (out <> 0)) (PreH20 : (data = out_data_2)) (PreH21 : (min_neighbor_state_129 rows n_pre x y min )) (PreH22 : (output_prefix_129 k_pre min t output_l_2 )) ,
  (IntArray.seg data 0 t output_l_2 )
  **  (((data + (t * sizeof(INT) ) )) # Int  |-> min)
|--
  EX (output_l: (@list Z)) ,
  “ (0 <= (t + 1 )) ” 
  &&  “ ((t + 1 ) <= k_pre) ” 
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
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data_2) ” 
  &&  “ (min_neighbor_state_129 rows n_pre x y min ) ” 
  &&  “ (output_prefix_129 k_pre min (t + 1 ) output_l ) ”
  &&  (IntArray.seg data 0 (t + 1 ) output_l )
).

Definition minPath_entail_wit_21 := 
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (output_l_2: (@list Z)) (x: Z) (y: Z) (min: Z) (out_data_2: Z) (data: Z) (out: Z) (t: Z)  __default__List_Z (PreH1 : (t >= k_pre)) (PreH2 : (0 <= t)) (PreH3 : (t <= k_pre)) (PreH4 : (2 <= n_pre)) (PreH5 : (n_pre <= 100)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre < INT_MAX)) (PreH8 : ((n_pre * n_pre ) < INT_MAX)) (PreH9 : ((Zlength (rows)) = n_pre)) (PreH10 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH11 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH12 : (0 <= one_x)) (PreH13 : (one_x < n_pre)) (PreH14 : (0 <= one_y)) (PreH15 : (one_y < n_pre)) (PreH16 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH17 : (out <> 0)) (PreH18 : (data = out_data_2)) (PreH19 : (min_neighbor_state_129 rows n_pre x y min )) (PreH20 : (output_prefix_129 k_pre min t output_l_2 )) ,
  ((( &( "t" ) )) # Int  |-> t)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntArray.seg data 0 t output_l_2 )
  **  (IntArray.undef_seg data t k_pre )
  **  (IntPtrArray2.full grid_pre n_pre rows )
|--
  EX (output_l: (@list Z))  (out_data: Z) ,
  “ (2 <= n_pre) ” 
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
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ (1 <= min) ” 
  &&  “ (min <= (n_pre * n_pre )) ” 
  &&  “ (min_neighbor_state_129 rows n_pre x y min ) ” 
  &&  “ (problem_129_spec_z rows k_pre output_l ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  ((( &( "t" ) )) # Int  |-> k_pre)
  **  (IntPtrArray2.full grid_pre n_pre rows )
  **  (IntArray.full data k_pre output_l )
) \/
(
forall (k_pre: Z) (n_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (output_l_2: (@list Z)) (x: Z) (y: Z) (min: Z) (out_data_2: Z) (data: Z) (out: Z) (t: Z)  __default__List_Z (PreH1 : (t >= k_pre)) (PreH2 : (0 <= t)) (PreH3 : (t <= k_pre)) (PreH4 : (2 <= n_pre)) (PreH5 : (n_pre <= 100)) (PreH6 : (1 <= k_pre)) (PreH7 : (k_pre < INT_MAX)) (PreH8 : ((n_pre * n_pre ) < INT_MAX)) (PreH9 : ((Zlength (rows)) = n_pre)) (PreH10 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < n_pre)) -> ((Zlength ((Znth r_3 rows __default__List_Z))) = n_pre))) (PreH11 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < n_pre)) /\ (0 <= c_2)) /\ (c_2 < n_pre)) -> ((1 <= (Znth c_2 (Znth r_4 rows __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH12 : (0 <= one_x)) (PreH13 : (one_x < n_pre)) (PreH14 : (0 <= one_y)) (PreH15 : (one_y < n_pre)) (PreH16 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH17 : (out <> 0)) (PreH18 : (data = out_data_2)) (PreH19 : (min_neighbor_state_129 rows n_pre x y min )) (PreH20 : (output_prefix_129 k_pre min t output_l_2 )) ,
  (IntArray.seg data 0 t output_l_2 )
|--
  EX (output_l: (@list Z)) ,
  “ (t = k_pre) ” 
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
  &&  “ (out <> 0) ” 
  &&  “ (data = out_data_2) ” 
  &&  “ (0 <= x) ” 
  &&  “ (x < n_pre) ” 
  &&  “ (0 <= y) ” 
  &&  “ (y < n_pre) ” 
  &&  “ (1 <= min) ” 
  &&  “ (min <= (n_pre * n_pre )) ” 
  &&  “ (min_neighbor_state_129 rows n_pre x y min ) ” 
  &&  “ (problem_129_spec_z rows k_pre output_l ) ”
  &&  (IntArray.full data k_pre output_l )
).

Definition minPath_return_wit_1 := 
(
forall (k_pre: Z) (n_pre: Z) (grid_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (output_l_2: (@list Z)) (out: Z) (data_2: Z) (out_data: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (2 <= n_pre)) (PreH2 : (n_pre <= 100)) (PreH3 : (1 <= k_pre)) (PreH4 : (k_pre < INT_MAX)) (PreH5 : ((n_pre * n_pre ) < INT_MAX)) (PreH6 : ((Zlength (rows)) = n_pre)) (PreH7 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH8 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH9 : (0 <= one_x)) (PreH10 : (one_x < n_pre)) (PreH11 : (0 <= one_y)) (PreH12 : (one_y < n_pre)) (PreH13 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH14 : (out <> 0)) (PreH15 : (data_2 = out_data)) (PreH16 : (0 <= x)) (PreH17 : (x < n_pre)) (PreH18 : (0 <= y)) (PreH19 : (y < n_pre)) (PreH20 : (1 <= min)) (PreH21 : (min <= (n_pre * n_pre ))) (PreH22 : (min_neighbor_state_129 rows n_pre x y min )) (PreH23 : (problem_129_spec_z rows k_pre output_l_2 )) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre)
  **  (IntPtrArray2.full grid_pre n_pre rows )
  **  (IntArray.full data_2 k_pre output_l_2 )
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
forall (k_pre: Z) (n_pre: Z) (one_y: Z) (one_x: Z) (rows: (@list (@list Z))) (output_l_2: (@list Z)) (out: Z) (data_2: Z) (out_data: Z) (x: Z) (y: Z) (min: Z)  __default__List_Z (PreH1 : (2 <= n_pre)) (PreH2 : (n_pre <= 100)) (PreH3 : (1 <= k_pre)) (PreH4 : (k_pre < INT_MAX)) (PreH5 : ((n_pre * n_pre ) < INT_MAX)) (PreH6 : ((Zlength (rows)) = n_pre)) (PreH7 : forall (r: Z) , (((0 <= r) /\ (r < n_pre)) -> ((Zlength ((Znth r rows __default__List_Z))) = n_pre))) (PreH8 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < n_pre)) /\ (0 <= c)) /\ (c < n_pre)) -> ((1 <= (Znth c (Znth r_2 rows __default__List_Z) 0)) /\ ((Znth c (Znth r_2 rows __default__List_Z) 0) <= (n_pre * n_pre ))))) (PreH9 : (0 <= one_x)) (PreH10 : (one_x < n_pre)) (PreH11 : (0 <= one_y)) (PreH12 : (one_y < n_pre)) (PreH13 : ((Znth one_y (Znth one_x rows __default__List_Z) 0) = 1)) (PreH14 : (out <> 0)) (PreH15 : (data_2 = out_data)) (PreH16 : (0 <= x)) (PreH17 : (x < n_pre)) (PreH18 : (0 <= y)) (PreH19 : (y < n_pre)) (PreH20 : (1 <= min)) (PreH21 : (min <= (n_pre * n_pre ))) (PreH22 : (min_neighbor_state_129 rows n_pre x y min )) (PreH23 : (problem_129_spec_z rows k_pre output_l_2 )) ,
  (IntArray.full data_2 k_pre output_l_2 )
|--
  EX (output_l: (@list Z))  (minv: Z) ,
  “ (out <> 0) ” 
  &&  “ (1 <= minv) ” 
  &&  “ (minv <= (n_pre * n_pre )) ” 
  &&  “ (problem_129_spec_z rows k_pre output_l ) ”
  &&  (IntArray.full out_data k_pre output_l )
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
Axiom proof_of_minPath_entail_wit_17_3 : minPath_entail_wit_17_3.
Axiom proof_of_minPath_entail_wit_18 : minPath_entail_wit_18.
Axiom proof_of_minPath_entail_wit_19 : minPath_entail_wit_19.
Axiom proof_of_minPath_entail_wit_20_1 : minPath_entail_wit_20_1.
Axiom proof_of_minPath_entail_wit_20_2 : minPath_entail_wit_20_2.
Axiom proof_of_minPath_entail_wit_21 : minPath_entail_wit_21.
Axiom proof_of_minPath_return_wit_1 : minPath_return_wit_1.
Axiom proof_of_minPath_partial_solve_wit_1 : minPath_partial_solve_wit_1.
Axiom proof_of_minPath_partial_solve_wit_2_pure : minPath_partial_solve_wit_2_pure.
Axiom proof_of_minPath_partial_solve_wit_2 : minPath_partial_solve_wit_2.

End VC_Correct.
