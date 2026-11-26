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
Require Import p087_get_row.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import int_ptr_array2_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import int_ptr_array2_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_proof.

(*----- Function get_row -----*)

Definition get_row_safety_wit_1 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z)))  __default__List_Z (PreH1 : (0 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : ((Zlength (matrix)) = rows_pre)) (PreH4 : ((Zlength (sizes)) = rows_pre)) (PreH5 : (row_sizes_match_87 matrix sizes )) (PreH6 : (problem_87_pre_z matrix x_pre )) (PreH7 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH8 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH9 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH10 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  ((( &( "total" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition get_row_safety_wit_2 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z)))  __default__List_Z (PreH1 : (0 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : ((Zlength (matrix)) = rows_pre)) (PreH4 : ((Zlength (sizes)) = rows_pre)) (PreH5 : (row_sizes_match_87 matrix sizes )) (PreH6 : (problem_87_pre_z matrix x_pre )) (PreH7 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH8 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH9 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH10 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "total" ) )) # Int  |-> 0)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition get_row_safety_wit_3 := 
(
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_sizes: Z) (lst: Z) (x: Z) (rows: Z) (i: Z) (total: Z)  __default__List_Z (PreH1 : (i < rows)) (PreH2 : (total = (total_cells_prefix_87 (matrix) (i)))) (PreH3 : (0 <= i)) (PreH4 : (i <= rows)) (PreH5 : (0 <= total)) (PreH6 : (0 <= rows)) (PreH7 : (rows <= 100)) (PreH8 : ((Zlength (matrix)) = rows)) (PreH9 : ((Zlength (sizes)) = rows)) (PreH10 : (row_sizes_match_87 matrix sizes )) (PreH11 : (problem_87_pre_z matrix x )) (PreH12 : (0 <= (total_cells_prefix_87 (matrix) (rows)))) (PreH13 : ((((total_cells_prefix_87 (matrix) (rows)) * 2 ) + 2 ) < INT_MAX)) (PreH14 : forall (r: Z) , (((0 <= r) /\ (r < rows)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH15 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  (IntArray.full row_sizes rows sizes )
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (IntPtrArray2.full lst rows matrix )
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes)
|--
  “ ((total + (Znth i sizes 0) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (total + (Znth i sizes 0) )) ”
) \/
(
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_sizes: Z) (lst: Z) (x: Z) (rows: Z) (i: Z) (total: Z)  __default__List_Z (PreH1 : (i < rows)) (PreH2 : (total = (total_cells_prefix_87 (matrix) (i)))) (PreH3 : (0 <= i)) (PreH4 : (i <= rows)) (PreH5 : (0 <= total)) (PreH6 : (0 <= rows)) (PreH7 : (rows <= 100)) (PreH8 : ((Zlength (matrix)) = rows)) (PreH9 : ((Zlength (sizes)) = rows)) (PreH10 : (row_sizes_match_87 matrix sizes )) (PreH11 : (problem_87_pre_z matrix x )) (PreH12 : (0 <= (total_cells_prefix_87 (matrix) (rows)))) (PreH13 : ((((total_cells_prefix_87 (matrix) (rows)) * 2 ) + 2 ) < INT_MAX)) (PreH14 : forall (r: Z) , (((0 <= r) /\ (r < rows)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH15 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  (IntArray.full row_sizes rows sizes )
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (IntPtrArray2.full lst rows matrix )
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes)
|--
  “ ((total + (Znth i sizes 0) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (total + (Znth i sizes 0) )) ”
).

Definition get_row_safety_wit_3_split_goal_1 := 
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_sizes: Z) (lst: Z) (x: Z) (rows: Z) (i: Z) (total: Z)  __default__List_Z (PreH1 : (i < rows)) (PreH2 : (total = (total_cells_prefix_87 (matrix) (i)))) (PreH3 : (0 <= i)) (PreH4 : (i <= rows)) (PreH5 : (0 <= total)) (PreH6 : (0 <= rows)) (PreH7 : (rows <= 100)) (PreH8 : ((Zlength (matrix)) = rows)) (PreH9 : ((Zlength (sizes)) = rows)) (PreH10 : (row_sizes_match_87 matrix sizes )) (PreH11 : (problem_87_pre_z matrix x )) (PreH12 : (0 <= (total_cells_prefix_87 (matrix) (rows)))) (PreH13 : ((((total_cells_prefix_87 (matrix) (rows)) * 2 ) + 2 ) < INT_MAX)) (PreH14 : forall (r: Z) , (((0 <= r) /\ (r < rows)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH15 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  (IntArray.full row_sizes rows sizes )
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (IntPtrArray2.full lst rows matrix )
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes)
|--
  “ ((total + (Znth i sizes 0) ) <= INT_MAX) ”
.

Definition get_row_safety_wit_3_split_goal_2 := 
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_sizes: Z) (lst: Z) (x: Z) (rows: Z) (i: Z) (total: Z)  __default__List_Z (PreH1 : (i < rows)) (PreH2 : (total = (total_cells_prefix_87 (matrix) (i)))) (PreH3 : (0 <= i)) (PreH4 : (i <= rows)) (PreH5 : (0 <= total)) (PreH6 : (0 <= rows)) (PreH7 : (rows <= 100)) (PreH8 : ((Zlength (matrix)) = rows)) (PreH9 : ((Zlength (sizes)) = rows)) (PreH10 : (row_sizes_match_87 matrix sizes )) (PreH11 : (problem_87_pre_z matrix x )) (PreH12 : (0 <= (total_cells_prefix_87 (matrix) (rows)))) (PreH13 : ((((total_cells_prefix_87 (matrix) (rows)) * 2 ) + 2 ) < INT_MAX)) (PreH14 : forall (r: Z) , (((0 <= r) /\ (r < rows)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH15 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  (IntArray.full row_sizes rows sizes )
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (IntPtrArray2.full lst rows matrix )
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes)
|--
  “ ((INT_MIN) <= (total + (Znth i sizes 0) )) ”
.

Definition get_row_safety_wit_4 := 
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_sizes: Z) (lst: Z) (x: Z) (rows: Z) (i: Z) (total: Z)  __default__List_Z (PreH1 : (i < rows)) (PreH2 : (total = (total_cells_prefix_87 (matrix) (i)))) (PreH3 : (0 <= i)) (PreH4 : (i <= rows)) (PreH5 : (0 <= total)) (PreH6 : (0 <= rows)) (PreH7 : (rows <= 100)) (PreH8 : ((Zlength (matrix)) = rows)) (PreH9 : ((Zlength (sizes)) = rows)) (PreH10 : (row_sizes_match_87 matrix sizes )) (PreH11 : (problem_87_pre_z matrix x )) (PreH12 : (0 <= (total_cells_prefix_87 (matrix) (rows)))) (PreH13 : ((((total_cells_prefix_87 (matrix) (rows)) * 2 ) + 2 ) < INT_MAX)) (PreH14 : forall (r: Z) , (((0 <= r) /\ (r < rows)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH15 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  (IntArray.full row_sizes rows sizes )
  **  ((( &( "total" ) )) # Int  |-> (total + (Znth i sizes 0) ))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (IntPtrArray2.full lst rows matrix )
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes)
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition get_row_safety_wit_5 := 
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_sizes: Z) (lst: Z) (x: Z) (rows: Z) (i: Z) (total: Z) (retval: Z)  __default__List_Z (PreH1 : (retval <> 0)) (PreH2 : (i >= rows)) (PreH3 : (total = (total_cells_prefix_87 (matrix) (i)))) (PreH4 : (0 <= i)) (PreH5 : (i <= rows)) (PreH6 : (0 <= total)) (PreH7 : (0 <= rows)) (PreH8 : (rows <= 100)) (PreH9 : ((Zlength (matrix)) = rows)) (PreH10 : ((Zlength (sizes)) = rows)) (PreH11 : (row_sizes_match_87 matrix sizes )) (PreH12 : (problem_87_pre_z matrix x )) (PreH13 : (0 <= (total_cells_prefix_87 (matrix) (rows)))) (PreH14 : ((((total_cells_prefix_87 (matrix) (rows)) * 2 ) + 2 ) < INT_MAX)) (PreH15 : forall (r: Z) , (((0 <= r) /\ (r < rows)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH16 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (IntPtrArray2.full lst rows matrix )
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes)
  **  (IntArray.full row_sizes rows sizes )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition get_row_safety_wit_6 := 
(
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_sizes: Z) (lst: Z) (x: Z) (rows: Z) (i: Z) (total: Z) (retval: Z)  __default__List_Z (PreH1 : (retval <> 0)) (PreH2 : (i >= rows)) (PreH3 : (total = (total_cells_prefix_87 (matrix) (i)))) (PreH4 : (0 <= i)) (PreH5 : (i <= rows)) (PreH6 : (0 <= total)) (PreH7 : (0 <= rows)) (PreH8 : (rows <= 100)) (PreH9 : ((Zlength (matrix)) = rows)) (PreH10 : ((Zlength (sizes)) = rows)) (PreH11 : (row_sizes_match_87 matrix sizes )) (PreH12 : (problem_87_pre_z matrix x )) (PreH13 : (0 <= (total_cells_prefix_87 (matrix) (rows)))) (PreH14 : ((((total_cells_prefix_87 (matrix) (rows)) * 2 ) + 2 ) < INT_MAX)) (PreH15 : forall (r: Z) , (((0 <= r) /\ (r < rows)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH16 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (IntPtrArray2.full lst rows matrix )
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes)
  **  (IntArray.full row_sizes rows sizes )
|--
  “ (((total * 2 ) + 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((total * 2 ) + 2 )) ”
) \/
(
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_sizes: Z) (lst: Z) (x: Z) (rows: Z) (i: Z) (total: Z) (retval: Z)  __default__List_Z (PreH1 : (retval <> 0)) (PreH2 : (i >= rows)) (PreH3 : (total = (total_cells_prefix_87 (matrix) (i)))) (PreH4 : (0 <= i)) (PreH5 : (i <= rows)) (PreH6 : (0 <= total)) (PreH7 : (0 <= rows)) (PreH8 : (rows <= 100)) (PreH9 : ((Zlength (matrix)) = rows)) (PreH10 : ((Zlength (sizes)) = rows)) (PreH11 : (row_sizes_match_87 matrix sizes )) (PreH12 : (problem_87_pre_z matrix x )) (PreH13 : (0 <= (total_cells_prefix_87 (matrix) (rows)))) (PreH14 : ((((total_cells_prefix_87 (matrix) (rows)) * 2 ) + 2 ) < INT_MAX)) (PreH15 : forall (r: Z) , (((0 <= r) /\ (r < rows)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH16 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (IntPtrArray2.full lst rows matrix )
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes)
  **  (IntArray.full row_sizes rows sizes )
|--
  “ (((total * 2 ) + 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((total * 2 ) + 2 )) ”
).

Definition get_row_safety_wit_6_split_goal_1 := 
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_sizes: Z) (lst: Z) (x: Z) (rows: Z) (i: Z) (total: Z) (retval: Z)  __default__List_Z (PreH1 : (retval <> 0)) (PreH2 : (i >= rows)) (PreH3 : (total = (total_cells_prefix_87 (matrix) (i)))) (PreH4 : (0 <= i)) (PreH5 : (i <= rows)) (PreH6 : (0 <= total)) (PreH7 : (0 <= rows)) (PreH8 : (rows <= 100)) (PreH9 : ((Zlength (matrix)) = rows)) (PreH10 : ((Zlength (sizes)) = rows)) (PreH11 : (row_sizes_match_87 matrix sizes )) (PreH12 : (problem_87_pre_z matrix x )) (PreH13 : (0 <= (total_cells_prefix_87 (matrix) (rows)))) (PreH14 : ((((total_cells_prefix_87 (matrix) (rows)) * 2 ) + 2 ) < INT_MAX)) (PreH15 : forall (r: Z) , (((0 <= r) /\ (r < rows)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH16 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (IntPtrArray2.full lst rows matrix )
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes)
  **  (IntArray.full row_sizes rows sizes )
|--
  “ (((total * 2 ) + 2 ) <= INT_MAX) ”
.

Definition get_row_safety_wit_6_split_goal_2 := 
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_sizes: Z) (lst: Z) (x: Z) (rows: Z) (i: Z) (total: Z) (retval: Z)  __default__List_Z (PreH1 : (retval <> 0)) (PreH2 : (i >= rows)) (PreH3 : (total = (total_cells_prefix_87 (matrix) (i)))) (PreH4 : (0 <= i)) (PreH5 : (i <= rows)) (PreH6 : (0 <= total)) (PreH7 : (0 <= rows)) (PreH8 : (rows <= 100)) (PreH9 : ((Zlength (matrix)) = rows)) (PreH10 : ((Zlength (sizes)) = rows)) (PreH11 : (row_sizes_match_87 matrix sizes )) (PreH12 : (problem_87_pre_z matrix x )) (PreH13 : (0 <= (total_cells_prefix_87 (matrix) (rows)))) (PreH14 : ((((total_cells_prefix_87 (matrix) (rows)) * 2 ) + 2 ) < INT_MAX)) (PreH15 : forall (r: Z) , (((0 <= r) /\ (r < rows)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH16 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (IntPtrArray2.full lst rows matrix )
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes)
  **  (IntArray.full row_sizes rows sizes )
|--
  “ ((INT_MIN) <= ((total * 2 ) + 2 )) ”
.

Definition get_row_safety_wit_7 := 
(
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_sizes: Z) (lst: Z) (x: Z) (rows: Z) (i: Z) (total: Z) (retval: Z)  __default__List_Z (PreH1 : (retval <> 0)) (PreH2 : (i >= rows)) (PreH3 : (total = (total_cells_prefix_87 (matrix) (i)))) (PreH4 : (0 <= i)) (PreH5 : (i <= rows)) (PreH6 : (0 <= total)) (PreH7 : (0 <= rows)) (PreH8 : (rows <= 100)) (PreH9 : ((Zlength (matrix)) = rows)) (PreH10 : ((Zlength (sizes)) = rows)) (PreH11 : (row_sizes_match_87 matrix sizes )) (PreH12 : (problem_87_pre_z matrix x )) (PreH13 : (0 <= (total_cells_prefix_87 (matrix) (rows)))) (PreH14 : ((((total_cells_prefix_87 (matrix) (rows)) * 2 ) + 2 ) < INT_MAX)) (PreH15 : forall (r: Z) , (((0 <= r) /\ (r < rows)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH16 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (IntPtrArray2.full lst rows matrix )
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes)
  **  (IntArray.full row_sizes rows sizes )
|--
  “ ((total * 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (total * 2 )) ”
) \/
(
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_sizes: Z) (lst: Z) (x: Z) (rows: Z) (i: Z) (total: Z) (retval: Z)  __default__List_Z (PreH1 : (retval <> 0)) (PreH2 : (i >= rows)) (PreH3 : (total = (total_cells_prefix_87 (matrix) (i)))) (PreH4 : (0 <= i)) (PreH5 : (i <= rows)) (PreH6 : (0 <= total)) (PreH7 : (0 <= rows)) (PreH8 : (rows <= 100)) (PreH9 : ((Zlength (matrix)) = rows)) (PreH10 : ((Zlength (sizes)) = rows)) (PreH11 : (row_sizes_match_87 matrix sizes )) (PreH12 : (problem_87_pre_z matrix x )) (PreH13 : (0 <= (total_cells_prefix_87 (matrix) (rows)))) (PreH14 : ((((total_cells_prefix_87 (matrix) (rows)) * 2 ) + 2 ) < INT_MAX)) (PreH15 : forall (r: Z) , (((0 <= r) /\ (r < rows)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH16 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (IntPtrArray2.full lst rows matrix )
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes)
  **  (IntArray.full row_sizes rows sizes )
|--
  “ ((total * 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (total * 2 )) ”
).

Definition get_row_safety_wit_7_split_goal_1 := 
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_sizes: Z) (lst: Z) (x: Z) (rows: Z) (i: Z) (total: Z) (retval: Z)  __default__List_Z (PreH1 : (retval <> 0)) (PreH2 : (i >= rows)) (PreH3 : (total = (total_cells_prefix_87 (matrix) (i)))) (PreH4 : (0 <= i)) (PreH5 : (i <= rows)) (PreH6 : (0 <= total)) (PreH7 : (0 <= rows)) (PreH8 : (rows <= 100)) (PreH9 : ((Zlength (matrix)) = rows)) (PreH10 : ((Zlength (sizes)) = rows)) (PreH11 : (row_sizes_match_87 matrix sizes )) (PreH12 : (problem_87_pre_z matrix x )) (PreH13 : (0 <= (total_cells_prefix_87 (matrix) (rows)))) (PreH14 : ((((total_cells_prefix_87 (matrix) (rows)) * 2 ) + 2 ) < INT_MAX)) (PreH15 : forall (r: Z) , (((0 <= r) /\ (r < rows)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH16 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (IntPtrArray2.full lst rows matrix )
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes)
  **  (IntArray.full row_sizes rows sizes )
|--
  “ ((total * 2 ) <= INT_MAX) ”
.

Definition get_row_safety_wit_7_split_goal_2 := 
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_sizes: Z) (lst: Z) (x: Z) (rows: Z) (i: Z) (total: Z) (retval: Z)  __default__List_Z (PreH1 : (retval <> 0)) (PreH2 : (i >= rows)) (PreH3 : (total = (total_cells_prefix_87 (matrix) (i)))) (PreH4 : (0 <= i)) (PreH5 : (i <= rows)) (PreH6 : (0 <= total)) (PreH7 : (0 <= rows)) (PreH8 : (rows <= 100)) (PreH9 : ((Zlength (matrix)) = rows)) (PreH10 : ((Zlength (sizes)) = rows)) (PreH11 : (row_sizes_match_87 matrix sizes )) (PreH12 : (problem_87_pre_z matrix x )) (PreH13 : (0 <= (total_cells_prefix_87 (matrix) (rows)))) (PreH14 : ((((total_cells_prefix_87 (matrix) (rows)) * 2 ) + 2 ) < INT_MAX)) (PreH15 : forall (r: Z) , (((0 <= r) /\ (r < rows)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH16 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (IntPtrArray2.full lst rows matrix )
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes)
  **  (IntArray.full row_sizes rows sizes )
|--
  “ ((INT_MIN) <= (total * 2 )) ”
.

Definition get_row_safety_wit_8 := 
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_sizes: Z) (lst: Z) (x: Z) (rows: Z) (i: Z) (total: Z) (retval: Z)  __default__List_Z (PreH1 : (retval <> 0)) (PreH2 : (i >= rows)) (PreH3 : (total = (total_cells_prefix_87 (matrix) (i)))) (PreH4 : (0 <= i)) (PreH5 : (i <= rows)) (PreH6 : (0 <= total)) (PreH7 : (0 <= rows)) (PreH8 : (rows <= 100)) (PreH9 : ((Zlength (matrix)) = rows)) (PreH10 : ((Zlength (sizes)) = rows)) (PreH11 : (row_sizes_match_87 matrix sizes )) (PreH12 : (problem_87_pre_z matrix x )) (PreH13 : (0 <= (total_cells_prefix_87 (matrix) (rows)))) (PreH14 : ((((total_cells_prefix_87 (matrix) (rows)) * 2 ) + 2 ) < INT_MAX)) (PreH15 : forall (r: Z) , (((0 <= r) /\ (r < rows)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH16 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (IntPtrArray2.full lst rows matrix )
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes)
  **  (IntArray.full row_sizes rows sizes )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition get_row_safety_wit_9 := 
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_sizes: Z) (lst: Z) (x: Z) (rows: Z) (i: Z) (total: Z) (retval: Z)  __default__List_Z (PreH1 : (retval <> 0)) (PreH2 : (i >= rows)) (PreH3 : (total = (total_cells_prefix_87 (matrix) (i)))) (PreH4 : (0 <= i)) (PreH5 : (i <= rows)) (PreH6 : (0 <= total)) (PreH7 : (0 <= rows)) (PreH8 : (rows <= 100)) (PreH9 : ((Zlength (matrix)) = rows)) (PreH10 : ((Zlength (sizes)) = rows)) (PreH11 : (row_sizes_match_87 matrix sizes )) (PreH12 : (problem_87_pre_z matrix x )) (PreH13 : (0 <= (total_cells_prefix_87 (matrix) (rows)))) (PreH14 : ((((total_cells_prefix_87 (matrix) (rows)) * 2 ) + 2 ) < INT_MAX)) (PreH15 : forall (r: Z) , (((0 <= r) /\ (r < rows)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH16 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (IntPtrArray2.full lst rows matrix )
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes)
  **  (IntArray.full row_sizes rows sizes )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition get_row_safety_wit_10 := 
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_sizes: Z) (lst: Z) (x: Z) (rows: Z) (i: Z) (total: Z) (retval: Z) (retval_2: Z)  __default__List_Z (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (i >= rows)) (PreH4 : (total = (total_cells_prefix_87 (matrix) (i)))) (PreH5 : (0 <= i)) (PreH6 : (i <= rows)) (PreH7 : (0 <= total)) (PreH8 : (0 <= rows)) (PreH9 : (rows <= 100)) (PreH10 : ((Zlength (matrix)) = rows)) (PreH11 : ((Zlength (sizes)) = rows)) (PreH12 : (row_sizes_match_87 matrix sizes )) (PreH13 : (problem_87_pre_z matrix x )) (PreH14 : (0 <= (total_cells_prefix_87 (matrix) (rows)))) (PreH15 : ((((total_cells_prefix_87 (matrix) (rows)) * 2 ) + 2 ) < INT_MAX)) (PreH16 : forall (r: Z) , (((0 <= r) /\ (r < rows)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH17 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  ((( &( "output_size" ) )) # Int  |->_)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_2 ((total * 2 ) + 2 ) )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (IntPtrArray2.full lst rows matrix )
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes)
  **  (IntArray.full row_sizes rows sizes )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition get_row_safety_wit_11 := 
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_sizes: Z) (lst: Z) (x: Z) (rows: Z) (i: Z) (total: Z) (retval: Z) (retval_2: Z)  __default__List_Z (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (i >= rows)) (PreH4 : (total = (total_cells_prefix_87 (matrix) (i)))) (PreH5 : (0 <= i)) (PreH6 : (i <= rows)) (PreH7 : (0 <= total)) (PreH8 : (0 <= rows)) (PreH9 : (rows <= 100)) (PreH10 : ((Zlength (matrix)) = rows)) (PreH11 : ((Zlength (sizes)) = rows)) (PreH12 : (row_sizes_match_87 matrix sizes )) (PreH13 : (problem_87_pre_z matrix x )) (PreH14 : (0 <= (total_cells_prefix_87 (matrix) (rows)))) (PreH15 : ((((total_cells_prefix_87 (matrix) (rows)) * 2 ) + 2 ) < INT_MAX)) (PreH16 : forall (r: Z) , (((0 <= r) /\ (r < rows)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH17 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  ((( &( "out_len" ) )) # Int  |->_)
  **  ((( &( "output_size" ) )) # Int  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_2 ((total * 2 ) + 2 ) )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (IntPtrArray2.full lst rows matrix )
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes)
  **  (IntArray.full row_sizes rows sizes )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition get_row_safety_wit_12 := 
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_sizes: Z) (lst: Z) (x: Z) (rows: Z) (i: Z) (total: Z) (retval: Z) (retval_2: Z)  __default__List_Z (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (i >= rows)) (PreH4 : (total = (total_cells_prefix_87 (matrix) (i)))) (PreH5 : (0 <= i)) (PreH6 : (i <= rows)) (PreH7 : (0 <= total)) (PreH8 : (0 <= rows)) (PreH9 : (rows <= 100)) (PreH10 : ((Zlength (matrix)) = rows)) (PreH11 : ((Zlength (sizes)) = rows)) (PreH12 : (row_sizes_match_87 matrix sizes )) (PreH13 : (problem_87_pre_z matrix x )) (PreH14 : (0 <= (total_cells_prefix_87 (matrix) (rows)))) (PreH15 : ((((total_cells_prefix_87 (matrix) (rows)) * 2 ) + 2 ) < INT_MAX)) (PreH16 : forall (r: Z) , (((0 <= r) /\ (r < rows)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH17 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "out_len" ) )) # Int  |-> 0)
  **  ((( &( "output_size" ) )) # Int  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_2 ((total * 2 ) + 2 ) )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (IntPtrArray2.full lst rows matrix )
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes)
  **  (IntArray.full row_sizes rows sizes )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition get_row_safety_wit_13 := 
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (output_l: (@list Z)) (row_ptr: Z) (row: (@list Z)) (total: Z) (rows: Z) (out_len: Z) (output_size: Z) (i: Z) (x: Z) (out: Z) (data: Z) (lst: Z) (row_sizes: Z) (PreH1 : (total = (total_cells_prefix_87 (matrix) (rows)))) (PreH2 : (out_len = (output_size * 2 ))) (PreH3 : (0 <= i)) (PreH4 : (i < rows)) (PreH5 : (0 <= output_size)) (PreH6 : (output_size <= total)) (PreH7 : (0 <= out_len)) (PreH8 : (out_len <= (total * 2 ))) (PreH9 : (prefix_state_87 matrix x i output_l )) (PreH10 : ((Zlength (output_l)) = out_len)) (PreH11 : (row = (Znth (i) (matrix) ((@nil Z))))) (PreH12 : ((Zlength (row)) = (Znth i sizes 0))) (PreH13 : (0 <= (Znth i sizes 0))) (PreH14 : ((Znth i sizes 0) <= 100)) ,
  (IntArray.full row_sizes rows sizes )
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (IntPtrArray2.missing_i lst rows i row_ptr matrix )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Znth i sizes 0) row )
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes)
  **  (IntArray.seg data 0 out_len output_l )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
|--
  “ (((Znth i sizes 0) - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((Znth i sizes 0) - 1 )) ”
.

Definition get_row_safety_wit_14 := 
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (output_l: (@list Z)) (row_ptr: Z) (row: (@list Z)) (total: Z) (rows: Z) (out_len: Z) (output_size: Z) (i: Z) (x: Z) (out: Z) (data: Z) (lst: Z) (row_sizes: Z) (PreH1 : (total = (total_cells_prefix_87 (matrix) (rows)))) (PreH2 : (out_len = (output_size * 2 ))) (PreH3 : (0 <= i)) (PreH4 : (i < rows)) (PreH5 : (0 <= output_size)) (PreH6 : (output_size <= total)) (PreH7 : (0 <= out_len)) (PreH8 : (out_len <= (total * 2 ))) (PreH9 : (prefix_state_87 matrix x i output_l )) (PreH10 : ((Zlength (output_l)) = out_len)) (PreH11 : (row = (Znth (i) (matrix) ((@nil Z))))) (PreH12 : ((Zlength (row)) = (Znth i sizes 0))) (PreH13 : (0 <= (Znth i sizes 0))) (PreH14 : ((Znth i sizes 0) <= 100)) ,
  (IntArray.full row_sizes rows sizes )
  **  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (IntPtrArray2.missing_i lst rows i row_ptr matrix )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Znth i sizes 0) row )
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes)
  **  (IntArray.seg data 0 out_len output_l )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition get_row_safety_wit_15 := 
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_sizes: Z) (lst: Z) (row_ptr: Z) (data: Z) (out: Z) (row: (@list Z)) (x: Z) (output_l: (@list Z)) (i: Z) (j: Z) (output_size: Z) (out_len: Z) (rows: Z) (total: Z) (PreH1 : (total = (total_cells_prefix_87 (matrix) (rows)))) (PreH2 : (out_len = (output_size * 2 ))) (PreH3 : ((-1) <= j)) (PreH4 : (j < (Znth i sizes 0))) (PreH5 : (0 <= i)) (PreH6 : (i < rows)) (PreH7 : (0 <= output_size)) (PreH8 : (output_size <= total)) (PreH9 : (0 <= out_len)) (PreH10 : (out_len <= (total * 2 ))) (PreH11 : (scan_state_87 matrix x i j output_l )) (PreH12 : ((Zlength (output_l)) = out_len)) (PreH13 : (row = (Znth (i) (matrix) ((@nil Z))))) (PreH14 : ((Zlength (row)) = (Znth i sizes 0))) (PreH15 : (0 <= (Znth i sizes 0))) (PreH16 : ((Znth i sizes 0) <= 100)) ,
  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (IntPtrArray2.missing_i lst rows i row_ptr matrix )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Znth i sizes 0) row )
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes)
  **  (IntArray.full row_sizes rows sizes )
  **  (IntArray.seg data 0 out_len output_l )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition get_row_safety_wit_16 := 
(
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_sizes: Z) (lst: Z) (row_ptr: Z) (data: Z) (out: Z) (row: (@list Z)) (x: Z) (output_l: (@list Z)) (i: Z) (j: Z) (output_size: Z) (out_len: Z) (rows: Z) (total: Z) (PreH1 : ((Znth j row 0) = x)) (PreH2 : (j >= 0)) (PreH3 : (total = (total_cells_prefix_87 (matrix) (rows)))) (PreH4 : (out_len = (output_size * 2 ))) (PreH5 : ((-1) <= j)) (PreH6 : (j < (Znth i sizes 0))) (PreH7 : (0 <= i)) (PreH8 : (i < rows)) (PreH9 : (0 <= output_size)) (PreH10 : (output_size <= total)) (PreH11 : (0 <= out_len)) (PreH12 : (out_len <= (total * 2 ))) (PreH13 : (scan_state_87 matrix x i j output_l )) (PreH14 : ((Zlength (output_l)) = out_len)) (PreH15 : (row = (Znth (i) (matrix) ((@nil Z))))) (PreH16 : ((Zlength (row)) = (Znth i sizes 0))) (PreH17 : (0 <= (Znth i sizes 0))) (PreH18 : ((Znth i sizes 0) <= 100)) ,
  (IntArray.seg data 0 (out_len + 1 ) (app (output_l) ((cons (i) ((@nil Z))))) )
  **  (IntArray.undef_seg data (out_len + 1 ) ((total * 2 ) + 2 ) )
  **  (IntArray.full row_ptr (Znth i sizes 0) row )
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (IntPtrArray2.missing_i lst rows i row_ptr matrix )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes)
  **  (IntArray.full row_sizes rows sizes )
|--
  “ ((out_len + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_len + 1 )) ”
) \/
(
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_sizes: Z) (lst: Z) (row_ptr: Z) (data: Z) (out: Z) (row: (@list Z)) (x: Z) (output_l: (@list Z)) (i: Z) (j: Z) (output_size: Z) (out_len: Z) (rows: Z) (total: Z) (PreH1 : ((Znth j row 0) = x)) (PreH2 : (j >= 0)) (PreH3 : (total = (total_cells_prefix_87 (matrix) (rows)))) (PreH4 : (out_len = (output_size * 2 ))) (PreH5 : ((-1) <= j)) (PreH6 : (j < (Znth i sizes 0))) (PreH7 : (0 <= i)) (PreH8 : (i < rows)) (PreH9 : (0 <= output_size)) (PreH10 : (output_size <= total)) (PreH11 : (0 <= out_len)) (PreH12 : (out_len <= (total * 2 ))) (PreH13 : (scan_state_87 matrix x i j output_l )) (PreH14 : ((Zlength (output_l)) = out_len)) (PreH15 : (row = (Znth (i) (matrix) ((@nil Z))))) (PreH16 : ((Zlength (row)) = (Znth i sizes 0))) (PreH17 : (0 <= (Znth i sizes 0))) (PreH18 : ((Znth i sizes 0) <= 100)) ,
  (IntArray.seg data 0 (out_len + 1 ) (app (output_l) ((cons (i) ((@nil Z))))) )
  **  (IntArray.undef_seg data (out_len + 1 ) ((total * 2 ) + 2 ) )
  **  (IntArray.full row_ptr (Znth i sizes 0) row )
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (IntPtrArray2.missing_i lst rows i row_ptr matrix )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes)
  **  (IntArray.full row_sizes rows sizes )
|--
  “ ((out_len + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_len + 1 )) ”
).

Definition get_row_safety_wit_16_split_goal_1 := 
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_sizes: Z) (lst: Z) (row_ptr: Z) (data: Z) (out: Z) (row: (@list Z)) (x: Z) (output_l: (@list Z)) (i: Z) (j: Z) (output_size: Z) (out_len: Z) (rows: Z) (total: Z) (PreH1 : ((Znth j row 0) = x)) (PreH2 : (j >= 0)) (PreH3 : (total = (total_cells_prefix_87 (matrix) (rows)))) (PreH4 : (out_len = (output_size * 2 ))) (PreH5 : ((-1) <= j)) (PreH6 : (j < (Znth i sizes 0))) (PreH7 : (0 <= i)) (PreH8 : (i < rows)) (PreH9 : (0 <= output_size)) (PreH10 : (output_size <= total)) (PreH11 : (0 <= out_len)) (PreH12 : (out_len <= (total * 2 ))) (PreH13 : (scan_state_87 matrix x i j output_l )) (PreH14 : ((Zlength (output_l)) = out_len)) (PreH15 : (row = (Znth (i) (matrix) ((@nil Z))))) (PreH16 : ((Zlength (row)) = (Znth i sizes 0))) (PreH17 : (0 <= (Znth i sizes 0))) (PreH18 : ((Znth i sizes 0) <= 100)) ,
  (IntArray.seg data 0 (out_len + 1 ) (app (output_l) ((cons (i) ((@nil Z))))) )
  **  (IntArray.undef_seg data (out_len + 1 ) ((total * 2 ) + 2 ) )
  **  (IntArray.full row_ptr (Znth i sizes 0) row )
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (IntPtrArray2.missing_i lst rows i row_ptr matrix )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes)
  **  (IntArray.full row_sizes rows sizes )
|--
  “ ((out_len + 1 ) <= INT_MAX) ”
.

Definition get_row_safety_wit_16_split_goal_2 := 
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_sizes: Z) (lst: Z) (row_ptr: Z) (data: Z) (out: Z) (row: (@list Z)) (x: Z) (output_l: (@list Z)) (i: Z) (j: Z) (output_size: Z) (out_len: Z) (rows: Z) (total: Z) (PreH1 : ((Znth j row 0) = x)) (PreH2 : (j >= 0)) (PreH3 : (total = (total_cells_prefix_87 (matrix) (rows)))) (PreH4 : (out_len = (output_size * 2 ))) (PreH5 : ((-1) <= j)) (PreH6 : (j < (Znth i sizes 0))) (PreH7 : (0 <= i)) (PreH8 : (i < rows)) (PreH9 : (0 <= output_size)) (PreH10 : (output_size <= total)) (PreH11 : (0 <= out_len)) (PreH12 : (out_len <= (total * 2 ))) (PreH13 : (scan_state_87 matrix x i j output_l )) (PreH14 : ((Zlength (output_l)) = out_len)) (PreH15 : (row = (Znth (i) (matrix) ((@nil Z))))) (PreH16 : ((Zlength (row)) = (Znth i sizes 0))) (PreH17 : (0 <= (Znth i sizes 0))) (PreH18 : ((Znth i sizes 0) <= 100)) ,
  (IntArray.seg data 0 (out_len + 1 ) (app (output_l) ((cons (i) ((@nil Z))))) )
  **  (IntArray.undef_seg data (out_len + 1 ) ((total * 2 ) + 2 ) )
  **  (IntArray.full row_ptr (Znth i sizes 0) row )
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (IntPtrArray2.missing_i lst rows i row_ptr matrix )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes)
  **  (IntArray.full row_sizes rows sizes )
|--
  “ ((INT_MIN) <= (out_len + 1 )) ”
.

Definition get_row_safety_wit_17 := 
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_sizes: Z) (lst: Z) (row_ptr: Z) (data: Z) (out: Z) (row: (@list Z)) (x: Z) (output_l: (@list Z)) (i: Z) (j: Z) (output_size: Z) (out_len: Z) (rows: Z) (total: Z) (PreH1 : ((Znth j row 0) = x)) (PreH2 : (j >= 0)) (PreH3 : (total = (total_cells_prefix_87 (matrix) (rows)))) (PreH4 : (out_len = (output_size * 2 ))) (PreH5 : ((-1) <= j)) (PreH6 : (j < (Znth i sizes 0))) (PreH7 : (0 <= i)) (PreH8 : (i < rows)) (PreH9 : (0 <= output_size)) (PreH10 : (output_size <= total)) (PreH11 : (0 <= out_len)) (PreH12 : (out_len <= (total * 2 ))) (PreH13 : (scan_state_87 matrix x i j output_l )) (PreH14 : ((Zlength (output_l)) = out_len)) (PreH15 : (row = (Znth (i) (matrix) ((@nil Z))))) (PreH16 : ((Zlength (row)) = (Znth i sizes 0))) (PreH17 : (0 <= (Znth i sizes 0))) (PreH18 : ((Znth i sizes 0) <= 100)) ,
  (IntArray.seg data 0 (out_len + 1 ) (app (output_l) ((cons (i) ((@nil Z))))) )
  **  (IntArray.undef_seg data (out_len + 1 ) ((total * 2 ) + 2 ) )
  **  (IntArray.full row_ptr (Znth i sizes 0) row )
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (IntPtrArray2.missing_i lst rows i row_ptr matrix )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes)
  **  (IntArray.full row_sizes rows sizes )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition get_row_safety_wit_18 := 
(
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_sizes: Z) (lst: Z) (row_ptr: Z) (data: Z) (out: Z) (row: (@list Z)) (x: Z) (output_l: (@list Z)) (i: Z) (j: Z) (output_size: Z) (out_len: Z) (rows: Z) (total: Z) (PreH1 : ((Znth j row 0) = x)) (PreH2 : (j >= 0)) (PreH3 : (total = (total_cells_prefix_87 (matrix) (rows)))) (PreH4 : (out_len = (output_size * 2 ))) (PreH5 : ((-1) <= j)) (PreH6 : (j < (Znth i sizes 0))) (PreH7 : (0 <= i)) (PreH8 : (i < rows)) (PreH9 : (0 <= output_size)) (PreH10 : (output_size <= total)) (PreH11 : (0 <= out_len)) (PreH12 : (out_len <= (total * 2 ))) (PreH13 : (scan_state_87 matrix x i j output_l )) (PreH14 : ((Zlength (output_l)) = out_len)) (PreH15 : (row = (Znth (i) (matrix) ((@nil Z))))) (PreH16 : ((Zlength (row)) = (Znth i sizes 0))) (PreH17 : (0 <= (Znth i sizes 0))) (PreH18 : ((Znth i sizes 0) <= 100)) ,
  (IntArray.seg data 0 ((out_len + 1 ) + 1 ) (app ((app (output_l) ((cons (i) ((@nil Z)))))) ((cons (j) ((@nil Z))))) )
  **  (IntArray.undef_seg data ((out_len + 1 ) + 1 ) ((total * 2 ) + 2 ) )
  **  (IntArray.full row_ptr (Znth i sizes 0) row )
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (IntPtrArray2.missing_i lst rows i row_ptr matrix )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes)
  **  (IntArray.full row_sizes rows sizes )
|--
  “ ((out_len + 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_len + 2 )) ”
) \/
(
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_sizes: Z) (lst: Z) (row_ptr: Z) (data: Z) (out: Z) (row: (@list Z)) (x: Z) (output_l: (@list Z)) (i: Z) (j: Z) (output_size: Z) (out_len: Z) (rows: Z) (total: Z) (PreH1 : ((Znth j row 0) = x)) (PreH2 : (j >= 0)) (PreH3 : (total = (total_cells_prefix_87 (matrix) (rows)))) (PreH4 : (out_len = (output_size * 2 ))) (PreH5 : ((-1) <= j)) (PreH6 : (j < (Znth i sizes 0))) (PreH7 : (0 <= i)) (PreH8 : (i < rows)) (PreH9 : (0 <= output_size)) (PreH10 : (output_size <= total)) (PreH11 : (0 <= out_len)) (PreH12 : (out_len <= (total * 2 ))) (PreH13 : (scan_state_87 matrix x i j output_l )) (PreH14 : ((Zlength (output_l)) = out_len)) (PreH15 : (row = (Znth (i) (matrix) ((@nil Z))))) (PreH16 : ((Zlength (row)) = (Znth i sizes 0))) (PreH17 : (0 <= (Znth i sizes 0))) (PreH18 : ((Znth i sizes 0) <= 100)) ,
  (IntArray.seg data 0 ((out_len + 1 ) + 1 ) (app ((app (output_l) ((cons (i) ((@nil Z)))))) ((cons (j) ((@nil Z))))) )
  **  (IntArray.undef_seg data ((out_len + 1 ) + 1 ) ((total * 2 ) + 2 ) )
  **  (IntArray.full row_ptr (Znth i sizes 0) row )
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (IntPtrArray2.missing_i lst rows i row_ptr matrix )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes)
  **  (IntArray.full row_sizes rows sizes )
|--
  “ ((out_len + 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_len + 2 )) ”
).

Definition get_row_safety_wit_18_split_goal_1 := 
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_sizes: Z) (lst: Z) (row_ptr: Z) (data: Z) (out: Z) (row: (@list Z)) (x: Z) (output_l: (@list Z)) (i: Z) (j: Z) (output_size: Z) (out_len: Z) (rows: Z) (total: Z) (PreH1 : ((Znth j row 0) = x)) (PreH2 : (j >= 0)) (PreH3 : (total = (total_cells_prefix_87 (matrix) (rows)))) (PreH4 : (out_len = (output_size * 2 ))) (PreH5 : ((-1) <= j)) (PreH6 : (j < (Znth i sizes 0))) (PreH7 : (0 <= i)) (PreH8 : (i < rows)) (PreH9 : (0 <= output_size)) (PreH10 : (output_size <= total)) (PreH11 : (0 <= out_len)) (PreH12 : (out_len <= (total * 2 ))) (PreH13 : (scan_state_87 matrix x i j output_l )) (PreH14 : ((Zlength (output_l)) = out_len)) (PreH15 : (row = (Znth (i) (matrix) ((@nil Z))))) (PreH16 : ((Zlength (row)) = (Znth i sizes 0))) (PreH17 : (0 <= (Znth i sizes 0))) (PreH18 : ((Znth i sizes 0) <= 100)) ,
  (IntArray.seg data 0 ((out_len + 1 ) + 1 ) (app ((app (output_l) ((cons (i) ((@nil Z)))))) ((cons (j) ((@nil Z))))) )
  **  (IntArray.undef_seg data ((out_len + 1 ) + 1 ) ((total * 2 ) + 2 ) )
  **  (IntArray.full row_ptr (Znth i sizes 0) row )
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (IntPtrArray2.missing_i lst rows i row_ptr matrix )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes)
  **  (IntArray.full row_sizes rows sizes )
|--
  “ ((out_len + 2 ) <= INT_MAX) ”
.

Definition get_row_safety_wit_18_split_goal_2 := 
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_sizes: Z) (lst: Z) (row_ptr: Z) (data: Z) (out: Z) (row: (@list Z)) (x: Z) (output_l: (@list Z)) (i: Z) (j: Z) (output_size: Z) (out_len: Z) (rows: Z) (total: Z) (PreH1 : ((Znth j row 0) = x)) (PreH2 : (j >= 0)) (PreH3 : (total = (total_cells_prefix_87 (matrix) (rows)))) (PreH4 : (out_len = (output_size * 2 ))) (PreH5 : ((-1) <= j)) (PreH6 : (j < (Znth i sizes 0))) (PreH7 : (0 <= i)) (PreH8 : (i < rows)) (PreH9 : (0 <= output_size)) (PreH10 : (output_size <= total)) (PreH11 : (0 <= out_len)) (PreH12 : (out_len <= (total * 2 ))) (PreH13 : (scan_state_87 matrix x i j output_l )) (PreH14 : ((Zlength (output_l)) = out_len)) (PreH15 : (row = (Znth (i) (matrix) ((@nil Z))))) (PreH16 : ((Zlength (row)) = (Znth i sizes 0))) (PreH17 : (0 <= (Znth i sizes 0))) (PreH18 : ((Znth i sizes 0) <= 100)) ,
  (IntArray.seg data 0 ((out_len + 1 ) + 1 ) (app ((app (output_l) ((cons (i) ((@nil Z)))))) ((cons (j) ((@nil Z))))) )
  **  (IntArray.undef_seg data ((out_len + 1 ) + 1 ) ((total * 2 ) + 2 ) )
  **  (IntArray.full row_ptr (Znth i sizes 0) row )
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (IntPtrArray2.missing_i lst rows i row_ptr matrix )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes)
  **  (IntArray.full row_sizes rows sizes )
|--
  “ ((INT_MIN) <= (out_len + 2 )) ”
.

Definition get_row_safety_wit_19 := 
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_sizes: Z) (lst: Z) (row_ptr: Z) (data: Z) (out: Z) (row: (@list Z)) (x: Z) (output_l: (@list Z)) (i: Z) (j: Z) (output_size: Z) (out_len: Z) (rows: Z) (total: Z) (PreH1 : ((Znth j row 0) = x)) (PreH2 : (j >= 0)) (PreH3 : (total = (total_cells_prefix_87 (matrix) (rows)))) (PreH4 : (out_len = (output_size * 2 ))) (PreH5 : ((-1) <= j)) (PreH6 : (j < (Znth i sizes 0))) (PreH7 : (0 <= i)) (PreH8 : (i < rows)) (PreH9 : (0 <= output_size)) (PreH10 : (output_size <= total)) (PreH11 : (0 <= out_len)) (PreH12 : (out_len <= (total * 2 ))) (PreH13 : (scan_state_87 matrix x i j output_l )) (PreH14 : ((Zlength (output_l)) = out_len)) (PreH15 : (row = (Znth (i) (matrix) ((@nil Z))))) (PreH16 : ((Zlength (row)) = (Znth i sizes 0))) (PreH17 : (0 <= (Znth i sizes 0))) (PreH18 : ((Znth i sizes 0) <= 100)) ,
  (IntArray.seg data 0 ((out_len + 1 ) + 1 ) (app ((app (output_l) ((cons (i) ((@nil Z)))))) ((cons (j) ((@nil Z))))) )
  **  (IntArray.undef_seg data ((out_len + 1 ) + 1 ) ((total * 2 ) + 2 ) )
  **  (IntArray.full row_ptr (Znth i sizes 0) row )
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (IntPtrArray2.missing_i lst rows i row_ptr matrix )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes)
  **  (IntArray.full row_sizes rows sizes )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition get_row_safety_wit_20 := 
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_sizes: Z) (lst: Z) (row_ptr: Z) (data: Z) (out: Z) (row: (@list Z)) (x: Z) (output_l: (@list Z)) (i: Z) (j: Z) (output_size: Z) (out_len: Z) (rows: Z) (total: Z) (PreH1 : ((Znth j row 0) = x)) (PreH2 : (j >= 0)) (PreH3 : (total = (total_cells_prefix_87 (matrix) (rows)))) (PreH4 : (out_len = (output_size * 2 ))) (PreH5 : ((-1) <= j)) (PreH6 : (j < (Znth i sizes 0))) (PreH7 : (0 <= i)) (PreH8 : (i < rows)) (PreH9 : (0 <= output_size)) (PreH10 : (output_size <= total)) (PreH11 : (0 <= out_len)) (PreH12 : (out_len <= (total * 2 ))) (PreH13 : (scan_state_87 matrix x i j output_l )) (PreH14 : ((Zlength (output_l)) = out_len)) (PreH15 : (row = (Znth (i) (matrix) ((@nil Z))))) (PreH16 : ((Zlength (row)) = (Znth i sizes 0))) (PreH17 : (0 <= (Znth i sizes 0))) (PreH18 : ((Znth i sizes 0) <= 100)) ,
  (IntArray.seg data 0 ((out_len + 1 ) + 1 ) (app ((app (output_l) ((cons (i) ((@nil Z)))))) ((cons (j) ((@nil Z))))) )
  **  (IntArray.undef_seg data ((out_len + 1 ) + 1 ) ((total * 2 ) + 2 ) )
  **  (IntArray.full row_ptr (Znth i sizes 0) row )
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "out_len" ) )) # Int  |-> (out_len + 2 ))
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (IntPtrArray2.missing_i lst rows i row_ptr matrix )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes)
  **  (IntArray.full row_sizes rows sizes )
|--
  “ ((output_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (output_size + 1 )) ”
.

Definition get_row_safety_wit_21 := 
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_sizes: Z) (lst: Z) (row_ptr: Z) (data: Z) (out: Z) (row: (@list Z)) (x: Z) (output_l: (@list Z)) (i: Z) (j: Z) (output_size: Z) (out_len: Z) (rows: Z) (total: Z) (PreH1 : ((Znth j row 0) = x)) (PreH2 : (j >= 0)) (PreH3 : (total = (total_cells_prefix_87 (matrix) (rows)))) (PreH4 : (out_len = (output_size * 2 ))) (PreH5 : ((-1) <= j)) (PreH6 : (j < (Znth i sizes 0))) (PreH7 : (0 <= i)) (PreH8 : (i < rows)) (PreH9 : (0 <= output_size)) (PreH10 : (output_size <= total)) (PreH11 : (0 <= out_len)) (PreH12 : (out_len <= (total * 2 ))) (PreH13 : (scan_state_87 matrix x i j output_l )) (PreH14 : ((Zlength (output_l)) = out_len)) (PreH15 : (row = (Znth (i) (matrix) ((@nil Z))))) (PreH16 : ((Zlength (row)) = (Znth i sizes 0))) (PreH17 : (0 <= (Znth i sizes 0))) (PreH18 : ((Znth i sizes 0) <= 100)) ,
  (IntArray.seg data 0 ((out_len + 1 ) + 1 ) (app ((app (output_l) ((cons (i) ((@nil Z)))))) ((cons (j) ((@nil Z))))) )
  **  (IntArray.undef_seg data ((out_len + 1 ) + 1 ) ((total * 2 ) + 2 ) )
  **  (IntArray.full row_ptr (Znth i sizes 0) row )
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "out_len" ) )) # Int  |-> (out_len + 2 ))
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (IntPtrArray2.missing_i lst rows i row_ptr matrix )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes)
  **  (IntArray.full row_sizes rows sizes )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition get_row_safety_wit_22 := 
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_sizes: Z) (lst: Z) (row_ptr: Z) (data: Z) (out: Z) (row: (@list Z)) (x: Z) (output_l: (@list Z)) (i: Z) (j: Z) (output_size: Z) (out_len: Z) (rows: Z) (total: Z) (PreH1 : ((Znth j row 0) = x)) (PreH2 : (j >= 0)) (PreH3 : (total = (total_cells_prefix_87 (matrix) (rows)))) (PreH4 : (out_len = (output_size * 2 ))) (PreH5 : ((-1) <= j)) (PreH6 : (j < (Znth i sizes 0))) (PreH7 : (0 <= i)) (PreH8 : (i < rows)) (PreH9 : (0 <= output_size)) (PreH10 : (output_size <= total)) (PreH11 : (0 <= out_len)) (PreH12 : (out_len <= (total * 2 ))) (PreH13 : (scan_state_87 matrix x i j output_l )) (PreH14 : ((Zlength (output_l)) = out_len)) (PreH15 : (row = (Znth (i) (matrix) ((@nil Z))))) (PreH16 : ((Zlength (row)) = (Znth i sizes 0))) (PreH17 : (0 <= (Znth i sizes 0))) (PreH18 : ((Znth i sizes 0) <= 100)) ,
  (IntArray.seg data 0 ((out_len + 1 ) + 1 ) (app ((app (output_l) ((cons (i) ((@nil Z)))))) ((cons (j) ((@nil Z))))) )
  **  (IntArray.undef_seg data ((out_len + 1 ) + 1 ) ((total * 2 ) + 2 ) )
  **  (IntArray.full row_ptr (Znth i sizes 0) row )
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "out_len" ) )) # Int  |-> (out_len + 2 ))
  **  ((( &( "output_size" ) )) # Int  |-> (output_size + 1 ))
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (IntPtrArray2.missing_i lst rows i row_ptr matrix )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes)
  **  (IntArray.full row_sizes rows sizes )
|--
  “ ((j - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition get_row_safety_wit_23 := 
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_sizes: Z) (lst: Z) (row_ptr: Z) (data: Z) (out: Z) (row: (@list Z)) (x: Z) (output_l: (@list Z)) (i: Z) (j: Z) (output_size: Z) (out_len: Z) (rows: Z) (total: Z) (PreH1 : ((Znth j row 0) = x)) (PreH2 : (j >= 0)) (PreH3 : (total = (total_cells_prefix_87 (matrix) (rows)))) (PreH4 : (out_len = (output_size * 2 ))) (PreH5 : ((-1) <= j)) (PreH6 : (j < (Znth i sizes 0))) (PreH7 : (0 <= i)) (PreH8 : (i < rows)) (PreH9 : (0 <= output_size)) (PreH10 : (output_size <= total)) (PreH11 : (0 <= out_len)) (PreH12 : (out_len <= (total * 2 ))) (PreH13 : (scan_state_87 matrix x i j output_l )) (PreH14 : ((Zlength (output_l)) = out_len)) (PreH15 : (row = (Znth (i) (matrix) ((@nil Z))))) (PreH16 : ((Zlength (row)) = (Znth i sizes 0))) (PreH17 : (0 <= (Znth i sizes 0))) (PreH18 : ((Znth i sizes 0) <= 100)) ,
  (IntArray.seg data 0 ((out_len + 1 ) + 1 ) (app ((app (output_l) ((cons (i) ((@nil Z)))))) ((cons (j) ((@nil Z))))) )
  **  (IntArray.undef_seg data ((out_len + 1 ) + 1 ) ((total * 2 ) + 2 ) )
  **  (IntArray.full row_ptr (Znth i sizes 0) row )
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "out_len" ) )) # Int  |-> (out_len + 2 ))
  **  ((( &( "output_size" ) )) # Int  |-> (output_size + 1 ))
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (IntPtrArray2.missing_i lst rows i row_ptr matrix )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes)
  **  (IntArray.full row_sizes rows sizes )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition get_row_safety_wit_24 := 
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_sizes: Z) (lst: Z) (row_ptr: Z) (data: Z) (out: Z) (row: (@list Z)) (x: Z) (output_l: (@list Z)) (i: Z) (j: Z) (output_size: Z) (out_len: Z) (rows: Z) (total: Z) (PreH1 : ((Znth j row 0) <> x)) (PreH2 : (j >= 0)) (PreH3 : (total = (total_cells_prefix_87 (matrix) (rows)))) (PreH4 : (out_len = (output_size * 2 ))) (PreH5 : ((-1) <= j)) (PreH6 : (j < (Znth i sizes 0))) (PreH7 : (0 <= i)) (PreH8 : (i < rows)) (PreH9 : (0 <= output_size)) (PreH10 : (output_size <= total)) (PreH11 : (0 <= out_len)) (PreH12 : (out_len <= (total * 2 ))) (PreH13 : (scan_state_87 matrix x i j output_l )) (PreH14 : ((Zlength (output_l)) = out_len)) (PreH15 : (row = (Znth (i) (matrix) ((@nil Z))))) (PreH16 : ((Zlength (row)) = (Znth i sizes 0))) (PreH17 : (0 <= (Znth i sizes 0))) (PreH18 : ((Znth i sizes 0) <= 100)) ,
  (IntArray.full row_ptr (Znth i sizes 0) row )
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (IntPtrArray2.missing_i lst rows i row_ptr matrix )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes)
  **  (IntArray.full row_sizes rows sizes )
  **  (IntArray.seg data 0 out_len output_l )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
|--
  “ ((j - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition get_row_safety_wit_25 := 
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_sizes: Z) (lst: Z) (row_ptr: Z) (data: Z) (out: Z) (row: (@list Z)) (x: Z) (output_l: (@list Z)) (i: Z) (j: Z) (output_size: Z) (out_len: Z) (rows: Z) (total: Z) (PreH1 : ((Znth j row 0) <> x)) (PreH2 : (j >= 0)) (PreH3 : (total = (total_cells_prefix_87 (matrix) (rows)))) (PreH4 : (out_len = (output_size * 2 ))) (PreH5 : ((-1) <= j)) (PreH6 : (j < (Znth i sizes 0))) (PreH7 : (0 <= i)) (PreH8 : (i < rows)) (PreH9 : (0 <= output_size)) (PreH10 : (output_size <= total)) (PreH11 : (0 <= out_len)) (PreH12 : (out_len <= (total * 2 ))) (PreH13 : (scan_state_87 matrix x i j output_l )) (PreH14 : ((Zlength (output_l)) = out_len)) (PreH15 : (row = (Znth (i) (matrix) ((@nil Z))))) (PreH16 : ((Zlength (row)) = (Znth i sizes 0))) (PreH17 : (0 <= (Znth i sizes 0))) (PreH18 : ((Znth i sizes 0) <= 100)) ,
  (IntArray.full row_ptr (Znth i sizes 0) row )
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (IntPtrArray2.missing_i lst rows i row_ptr matrix )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes)
  **  (IntArray.full row_sizes rows sizes )
  **  (IntArray.seg data 0 out_len output_l )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition get_row_safety_wit_26 := 
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_sizes: Z) (lst: Z) (row_ptr: Z) (data: Z) (out: Z) (row: (@list Z)) (x: Z) (output_l: (@list Z)) (i: Z) (j: Z) (output_size: Z) (out_len: Z) (rows: Z) (total: Z) (PreH1 : (j < 0)) (PreH2 : (total = (total_cells_prefix_87 (matrix) (rows)))) (PreH3 : (out_len = (output_size * 2 ))) (PreH4 : ((-1) <= j)) (PreH5 : (j < (Znth i sizes 0))) (PreH6 : (0 <= i)) (PreH7 : (i < rows)) (PreH8 : (0 <= output_size)) (PreH9 : (output_size <= total)) (PreH10 : (0 <= out_len)) (PreH11 : (out_len <= (total * 2 ))) (PreH12 : (scan_state_87 matrix x i j output_l )) (PreH13 : ((Zlength (output_l)) = out_len)) (PreH14 : (row = (Znth (i) (matrix) ((@nil Z))))) (PreH15 : ((Zlength (row)) = (Znth i sizes 0))) (PreH16 : (0 <= (Znth i sizes 0))) (PreH17 : ((Znth i sizes 0) <= 100)) ,
  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (IntPtrArray2.missing_i lst rows i row_ptr matrix )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Znth i sizes 0) row )
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes)
  **  (IntArray.full row_sizes rows sizes )
  **  (IntArray.seg data 0 out_len output_l )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition get_row_entail_wit_1 := 
(
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z)))  __default__List_Z (PreH1 : (0 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : ((Zlength (matrix)) = rows_pre)) (PreH4 : ((Zlength (sizes)) = rows_pre)) (PreH5 : (row_sizes_match_87 matrix sizes )) (PreH6 : (problem_87_pre_z matrix x_pre )) (PreH7 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH8 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < rows_pre)) -> ((0 <= (Znth r_3 sizes 0)) /\ ((Znth r_3 sizes 0) <= 100)))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < rows_pre)) /\ (0 <= c_2)) /\ (c_2 < (Znth r_4 sizes 0))) -> ((INT_MIN <= (Znth c_2 (Znth r_4 matrix __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
|--
  “ (0 = (total_cells_prefix_87 (matrix) (0))) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= rows_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= rows_pre) ” 
  &&  “ (rows_pre <= 100) ” 
  &&  “ ((Zlength (matrix)) = rows_pre) ” 
  &&  “ ((Zlength (sizes)) = rows_pre) ” 
  &&  “ (row_sizes_match_87 matrix sizes ) ” 
  &&  “ (problem_87_pre_z matrix x_pre ) ” 
  &&  “ (0 <= (total_cells_prefix_87 (matrix) (rows_pre))) ” 
  &&  “ ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100))) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX))) ”
  &&  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
) \/
(
forall (x_pre: Z) (rows_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z)))  __default__List_Z (PreH1 : (0 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : ((Zlength (matrix)) = rows_pre)) (PreH4 : ((Zlength (sizes)) = rows_pre)) (PreH5 : (row_sizes_match_87 matrix sizes )) (PreH6 : (problem_87_pre_z matrix x_pre )) (PreH7 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH8 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < rows_pre)) -> ((0 <= (Znth r_3 sizes 0)) /\ ((Znth r_3 sizes 0) <= 100)))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < rows_pre)) /\ (0 <= c_2)) /\ (c_2 < (Znth r_4 sizes 0))) -> ((INT_MIN <= (Znth c_2 (Znth r_4 matrix __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  TT && emp 
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX))) ” 
  &&  “ (0 = (total_cells_prefix_87 (matrix) (0))) ”
  &&  emp
).

Definition get_row_entail_wit_1_split_goal_1 := 
forall (x_pre: Z) (rows_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z)))  __default__List_Z (PreH1 : (0 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : ((Zlength (matrix)) = rows_pre)) (PreH4 : ((Zlength (sizes)) = rows_pre)) (PreH5 : (row_sizes_match_87 matrix sizes )) (PreH6 : (problem_87_pre_z matrix x_pre )) (PreH7 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH8 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < rows_pre)) -> ((0 <= (Znth r_3 sizes 0)) /\ ((Znth r_3 sizes 0) <= 100)))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < rows_pre)) /\ (0 <= c_2)) /\ (c_2 < (Znth r_4 sizes 0))) -> ((INT_MIN <= (Znth c_2 (Znth r_4 matrix __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  TT && emp 
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX))) ”
.

Definition get_row_entail_wit_1_split_goal_2 := 
forall (x_pre: Z) (rows_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z)))  __default__List_Z (PreH1 : (0 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : ((Zlength (matrix)) = rows_pre)) (PreH4 : ((Zlength (sizes)) = rows_pre)) (PreH5 : (row_sizes_match_87 matrix sizes )) (PreH6 : (problem_87_pre_z matrix x_pre )) (PreH7 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH8 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH9 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < rows_pre)) -> ((0 <= (Znth r_3 sizes 0)) /\ ((Znth r_3 sizes 0) <= 100)))) (PreH10 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < rows_pre)) /\ (0 <= c_2)) /\ (c_2 < (Znth r_4 sizes 0))) -> ((INT_MIN <= (Znth c_2 (Znth r_4 matrix __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  TT && emp 
|--
  “ (0 = (total_cells_prefix_87 (matrix) (0))) ”
.

Definition get_row_entail_wit_2 := 
(
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_sizes: Z) (lst: Z) (x: Z) (rows: Z) (i: Z) (total: Z)  __default__List_Z (PreH1 : (i < rows)) (PreH2 : (total = (total_cells_prefix_87 (matrix) (i)))) (PreH3 : (0 <= i)) (PreH4 : (i <= rows)) (PreH5 : (0 <= total)) (PreH6 : (0 <= rows)) (PreH7 : (rows <= 100)) (PreH8 : ((Zlength (matrix)) = rows)) (PreH9 : ((Zlength (sizes)) = rows)) (PreH10 : (row_sizes_match_87 matrix sizes )) (PreH11 : (problem_87_pre_z matrix x )) (PreH12 : (0 <= (total_cells_prefix_87 (matrix) (rows)))) (PreH13 : ((((total_cells_prefix_87 (matrix) (rows)) * 2 ) + 2 ) < INT_MAX)) (PreH14 : forall (r: Z) , (((0 <= r) /\ (r < rows)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH15 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  (IntArray.full row_sizes rows sizes )
  **  (IntPtrArray2.full lst rows matrix )
|--
  “ ((total + (Znth i sizes 0) ) = (total_cells_prefix_87 (matrix) ((i + 1 )))) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= rows) ” 
  &&  “ (0 <= (total + (Znth i sizes 0) )) ” 
  &&  “ (0 <= rows) ” 
  &&  “ (rows <= 100) ” 
  &&  “ ((Zlength (matrix)) = rows) ” 
  &&  “ ((Zlength (sizes)) = rows) ” 
  &&  “ (row_sizes_match_87 matrix sizes ) ” 
  &&  “ (problem_87_pre_z matrix x ) ” 
  &&  “ (0 <= (total_cells_prefix_87 (matrix) (rows))) ” 
  &&  “ ((((total_cells_prefix_87 (matrix) (rows)) * 2 ) + 2 ) < INT_MAX) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < rows)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100))) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX))) ”
  &&  (IntPtrArray2.full lst rows matrix )
  **  (IntArray.full row_sizes rows sizes )
) \/
(
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (x: Z) (rows: Z) (i: Z) (total: Z)  __default__List_Z (PreH1 : (i < rows)) (PreH2 : (total = (total_cells_prefix_87 (matrix) (i)))) (PreH3 : (0 <= i)) (PreH4 : (i <= rows)) (PreH5 : (0 <= total)) (PreH6 : (0 <= rows)) (PreH7 : (rows <= 100)) (PreH8 : ((Zlength (matrix)) = rows)) (PreH9 : ((Zlength (sizes)) = rows)) (PreH10 : (row_sizes_match_87 matrix sizes )) (PreH11 : (problem_87_pre_z matrix x )) (PreH12 : (0 <= (total_cells_prefix_87 (matrix) (rows)))) (PreH13 : ((((total_cells_prefix_87 (matrix) (rows)) * 2 ) + 2 ) < INT_MAX)) (PreH14 : forall (r: Z) , (((0 <= r) /\ (r < rows)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH15 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  TT && emp 
|--
  “ (0 <= (total + (Znth i sizes 0) )) ” 
  &&  “ ((total + (Znth i sizes 0) ) = (total_cells_prefix_87 (matrix) ((i + 1 )))) ”
  &&  emp
).

Definition get_row_entail_wit_2_split_goal_1 := 
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (x: Z) (rows: Z) (i: Z) (total: Z)  __default__List_Z (PreH1 : (i < rows)) (PreH2 : (total = (total_cells_prefix_87 (matrix) (i)))) (PreH3 : (0 <= i)) (PreH4 : (i <= rows)) (PreH5 : (0 <= total)) (PreH6 : (0 <= rows)) (PreH7 : (rows <= 100)) (PreH8 : ((Zlength (matrix)) = rows)) (PreH9 : ((Zlength (sizes)) = rows)) (PreH10 : (row_sizes_match_87 matrix sizes )) (PreH11 : (problem_87_pre_z matrix x )) (PreH12 : (0 <= (total_cells_prefix_87 (matrix) (rows)))) (PreH13 : ((((total_cells_prefix_87 (matrix) (rows)) * 2 ) + 2 ) < INT_MAX)) (PreH14 : forall (r: Z) , (((0 <= r) /\ (r < rows)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH15 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  TT && emp 
|--
  “ (0 <= (total + (Znth i sizes 0) )) ”
.

Definition get_row_entail_wit_2_split_goal_2 := 
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (x: Z) (rows: Z) (i: Z) (total: Z)  __default__List_Z (PreH1 : (i < rows)) (PreH2 : (total = (total_cells_prefix_87 (matrix) (i)))) (PreH3 : (0 <= i)) (PreH4 : (i <= rows)) (PreH5 : (0 <= total)) (PreH6 : (0 <= rows)) (PreH7 : (rows <= 100)) (PreH8 : ((Zlength (matrix)) = rows)) (PreH9 : ((Zlength (sizes)) = rows)) (PreH10 : (row_sizes_match_87 matrix sizes )) (PreH11 : (problem_87_pre_z matrix x )) (PreH12 : (0 <= (total_cells_prefix_87 (matrix) (rows)))) (PreH13 : ((((total_cells_prefix_87 (matrix) (rows)) * 2 ) + 2 ) < INT_MAX)) (PreH14 : forall (r: Z) , (((0 <= r) /\ (r < rows)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH15 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  TT && emp 
|--
  “ ((total + (Znth i sizes 0) ) = (total_cells_prefix_87 (matrix) ((i + 1 )))) ”
.

Definition get_row_entail_wit_3 := 
(
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_sizes: Z) (lst: Z) (x: Z) (rows: Z) (i: Z) (total: Z) (retval: Z) (retval_2: Z)  __default__List_Z (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (i >= rows)) (PreH4 : (total = (total_cells_prefix_87 (matrix) (i)))) (PreH5 : (0 <= i)) (PreH6 : (i <= rows)) (PreH7 : (0 <= total)) (PreH8 : (0 <= rows)) (PreH9 : (rows <= 100)) (PreH10 : ((Zlength (matrix)) = rows)) (PreH11 : ((Zlength (sizes)) = rows)) (PreH12 : (row_sizes_match_87 matrix sizes )) (PreH13 : (problem_87_pre_z matrix x )) (PreH14 : (0 <= (total_cells_prefix_87 (matrix) (rows)))) (PreH15 : ((((total_cells_prefix_87 (matrix) (rows)) * 2 ) + 2 ) < INT_MAX)) (PreH16 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < rows)) -> ((0 <= (Znth r_3 sizes 0)) /\ ((Znth r_3 sizes 0) <= 100)))) (PreH17 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < rows)) /\ (0 <= c_2)) /\ (c_2 < (Znth r_4 sizes 0))) -> ((INT_MIN <= (Znth c_2 (Znth r_4 matrix __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  (IntArray.undef_full retval_2 ((total * 2 ) + 2 ) )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.full lst rows matrix )
  **  (IntArray.full row_sizes rows sizes )
|--
  EX (output_l: (@list Z)) ,
  “ (total = (total_cells_prefix_87 (matrix) (rows))) ” 
  &&  “ (0 = (0 * 2 )) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= rows) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= total) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= (total * 2 )) ” 
  &&  “ (prefix_state_87 matrix x 0 output_l ) ” 
  &&  “ ((Zlength (output_l)) = 0) ” 
  &&  “ (0 <= rows) ” 
  &&  “ (rows <= 100) ” 
  &&  “ ((Zlength (matrix)) = rows) ” 
  &&  “ ((Zlength (sizes)) = rows) ” 
  &&  “ (row_sizes_match_87 matrix sizes ) ” 
  &&  “ (problem_87_pre_z matrix x ) ” 
  &&  “ (0 <= (total_cells_prefix_87 (matrix) (rows))) ” 
  &&  “ ((((total_cells_prefix_87 (matrix) (rows)) * 2 ) + 2 ) < INT_MAX) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < rows)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100))) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX))) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.full lst rows matrix )
  **  (IntArray.full row_sizes rows sizes )
  **  (IntArray.seg retval_2 0 0 output_l )
  **  (IntArray.undef_seg retval_2 0 ((total * 2 ) + 2 ) )
) \/
(
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (x: Z) (rows: Z) (i: Z) (total: Z) (retval: Z) (retval_2: Z)  __default__List_Z (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (i >= rows)) (PreH4 : (total = (total_cells_prefix_87 (matrix) (i)))) (PreH5 : (0 <= i)) (PreH6 : (i <= rows)) (PreH7 : (0 <= total)) (PreH8 : (0 <= rows)) (PreH9 : (rows <= 100)) (PreH10 : ((Zlength (matrix)) = rows)) (PreH11 : ((Zlength (sizes)) = rows)) (PreH12 : (row_sizes_match_87 matrix sizes )) (PreH13 : (problem_87_pre_z matrix x )) (PreH14 : (0 <= (total_cells_prefix_87 (matrix) (rows)))) (PreH15 : ((((total_cells_prefix_87 (matrix) (rows)) * 2 ) + 2 ) < INT_MAX)) (PreH16 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < rows)) -> ((0 <= (Znth r_3 sizes 0)) /\ ((Znth r_3 sizes 0) <= 100)))) (PreH17 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < rows)) /\ (0 <= c_2)) /\ (c_2 < (Znth r_4 sizes 0))) -> ((INT_MIN <= (Znth c_2 (Znth r_4 matrix __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  TT && emp 
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX))) ” 
  &&  “ ((Zlength ((@nil Z))) = 0) ” 
  &&  “ (prefix_state_87 matrix x 0 (@nil Z) ) ” 
  &&  “ (total = (total_cells_prefix_87 (matrix) (rows))) ”
  &&  emp
).

Definition get_row_entail_wit_3_split_goal_1 := 
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (x: Z) (rows: Z) (i: Z) (total: Z) (retval: Z) (retval_2: Z)  __default__List_Z (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (i >= rows)) (PreH4 : (total = (total_cells_prefix_87 (matrix) (i)))) (PreH5 : (0 <= i)) (PreH6 : (i <= rows)) (PreH7 : (0 <= total)) (PreH8 : (0 <= rows)) (PreH9 : (rows <= 100)) (PreH10 : ((Zlength (matrix)) = rows)) (PreH11 : ((Zlength (sizes)) = rows)) (PreH12 : (row_sizes_match_87 matrix sizes )) (PreH13 : (problem_87_pre_z matrix x )) (PreH14 : (0 <= (total_cells_prefix_87 (matrix) (rows)))) (PreH15 : ((((total_cells_prefix_87 (matrix) (rows)) * 2 ) + 2 ) < INT_MAX)) (PreH16 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < rows)) -> ((0 <= (Znth r_3 sizes 0)) /\ ((Znth r_3 sizes 0) <= 100)))) (PreH17 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < rows)) /\ (0 <= c_2)) /\ (c_2 < (Znth r_4 sizes 0))) -> ((INT_MIN <= (Znth c_2 (Znth r_4 matrix __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  TT && emp 
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX))) ”
.

Definition get_row_entail_wit_3_split_goal_2 := 
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (x: Z) (rows: Z) (i: Z) (total: Z) (retval: Z) (retval_2: Z)  __default__List_Z (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (i >= rows)) (PreH4 : (total = (total_cells_prefix_87 (matrix) (i)))) (PreH5 : (0 <= i)) (PreH6 : (i <= rows)) (PreH7 : (0 <= total)) (PreH8 : (0 <= rows)) (PreH9 : (rows <= 100)) (PreH10 : ((Zlength (matrix)) = rows)) (PreH11 : ((Zlength (sizes)) = rows)) (PreH12 : (row_sizes_match_87 matrix sizes )) (PreH13 : (problem_87_pre_z matrix x )) (PreH14 : (0 <= (total_cells_prefix_87 (matrix) (rows)))) (PreH15 : ((((total_cells_prefix_87 (matrix) (rows)) * 2 ) + 2 ) < INT_MAX)) (PreH16 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < rows)) -> ((0 <= (Znth r_3 sizes 0)) /\ ((Znth r_3 sizes 0) <= 100)))) (PreH17 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < rows)) /\ (0 <= c_2)) /\ (c_2 < (Znth r_4 sizes 0))) -> ((INT_MIN <= (Znth c_2 (Znth r_4 matrix __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  TT && emp 
|--
  “ ((Zlength ((@nil Z))) = 0) ”
.

Definition get_row_entail_wit_3_split_goal_3 := 
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (x: Z) (rows: Z) (i: Z) (total: Z) (retval: Z) (retval_2: Z)  __default__List_Z (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (i >= rows)) (PreH4 : (total = (total_cells_prefix_87 (matrix) (i)))) (PreH5 : (0 <= i)) (PreH6 : (i <= rows)) (PreH7 : (0 <= total)) (PreH8 : (0 <= rows)) (PreH9 : (rows <= 100)) (PreH10 : ((Zlength (matrix)) = rows)) (PreH11 : ((Zlength (sizes)) = rows)) (PreH12 : (row_sizes_match_87 matrix sizes )) (PreH13 : (problem_87_pre_z matrix x )) (PreH14 : (0 <= (total_cells_prefix_87 (matrix) (rows)))) (PreH15 : ((((total_cells_prefix_87 (matrix) (rows)) * 2 ) + 2 ) < INT_MAX)) (PreH16 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < rows)) -> ((0 <= (Znth r_3 sizes 0)) /\ ((Znth r_3 sizes 0) <= 100)))) (PreH17 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < rows)) /\ (0 <= c_2)) /\ (c_2 < (Znth r_4 sizes 0))) -> ((INT_MIN <= (Znth c_2 (Znth r_4 matrix __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  TT && emp 
|--
  “ (prefix_state_87 matrix x 0 (@nil Z) ) ”
.

Definition get_row_entail_wit_3_split_goal_4 := 
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (x: Z) (rows: Z) (i: Z) (total: Z) (retval: Z) (retval_2: Z)  __default__List_Z (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (i >= rows)) (PreH4 : (total = (total_cells_prefix_87 (matrix) (i)))) (PreH5 : (0 <= i)) (PreH6 : (i <= rows)) (PreH7 : (0 <= total)) (PreH8 : (0 <= rows)) (PreH9 : (rows <= 100)) (PreH10 : ((Zlength (matrix)) = rows)) (PreH11 : ((Zlength (sizes)) = rows)) (PreH12 : (row_sizes_match_87 matrix sizes )) (PreH13 : (problem_87_pre_z matrix x )) (PreH14 : (0 <= (total_cells_prefix_87 (matrix) (rows)))) (PreH15 : ((((total_cells_prefix_87 (matrix) (rows)) * 2 ) + 2 ) < INT_MAX)) (PreH16 : forall (r_3: Z) , (((0 <= r_3) /\ (r_3 < rows)) -> ((0 <= (Znth r_3 sizes 0)) /\ ((Znth r_3 sizes 0) <= 100)))) (PreH17 : forall (r_4: Z) , forall (c_2: Z) , (((((0 <= r_4) /\ (r_4 < rows)) /\ (0 <= c_2)) /\ (c_2 < (Znth r_4 sizes 0))) -> ((INT_MIN <= (Znth c_2 (Znth r_4 matrix __default__List_Z) 0)) /\ ((Znth c_2 (Znth r_4 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  TT && emp 
|--
  “ (total = (total_cells_prefix_87 (matrix) (rows))) ”
.

Definition get_row_entail_wit_4 := 
(
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_sizes: Z) (lst: Z) (data: Z) (out: Z) (x: Z) (output_l_2: (@list Z)) (i: Z) (output_size: Z) (out_len: Z) (rows: Z) (total: Z)  __default__List_Z (PreH1 : (i < rows)) (PreH2 : (total = (total_cells_prefix_87 (matrix) (rows)))) (PreH3 : (out_len = (output_size * 2 ))) (PreH4 : (0 <= i)) (PreH5 : (i <= rows)) (PreH6 : (0 <= output_size)) (PreH7 : (output_size <= total)) (PreH8 : (0 <= out_len)) (PreH9 : (out_len <= (total * 2 ))) (PreH10 : (prefix_state_87 matrix x i output_l_2 )) (PreH11 : ((Zlength (output_l_2)) = out_len)) (PreH12 : (0 <= rows)) (PreH13 : (rows <= 100)) (PreH14 : ((Zlength (matrix)) = rows)) (PreH15 : ((Zlength (sizes)) = rows)) (PreH16 : (row_sizes_match_87 matrix sizes )) (PreH17 : (problem_87_pre_z matrix x )) (PreH18 : (0 <= (total_cells_prefix_87 (matrix) (rows)))) (PreH19 : ((((total_cells_prefix_87 (matrix) (rows)) * 2 ) + 2 ) < INT_MAX)) (PreH20 : forall (r: Z) , (((0 <= r) /\ (r < rows)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH21 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.full lst rows matrix )
  **  (IntArray.full row_sizes rows sizes )
  **  (IntArray.seg data 0 out_len output_l_2 )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
|--
  EX (row_ptr: Z)  (row: (@list Z))  (output_l: (@list Z)) ,
  “ (total = (total_cells_prefix_87 (matrix) (rows))) ” 
  &&  “ (out_len = (output_size * 2 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < rows) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= total) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len <= (total * 2 )) ” 
  &&  “ (prefix_state_87 matrix x i output_l ) ” 
  &&  “ ((Zlength (output_l)) = out_len) ” 
  &&  “ (row = (Znth (i) (matrix) ((@nil Z)))) ” 
  &&  “ ((Zlength (row)) = (Znth i sizes 0)) ” 
  &&  “ (0 <= (Znth i sizes 0)) ” 
  &&  “ ((Znth i sizes 0) <= 100) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.missing_i lst rows i row_ptr matrix )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Znth i sizes 0) row )
  **  (IntArray.full row_sizes rows sizes )
  **  (IntArray.seg data 0 out_len output_l )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
) \/
(
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (x: Z) (output_l_2: (@list Z)) (i: Z) (output_size: Z) (out_len: Z) (rows: Z) (total: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (i < rows)) (PreH2 : (total = (total_cells_prefix_87 (matrix) (rows)))) (PreH3 : (out_len = (output_size * 2 ))) (PreH4 : (0 <= i)) (PreH5 : (i <= rows)) (PreH6 : (0 <= output_size)) (PreH7 : (output_size <= total)) (PreH8 : (0 <= out_len)) (PreH9 : (out_len <= (total * 2 ))) (PreH10 : (prefix_state_87 matrix x i output_l_2 )) (PreH11 : ((Zlength (output_l_2)) = out_len)) (PreH12 : (0 <= rows)) (PreH13 : (rows <= 100)) (PreH14 : ((Zlength (matrix)) = rows)) (PreH15 : ((Zlength (sizes)) = rows)) (PreH16 : (row_sizes_match_87 matrix sizes )) (PreH17 : (problem_87_pre_z matrix x )) (PreH18 : (0 <= (total_cells_prefix_87 (matrix) (rows)))) (PreH19 : ((((total_cells_prefix_87 (matrix) (rows)) * 2 ) + 2 ) < INT_MAX)) (PreH20 : forall (r: Z) , (((0 <= r) /\ (r < rows)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH21 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth i matrix __default__List_Z))) (Znth i matrix __default__List_Z) )
|--
  “ ((Znth i sizes 0) <= 100) ” 
  &&  “ (0 <= (Znth i sizes 0)) ” 
  &&  “ ((Zlength ((Znth (i) (matrix) ((@nil Z))))) = (Znth i sizes 0)) ”
  &&  (IntArray.full row_ptr_2 (Znth i sizes 0) (Znth (i) (matrix) ((@nil Z))) )
).

Definition get_row_entail_wit_4_split_goal_1 := 
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (x: Z) (output_l_2: (@list Z)) (i: Z) (output_size: Z) (out_len: Z) (rows: Z) (total: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (i < rows)) (PreH2 : (total = (total_cells_prefix_87 (matrix) (rows)))) (PreH3 : (out_len = (output_size * 2 ))) (PreH4 : (0 <= i)) (PreH5 : (i <= rows)) (PreH6 : (0 <= output_size)) (PreH7 : (output_size <= total)) (PreH8 : (0 <= out_len)) (PreH9 : (out_len <= (total * 2 ))) (PreH10 : (prefix_state_87 matrix x i output_l_2 )) (PreH11 : ((Zlength (output_l_2)) = out_len)) (PreH12 : (0 <= rows)) (PreH13 : (rows <= 100)) (PreH14 : ((Zlength (matrix)) = rows)) (PreH15 : ((Zlength (sizes)) = rows)) (PreH16 : (row_sizes_match_87 matrix sizes )) (PreH17 : (problem_87_pre_z matrix x )) (PreH18 : (0 <= (total_cells_prefix_87 (matrix) (rows)))) (PreH19 : ((((total_cells_prefix_87 (matrix) (rows)) * 2 ) + 2 ) < INT_MAX)) (PreH20 : forall (r: Z) , (((0 <= r) /\ (r < rows)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH21 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth i matrix __default__List_Z))) (Znth i matrix __default__List_Z) )
|--
  “ ((Znth i sizes 0) <= 100) ”
.

Definition get_row_entail_wit_4_split_goal_2 := 
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (x: Z) (output_l_2: (@list Z)) (i: Z) (output_size: Z) (out_len: Z) (rows: Z) (total: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (i < rows)) (PreH2 : (total = (total_cells_prefix_87 (matrix) (rows)))) (PreH3 : (out_len = (output_size * 2 ))) (PreH4 : (0 <= i)) (PreH5 : (i <= rows)) (PreH6 : (0 <= output_size)) (PreH7 : (output_size <= total)) (PreH8 : (0 <= out_len)) (PreH9 : (out_len <= (total * 2 ))) (PreH10 : (prefix_state_87 matrix x i output_l_2 )) (PreH11 : ((Zlength (output_l_2)) = out_len)) (PreH12 : (0 <= rows)) (PreH13 : (rows <= 100)) (PreH14 : ((Zlength (matrix)) = rows)) (PreH15 : ((Zlength (sizes)) = rows)) (PreH16 : (row_sizes_match_87 matrix sizes )) (PreH17 : (problem_87_pre_z matrix x )) (PreH18 : (0 <= (total_cells_prefix_87 (matrix) (rows)))) (PreH19 : ((((total_cells_prefix_87 (matrix) (rows)) * 2 ) + 2 ) < INT_MAX)) (PreH20 : forall (r: Z) , (((0 <= r) /\ (r < rows)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH21 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth i matrix __default__List_Z))) (Znth i matrix __default__List_Z) )
|--
  “ (0 <= (Znth i sizes 0)) ”
.

Definition get_row_entail_wit_4_split_goal_3 := 
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (x: Z) (output_l_2: (@list Z)) (i: Z) (output_size: Z) (out_len: Z) (rows: Z) (total: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (i < rows)) (PreH2 : (total = (total_cells_prefix_87 (matrix) (rows)))) (PreH3 : (out_len = (output_size * 2 ))) (PreH4 : (0 <= i)) (PreH5 : (i <= rows)) (PreH6 : (0 <= output_size)) (PreH7 : (output_size <= total)) (PreH8 : (0 <= out_len)) (PreH9 : (out_len <= (total * 2 ))) (PreH10 : (prefix_state_87 matrix x i output_l_2 )) (PreH11 : ((Zlength (output_l_2)) = out_len)) (PreH12 : (0 <= rows)) (PreH13 : (rows <= 100)) (PreH14 : ((Zlength (matrix)) = rows)) (PreH15 : ((Zlength (sizes)) = rows)) (PreH16 : (row_sizes_match_87 matrix sizes )) (PreH17 : (problem_87_pre_z matrix x )) (PreH18 : (0 <= (total_cells_prefix_87 (matrix) (rows)))) (PreH19 : ((((total_cells_prefix_87 (matrix) (rows)) * 2 ) + 2 ) < INT_MAX)) (PreH20 : forall (r: Z) , (((0 <= r) /\ (r < rows)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH21 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth i matrix __default__List_Z))) (Znth i matrix __default__List_Z) )
|--
  “ ((Zlength ((Znth (i) (matrix) ((@nil Z))))) = (Znth i sizes 0)) ”
.

Definition get_row_entail_wit_4_split_goal_spatial := 
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (x: Z) (output_l_2: (@list Z)) (i: Z) (output_size: Z) (out_len: Z) (rows: Z) (total: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (i < rows)) (PreH2 : (total = (total_cells_prefix_87 (matrix) (rows)))) (PreH3 : (out_len = (output_size * 2 ))) (PreH4 : (0 <= i)) (PreH5 : (i <= rows)) (PreH6 : (0 <= output_size)) (PreH7 : (output_size <= total)) (PreH8 : (0 <= out_len)) (PreH9 : (out_len <= (total * 2 ))) (PreH10 : (prefix_state_87 matrix x i output_l_2 )) (PreH11 : ((Zlength (output_l_2)) = out_len)) (PreH12 : (0 <= rows)) (PreH13 : (rows <= 100)) (PreH14 : ((Zlength (matrix)) = rows)) (PreH15 : ((Zlength (sizes)) = rows)) (PreH16 : (row_sizes_match_87 matrix sizes )) (PreH17 : (problem_87_pre_z matrix x )) (PreH18 : (0 <= (total_cells_prefix_87 (matrix) (rows)))) (PreH19 : ((((total_cells_prefix_87 (matrix) (rows)) * 2 ) + 2 ) < INT_MAX)) (PreH20 : forall (r: Z) , (((0 <= r) /\ (r < rows)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH21 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth i matrix __default__List_Z))) (Znth i matrix __default__List_Z) )
|--
  (IntArray.full row_ptr_2 (Znth i sizes 0) (Znth (i) (matrix) ((@nil Z))) )
.

Definition get_row_entail_wit_5 := 
(
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (output_l_2: (@list Z)) (row_ptr_2: Z) (row_2: (@list Z)) (total: Z) (rows: Z) (out_len: Z) (output_size: Z) (i: Z) (x: Z) (out: Z) (data: Z) (lst: Z) (row_sizes: Z) (PreH1 : (total = (total_cells_prefix_87 (matrix) (rows)))) (PreH2 : (out_len = (output_size * 2 ))) (PreH3 : (0 <= i)) (PreH4 : (i < rows)) (PreH5 : (0 <= output_size)) (PreH6 : (output_size <= total)) (PreH7 : (0 <= out_len)) (PreH8 : (out_len <= (total * 2 ))) (PreH9 : (prefix_state_87 matrix x i output_l_2 )) (PreH10 : ((Zlength (output_l_2)) = out_len)) (PreH11 : (row_2 = (Znth (i) (matrix) ((@nil Z))))) (PreH12 : ((Zlength (row_2)) = (Znth i sizes 0))) (PreH13 : (0 <= (Znth i sizes 0))) (PreH14 : ((Znth i sizes 0) <= 100)) ,
  (IntArray.full row_sizes rows sizes )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.missing_i lst rows i row_ptr_2 matrix )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr_2)
  **  (IntArray.full row_ptr_2 (Znth i sizes 0) row_2 )
  **  (IntArray.seg data 0 out_len output_l_2 )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
|--
  EX (row_ptr: Z)  (row: (@list Z))  (output_l: (@list Z)) ,
  “ (total = (total_cells_prefix_87 (matrix) (rows))) ” 
  &&  “ (out_len = (output_size * 2 )) ” 
  &&  “ ((-1) <= ((Znth i sizes 0) - 1 )) ” 
  &&  “ (((Znth i sizes 0) - 1 ) < (Znth i sizes 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < rows) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= total) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len <= (total * 2 )) ” 
  &&  “ (scan_state_87 matrix x i ((Znth i sizes 0) - 1 ) output_l ) ” 
  &&  “ ((Zlength (output_l)) = out_len) ” 
  &&  “ (row = (Znth (i) (matrix) ((@nil Z)))) ” 
  &&  “ ((Zlength (row)) = (Znth i sizes 0)) ” 
  &&  “ (0 <= (Znth i sizes 0)) ” 
  &&  “ ((Znth i sizes 0) <= 100) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.missing_i lst rows i row_ptr matrix )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Znth i sizes 0) row )
  **  (IntArray.full row_sizes rows sizes )
  **  (IntArray.seg data 0 out_len output_l )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
) \/
(
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (output_l_2: (@list Z)) (row_2: (@list Z)) (total: Z) (rows: Z) (out_len: Z) (output_size: Z) (i: Z) (x: Z) (PreH1 : (total = (total_cells_prefix_87 (matrix) (rows)))) (PreH2 : (out_len = (output_size * 2 ))) (PreH3 : (0 <= i)) (PreH4 : (i < rows)) (PreH5 : (0 <= output_size)) (PreH6 : (output_size <= total)) (PreH7 : (0 <= out_len)) (PreH8 : (out_len <= (total * 2 ))) (PreH9 : (prefix_state_87 matrix x i output_l_2 )) (PreH10 : ((Zlength (output_l_2)) = out_len)) (PreH11 : (row_2 = (Znth (i) (matrix) ((@nil Z))))) (PreH12 : ((Zlength (row_2)) = (Znth i sizes 0))) (PreH13 : (0 <= (Znth i sizes 0))) (PreH14 : ((Znth i sizes 0) <= 100)) ,
  TT && emp 
|--
  “ (scan_state_87 matrix x i ((Znth i sizes 0) - 1 ) output_l_2 ) ”
  &&  emp
).

Definition get_row_entail_wit_5_split_goal_1 := 
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (output_l_2: (@list Z)) (row_2: (@list Z)) (total: Z) (rows: Z) (out_len: Z) (output_size: Z) (i: Z) (x: Z) (PreH1 : (total = (total_cells_prefix_87 (matrix) (rows)))) (PreH2 : (out_len = (output_size * 2 ))) (PreH3 : (0 <= i)) (PreH4 : (i < rows)) (PreH5 : (0 <= output_size)) (PreH6 : (output_size <= total)) (PreH7 : (0 <= out_len)) (PreH8 : (out_len <= (total * 2 ))) (PreH9 : (prefix_state_87 matrix x i output_l_2 )) (PreH10 : ((Zlength (output_l_2)) = out_len)) (PreH11 : (row_2 = (Znth (i) (matrix) ((@nil Z))))) (PreH12 : ((Zlength (row_2)) = (Znth i sizes 0))) (PreH13 : (0 <= (Znth i sizes 0))) (PreH14 : ((Znth i sizes 0) <= 100)) ,
  TT && emp 
|--
  “ (scan_state_87 matrix x i ((Znth i sizes 0) - 1 ) output_l_2 ) ”
.

Definition get_row_entail_wit_6_1 := 
(
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_sizes: Z) (lst: Z) (row_ptr_2: Z) (data: Z) (out: Z) (row_2: (@list Z)) (x: Z) (output_l_2: (@list Z)) (i: Z) (j: Z) (output_size: Z) (out_len: Z) (rows: Z) (total: Z) (PreH1 : ((Znth j row_2 0) = x)) (PreH2 : (j >= 0)) (PreH3 : (total = (total_cells_prefix_87 (matrix) (rows)))) (PreH4 : (out_len = (output_size * 2 ))) (PreH5 : ((-1) <= j)) (PreH6 : (j < (Znth i sizes 0))) (PreH7 : (0 <= i)) (PreH8 : (i < rows)) (PreH9 : (0 <= output_size)) (PreH10 : (output_size <= total)) (PreH11 : (0 <= out_len)) (PreH12 : (out_len <= (total * 2 ))) (PreH13 : (scan_state_87 matrix x i j output_l_2 )) (PreH14 : ((Zlength (output_l_2)) = out_len)) (PreH15 : (row_2 = (Znth (i) (matrix) ((@nil Z))))) (PreH16 : ((Zlength (row_2)) = (Znth i sizes 0))) (PreH17 : (0 <= (Znth i sizes 0))) (PreH18 : ((Znth i sizes 0) <= 100)) ,
  (IntArray.seg data 0 ((out_len + 1 ) + 1 ) (app ((app (output_l_2) ((cons (i) ((@nil Z)))))) ((cons (j) ((@nil Z))))) )
  **  (IntArray.undef_seg data ((out_len + 1 ) + 1 ) ((total * 2 ) + 2 ) )
  **  (IntArray.full row_ptr_2 (Znth i sizes 0) row_2 )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.missing_i lst rows i row_ptr_2 matrix )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr_2)
  **  (IntArray.full row_sizes rows sizes )
|--
  EX (row_ptr: Z)  (row: (@list Z))  (output_l: (@list Z)) ,
  “ (total = (total_cells_prefix_87 (matrix) (rows))) ” 
  &&  “ ((out_len + 2 ) = ((output_size + 1 ) * 2 )) ” 
  &&  “ ((-1) <= (j - 1 )) ” 
  &&  “ ((j - 1 ) < (Znth i sizes 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < rows) ” 
  &&  “ (0 <= (output_size + 1 )) ” 
  &&  “ ((output_size + 1 ) <= total) ” 
  &&  “ (0 <= (out_len + 2 )) ” 
  &&  “ ((out_len + 2 ) <= (total * 2 )) ” 
  &&  “ (scan_state_87 matrix x i (j - 1 ) output_l ) ” 
  &&  “ ((Zlength (output_l)) = (out_len + 2 )) ” 
  &&  “ (row = (Znth (i) (matrix) ((@nil Z)))) ” 
  &&  “ ((Zlength (row)) = (Znth i sizes 0)) ” 
  &&  “ (0 <= (Znth i sizes 0)) ” 
  &&  “ ((Znth i sizes 0) <= 100) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.missing_i lst rows i row_ptr matrix )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Znth i sizes 0) row )
  **  (IntArray.full row_sizes rows sizes )
  **  (IntArray.seg data 0 (out_len + 2 ) output_l )
  **  (IntArray.undef_seg data (out_len + 2 ) ((total * 2 ) + 2 ) )
) \/
(
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (data: Z) (row_2: (@list Z)) (x: Z) (output_l_2: (@list Z)) (i: Z) (j: Z) (output_size: Z) (out_len: Z) (rows: Z) (total: Z) (PreH1 : ((Znth j row_2 0) = x)) (PreH2 : (j >= 0)) (PreH3 : (total = (total_cells_prefix_87 (matrix) (rows)))) (PreH4 : (out_len = (output_size * 2 ))) (PreH5 : ((-1) <= j)) (PreH6 : (j < (Znth i sizes 0))) (PreH7 : (0 <= i)) (PreH8 : (i < rows)) (PreH9 : (0 <= output_size)) (PreH10 : (output_size <= total)) (PreH11 : (0 <= out_len)) (PreH12 : (out_len <= (total * 2 ))) (PreH13 : (scan_state_87 matrix x i j output_l_2 )) (PreH14 : ((Zlength (output_l_2)) = out_len)) (PreH15 : (row_2 = (Znth (i) (matrix) ((@nil Z))))) (PreH16 : ((Zlength (row_2)) = (Znth i sizes 0))) (PreH17 : (0 <= (Znth i sizes 0))) (PreH18 : ((Znth i sizes 0) <= 100)) ,
  (IntArray.seg data 0 ((out_len + 1 ) + 1 ) (app ((app (output_l_2) ((cons (i) ((@nil Z)))))) ((cons (j) ((@nil Z))))) )
|--
  EX (output_l: (@list Z)) ,
  “ (row_2 = (Znth (i) (matrix) ((@nil Z)))) ” 
  &&  “ (total = (total_cells_prefix_87 (matrix) (rows))) ” 
  &&  “ ((out_len + 2 ) = ((output_size + 1 ) * 2 )) ” 
  &&  “ ((-1) <= (j - 1 )) ” 
  &&  “ ((j - 1 ) < (Znth i sizes 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < rows) ” 
  &&  “ (0 <= (output_size + 1 )) ” 
  &&  “ ((output_size + 1 ) <= total) ” 
  &&  “ (0 <= (out_len + 2 )) ” 
  &&  “ ((out_len + 2 ) <= (total * 2 )) ” 
  &&  “ (scan_state_87 matrix x i (j - 1 ) output_l ) ” 
  &&  “ ((Zlength (output_l)) = (out_len + 2 )) ” 
  &&  “ ((Zlength ((Znth (i) (matrix) ((@nil Z))))) = (Znth i sizes 0)) ” 
  &&  “ (0 <= (Znth i sizes 0)) ” 
  &&  “ ((Znth i sizes 0) <= 100) ”
  &&  (IntArray.seg data 0 (out_len + 2 ) output_l )
).

Definition get_row_entail_wit_6_2 := 
(
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_sizes: Z) (lst: Z) (row_ptr_2: Z) (data: Z) (out: Z) (row_2: (@list Z)) (x: Z) (output_l_2: (@list Z)) (i: Z) (j: Z) (output_size: Z) (out_len: Z) (rows: Z) (total: Z) (PreH1 : ((Znth j row_2 0) <> x)) (PreH2 : (j >= 0)) (PreH3 : (total = (total_cells_prefix_87 (matrix) (rows)))) (PreH4 : (out_len = (output_size * 2 ))) (PreH5 : ((-1) <= j)) (PreH6 : (j < (Znth i sizes 0))) (PreH7 : (0 <= i)) (PreH8 : (i < rows)) (PreH9 : (0 <= output_size)) (PreH10 : (output_size <= total)) (PreH11 : (0 <= out_len)) (PreH12 : (out_len <= (total * 2 ))) (PreH13 : (scan_state_87 matrix x i j output_l_2 )) (PreH14 : ((Zlength (output_l_2)) = out_len)) (PreH15 : (row_2 = (Znth (i) (matrix) ((@nil Z))))) (PreH16 : ((Zlength (row_2)) = (Znth i sizes 0))) (PreH17 : (0 <= (Znth i sizes 0))) (PreH18 : ((Znth i sizes 0) <= 100)) ,
  (IntArray.full row_ptr_2 (Znth i sizes 0) row_2 )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.missing_i lst rows i row_ptr_2 matrix )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr_2)
  **  (IntArray.full row_sizes rows sizes )
  **  (IntArray.seg data 0 out_len output_l_2 )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
|--
  EX (row_ptr: Z)  (row: (@list Z))  (output_l: (@list Z)) ,
  “ (total = (total_cells_prefix_87 (matrix) (rows))) ” 
  &&  “ (out_len = (output_size * 2 )) ” 
  &&  “ ((-1) <= (j - 1 )) ” 
  &&  “ ((j - 1 ) < (Znth i sizes 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < rows) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= total) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len <= (total * 2 )) ” 
  &&  “ (scan_state_87 matrix x i (j - 1 ) output_l ) ” 
  &&  “ ((Zlength (output_l)) = out_len) ” 
  &&  “ (row = (Znth (i) (matrix) ((@nil Z)))) ” 
  &&  “ ((Zlength (row)) = (Znth i sizes 0)) ” 
  &&  “ (0 <= (Znth i sizes 0)) ” 
  &&  “ ((Znth i sizes 0) <= 100) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.missing_i lst rows i row_ptr matrix )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Znth i sizes 0) row )
  **  (IntArray.full row_sizes rows sizes )
  **  (IntArray.seg data 0 out_len output_l )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
) \/
(
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_2: (@list Z)) (x: Z) (output_l_2: (@list Z)) (i: Z) (j: Z) (output_size: Z) (out_len: Z) (rows: Z) (total: Z) (PreH1 : ((Znth j row_2 0) <> x)) (PreH2 : (j >= 0)) (PreH3 : (total = (total_cells_prefix_87 (matrix) (rows)))) (PreH4 : (out_len = (output_size * 2 ))) (PreH5 : ((-1) <= j)) (PreH6 : (j < (Znth i sizes 0))) (PreH7 : (0 <= i)) (PreH8 : (i < rows)) (PreH9 : (0 <= output_size)) (PreH10 : (output_size <= total)) (PreH11 : (0 <= out_len)) (PreH12 : (out_len <= (total * 2 ))) (PreH13 : (scan_state_87 matrix x i j output_l_2 )) (PreH14 : ((Zlength (output_l_2)) = out_len)) (PreH15 : (row_2 = (Znth (i) (matrix) ((@nil Z))))) (PreH16 : ((Zlength (row_2)) = (Znth i sizes 0))) (PreH17 : (0 <= (Znth i sizes 0))) (PreH18 : ((Znth i sizes 0) <= 100)) ,
  TT && emp 
|--
  “ (scan_state_87 matrix x i (j - 1 ) output_l_2 ) ”
  &&  emp
).

Definition get_row_entail_wit_6_2_split_goal_1 := 
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_2: (@list Z)) (x: Z) (output_l_2: (@list Z)) (i: Z) (j: Z) (output_size: Z) (out_len: Z) (rows: Z) (total: Z) (PreH1 : ((Znth j row_2 0) <> x)) (PreH2 : (j >= 0)) (PreH3 : (total = (total_cells_prefix_87 (matrix) (rows)))) (PreH4 : (out_len = (output_size * 2 ))) (PreH5 : ((-1) <= j)) (PreH6 : (j < (Znth i sizes 0))) (PreH7 : (0 <= i)) (PreH8 : (i < rows)) (PreH9 : (0 <= output_size)) (PreH10 : (output_size <= total)) (PreH11 : (0 <= out_len)) (PreH12 : (out_len <= (total * 2 ))) (PreH13 : (scan_state_87 matrix x i j output_l_2 )) (PreH14 : ((Zlength (output_l_2)) = out_len)) (PreH15 : (row_2 = (Znth (i) (matrix) ((@nil Z))))) (PreH16 : ((Zlength (row_2)) = (Znth i sizes 0))) (PreH17 : (0 <= (Znth i sizes 0))) (PreH18 : ((Znth i sizes 0) <= 100)) ,
  TT && emp 
|--
  “ (scan_state_87 matrix x i (j - 1 ) output_l_2 ) ”
.

Definition get_row_entail_wit_7 := 
(
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_sizes: Z) (lst: Z) (row_ptr: Z) (data: Z) (out: Z) (row: (@list Z)) (x: Z) (output_l_2: (@list Z)) (i: Z) (j: Z) (output_size: Z) (out_len: Z) (rows: Z) (total: Z)  __default__List_Z (PreH1 : (j < 0)) (PreH2 : (total = (total_cells_prefix_87 (matrix) (rows)))) (PreH3 : (out_len = (output_size * 2 ))) (PreH4 : ((-1) <= j)) (PreH5 : (j < (Znth i sizes 0))) (PreH6 : (0 <= i)) (PreH7 : (i < rows)) (PreH8 : (0 <= output_size)) (PreH9 : (output_size <= total)) (PreH10 : (0 <= out_len)) (PreH11 : (out_len <= (total * 2 ))) (PreH12 : (scan_state_87 matrix x i j output_l_2 )) (PreH13 : ((Zlength (output_l_2)) = out_len)) (PreH14 : (row = (Znth (i) (matrix) ((@nil Z))))) (PreH15 : ((Zlength (row)) = (Znth i sizes 0))) (PreH16 : (0 <= (Znth i sizes 0))) (PreH17 : ((Znth i sizes 0) <= 100)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.missing_i lst rows i row_ptr matrix )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Znth i sizes 0) row )
  **  (IntArray.full row_sizes rows sizes )
  **  (IntArray.seg data 0 out_len output_l_2 )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
|--
  EX (output_l: (@list Z)) ,
  “ (total = (total_cells_prefix_87 (matrix) (rows))) ” 
  &&  “ (out_len = (output_size * 2 )) ” 
  &&  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= rows) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= total) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len <= (total * 2 )) ” 
  &&  “ (prefix_state_87 matrix x (i + 1 ) output_l ) ” 
  &&  “ ((Zlength (output_l)) = out_len) ” 
  &&  “ (0 <= rows) ” 
  &&  “ (rows <= 100) ” 
  &&  “ ((Zlength (matrix)) = rows) ” 
  &&  “ ((Zlength (sizes)) = rows) ” 
  &&  “ (row_sizes_match_87 matrix sizes ) ” 
  &&  “ (problem_87_pre_z matrix x ) ” 
  &&  “ (0 <= (total_cells_prefix_87 (matrix) (rows))) ” 
  &&  “ ((((total_cells_prefix_87 (matrix) (rows)) * 2 ) + 2 ) < INT_MAX) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < rows)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100))) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.full lst rows matrix )
  **  (IntArray.full row_sizes rows sizes )
  **  (IntArray.seg data 0 out_len output_l )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
) \/
(
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (lst: Z) (row_ptr: Z) (row: (@list Z)) (x: Z) (output_l_2: (@list Z)) (i: Z) (j: Z) (output_size: Z) (out_len: Z) (rows: Z) (total: Z)  __default__List_Z (PreH1 : (j < 0)) (PreH2 : (total = (total_cells_prefix_87 (matrix) (rows)))) (PreH3 : (out_len = (output_size * 2 ))) (PreH4 : ((-1) <= j)) (PreH5 : (j < (Znth i sizes 0))) (PreH6 : (0 <= i)) (PreH7 : (i < rows)) (PreH8 : (0 <= output_size)) (PreH9 : (output_size <= total)) (PreH10 : (0 <= out_len)) (PreH11 : (out_len <= (total * 2 ))) (PreH12 : (scan_state_87 matrix x i j output_l_2 )) (PreH13 : ((Zlength (output_l_2)) = out_len)) (PreH14 : (row = (Znth (i) (matrix) ((@nil Z))))) (PreH15 : ((Zlength (row)) = (Znth i sizes 0))) (PreH16 : (0 <= (Znth i sizes 0))) (PreH17 : ((Znth i sizes 0) <= 100)) ,
  (IntPtrArray2.missing_i lst rows i row_ptr matrix )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Znth i sizes 0) row )
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX))) ” 
  &&  “ (((0 <= (Znth 0 sizes 0)) /\ ((Znth 0 sizes 0) <= 100)) /\ ((0 <= (Znth (rows - 1 ) sizes 0)) /\ ((Znth (rows - 1 ) sizes 0) <= 100))) ” 
  &&  “ ((((total_cells_prefix_87 (matrix) (rows)) * 2 ) + 2 ) < INT_MAX) ” 
  &&  “ (problem_87_pre_z matrix x ) ” 
  &&  “ (row_sizes_match_87 matrix sizes ) ” 
  &&  “ ((Zlength (sizes)) = rows) ” 
  &&  “ ((Zlength (matrix)) = rows) ” 
  &&  “ (rows <= 100) ” 
  &&  “ (prefix_state_87 matrix x (i + 1 ) output_l_2 ) ”
  &&  (IntPtrArray2.full lst rows matrix )
).

Definition get_row_entail_wit_7_split_goal_1 := 
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (lst: Z) (row_ptr: Z) (row: (@list Z)) (x: Z) (output_l_2: (@list Z)) (i: Z) (j: Z) (output_size: Z) (out_len: Z) (rows: Z) (total: Z)  __default__List_Z (PreH1 : (j < 0)) (PreH2 : (total = (total_cells_prefix_87 (matrix) (rows)))) (PreH3 : (out_len = (output_size * 2 ))) (PreH4 : ((-1) <= j)) (PreH5 : (j < (Znth i sizes 0))) (PreH6 : (0 <= i)) (PreH7 : (i < rows)) (PreH8 : (0 <= output_size)) (PreH9 : (output_size <= total)) (PreH10 : (0 <= out_len)) (PreH11 : (out_len <= (total * 2 ))) (PreH12 : (scan_state_87 matrix x i j output_l_2 )) (PreH13 : ((Zlength (output_l_2)) = out_len)) (PreH14 : (row = (Znth (i) (matrix) ((@nil Z))))) (PreH15 : ((Zlength (row)) = (Znth i sizes 0))) (PreH16 : (0 <= (Znth i sizes 0))) (PreH17 : ((Znth i sizes 0) <= 100)) ,
  (IntPtrArray2.missing_i lst rows i row_ptr matrix )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Znth i sizes 0) row )
|--
  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX))) ”
.

Definition get_row_entail_wit_7_split_goal_2 := 
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (lst: Z) (row_ptr: Z) (row: (@list Z)) (x: Z) (output_l_2: (@list Z)) (i: Z) (j: Z) (output_size: Z) (out_len: Z) (rows: Z) (total: Z) (PreH1 : (j < 0)) (PreH2 : (total = (total_cells_prefix_87 (matrix) (rows)))) (PreH3 : (out_len = (output_size * 2 ))) (PreH4 : ((-1) <= j)) (PreH5 : (j < (Znth i sizes 0))) (PreH6 : (0 <= i)) (PreH7 : (i < rows)) (PreH8 : (0 <= output_size)) (PreH9 : (output_size <= total)) (PreH10 : (0 <= out_len)) (PreH11 : (out_len <= (total * 2 ))) (PreH12 : (scan_state_87 matrix x i j output_l_2 )) (PreH13 : ((Zlength (output_l_2)) = out_len)) (PreH14 : (row = (Znth (i) (matrix) ((@nil Z))))) (PreH15 : ((Zlength (row)) = (Znth i sizes 0))) (PreH16 : (0 <= (Znth i sizes 0))) (PreH17 : ((Znth i sizes 0) <= 100)) ,
  (IntPtrArray2.missing_i lst rows i row_ptr matrix )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Znth i sizes 0) row )
|--
  “ (((0 <= (Znth 0 sizes 0)) /\ ((Znth 0 sizes 0) <= 100)) /\ ((0 <= (Znth (rows - 1 ) sizes 0)) /\ ((Znth (rows - 1 ) sizes 0) <= 100))) ”
.

Definition get_row_entail_wit_7_split_goal_3 := 
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (lst: Z) (row_ptr: Z) (row: (@list Z)) (x: Z) (output_l_2: (@list Z)) (i: Z) (j: Z) (output_size: Z) (out_len: Z) (rows: Z) (total: Z) (PreH1 : (j < 0)) (PreH2 : (total = (total_cells_prefix_87 (matrix) (rows)))) (PreH3 : (out_len = (output_size * 2 ))) (PreH4 : ((-1) <= j)) (PreH5 : (j < (Znth i sizes 0))) (PreH6 : (0 <= i)) (PreH7 : (i < rows)) (PreH8 : (0 <= output_size)) (PreH9 : (output_size <= total)) (PreH10 : (0 <= out_len)) (PreH11 : (out_len <= (total * 2 ))) (PreH12 : (scan_state_87 matrix x i j output_l_2 )) (PreH13 : ((Zlength (output_l_2)) = out_len)) (PreH14 : (row = (Znth (i) (matrix) ((@nil Z))))) (PreH15 : ((Zlength (row)) = (Znth i sizes 0))) (PreH16 : (0 <= (Znth i sizes 0))) (PreH17 : ((Znth i sizes 0) <= 100)) ,
  (IntPtrArray2.missing_i lst rows i row_ptr matrix )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Znth i sizes 0) row )
|--
  “ ((((total_cells_prefix_87 (matrix) (rows)) * 2 ) + 2 ) < INT_MAX) ”
.

Definition get_row_entail_wit_7_split_goal_4 := 
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (lst: Z) (row_ptr: Z) (row: (@list Z)) (x: Z) (output_l_2: (@list Z)) (i: Z) (j: Z) (output_size: Z) (out_len: Z) (rows: Z) (total: Z) (PreH1 : (j < 0)) (PreH2 : (total = (total_cells_prefix_87 (matrix) (rows)))) (PreH3 : (out_len = (output_size * 2 ))) (PreH4 : ((-1) <= j)) (PreH5 : (j < (Znth i sizes 0))) (PreH6 : (0 <= i)) (PreH7 : (i < rows)) (PreH8 : (0 <= output_size)) (PreH9 : (output_size <= total)) (PreH10 : (0 <= out_len)) (PreH11 : (out_len <= (total * 2 ))) (PreH12 : (scan_state_87 matrix x i j output_l_2 )) (PreH13 : ((Zlength (output_l_2)) = out_len)) (PreH14 : (row = (Znth (i) (matrix) ((@nil Z))))) (PreH15 : ((Zlength (row)) = (Znth i sizes 0))) (PreH16 : (0 <= (Znth i sizes 0))) (PreH17 : ((Znth i sizes 0) <= 100)) ,
  (IntPtrArray2.missing_i lst rows i row_ptr matrix )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Znth i sizes 0) row )
|--
  “ (problem_87_pre_z matrix x ) ”
.

Definition get_row_entail_wit_7_split_goal_5 := 
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (lst: Z) (row_ptr: Z) (row: (@list Z)) (x: Z) (output_l_2: (@list Z)) (i: Z) (j: Z) (output_size: Z) (out_len: Z) (rows: Z) (total: Z) (PreH1 : (j < 0)) (PreH2 : (total = (total_cells_prefix_87 (matrix) (rows)))) (PreH3 : (out_len = (output_size * 2 ))) (PreH4 : ((-1) <= j)) (PreH5 : (j < (Znth i sizes 0))) (PreH6 : (0 <= i)) (PreH7 : (i < rows)) (PreH8 : (0 <= output_size)) (PreH9 : (output_size <= total)) (PreH10 : (0 <= out_len)) (PreH11 : (out_len <= (total * 2 ))) (PreH12 : (scan_state_87 matrix x i j output_l_2 )) (PreH13 : ((Zlength (output_l_2)) = out_len)) (PreH14 : (row = (Znth (i) (matrix) ((@nil Z))))) (PreH15 : ((Zlength (row)) = (Znth i sizes 0))) (PreH16 : (0 <= (Znth i sizes 0))) (PreH17 : ((Znth i sizes 0) <= 100)) ,
  (IntPtrArray2.missing_i lst rows i row_ptr matrix )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Znth i sizes 0) row )
|--
  “ (row_sizes_match_87 matrix sizes ) ”
.

Definition get_row_entail_wit_7_split_goal_6 := 
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (lst: Z) (row_ptr: Z) (row: (@list Z)) (x: Z) (output_l_2: (@list Z)) (i: Z) (j: Z) (output_size: Z) (out_len: Z) (rows: Z) (total: Z) (PreH1 : (j < 0)) (PreH2 : (total = (total_cells_prefix_87 (matrix) (rows)))) (PreH3 : (out_len = (output_size * 2 ))) (PreH4 : ((-1) <= j)) (PreH5 : (j < (Znth i sizes 0))) (PreH6 : (0 <= i)) (PreH7 : (i < rows)) (PreH8 : (0 <= output_size)) (PreH9 : (output_size <= total)) (PreH10 : (0 <= out_len)) (PreH11 : (out_len <= (total * 2 ))) (PreH12 : (scan_state_87 matrix x i j output_l_2 )) (PreH13 : ((Zlength (output_l_2)) = out_len)) (PreH14 : (row = (Znth (i) (matrix) ((@nil Z))))) (PreH15 : ((Zlength (row)) = (Znth i sizes 0))) (PreH16 : (0 <= (Znth i sizes 0))) (PreH17 : ((Znth i sizes 0) <= 100)) ,
  (IntPtrArray2.missing_i lst rows i row_ptr matrix )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Znth i sizes 0) row )
|--
  “ ((Zlength (sizes)) = rows) ”
.

Definition get_row_entail_wit_7_split_goal_7 := 
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (lst: Z) (row_ptr: Z) (row: (@list Z)) (x: Z) (output_l_2: (@list Z)) (i: Z) (j: Z) (output_size: Z) (out_len: Z) (rows: Z) (total: Z) (PreH1 : (j < 0)) (PreH2 : (total = (total_cells_prefix_87 (matrix) (rows)))) (PreH3 : (out_len = (output_size * 2 ))) (PreH4 : ((-1) <= j)) (PreH5 : (j < (Znth i sizes 0))) (PreH6 : (0 <= i)) (PreH7 : (i < rows)) (PreH8 : (0 <= output_size)) (PreH9 : (output_size <= total)) (PreH10 : (0 <= out_len)) (PreH11 : (out_len <= (total * 2 ))) (PreH12 : (scan_state_87 matrix x i j output_l_2 )) (PreH13 : ((Zlength (output_l_2)) = out_len)) (PreH14 : (row = (Znth (i) (matrix) ((@nil Z))))) (PreH15 : ((Zlength (row)) = (Znth i sizes 0))) (PreH16 : (0 <= (Znth i sizes 0))) (PreH17 : ((Znth i sizes 0) <= 100)) ,
  (IntPtrArray2.missing_i lst rows i row_ptr matrix )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Znth i sizes 0) row )
|--
  “ ((Zlength (matrix)) = rows) ”
.

Definition get_row_entail_wit_7_split_goal_8 := 
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (lst: Z) (row_ptr: Z) (row: (@list Z)) (x: Z) (output_l_2: (@list Z)) (i: Z) (j: Z) (output_size: Z) (out_len: Z) (rows: Z) (total: Z) (PreH1 : (j < 0)) (PreH2 : (total = (total_cells_prefix_87 (matrix) (rows)))) (PreH3 : (out_len = (output_size * 2 ))) (PreH4 : ((-1) <= j)) (PreH5 : (j < (Znth i sizes 0))) (PreH6 : (0 <= i)) (PreH7 : (i < rows)) (PreH8 : (0 <= output_size)) (PreH9 : (output_size <= total)) (PreH10 : (0 <= out_len)) (PreH11 : (out_len <= (total * 2 ))) (PreH12 : (scan_state_87 matrix x i j output_l_2 )) (PreH13 : ((Zlength (output_l_2)) = out_len)) (PreH14 : (row = (Znth (i) (matrix) ((@nil Z))))) (PreH15 : ((Zlength (row)) = (Znth i sizes 0))) (PreH16 : (0 <= (Znth i sizes 0))) (PreH17 : ((Znth i sizes 0) <= 100)) ,
  (IntPtrArray2.missing_i lst rows i row_ptr matrix )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Znth i sizes 0) row )
|--
  “ (rows <= 100) ”
.

Definition get_row_entail_wit_7_split_goal_9 := 
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (lst: Z) (row_ptr: Z) (row: (@list Z)) (x: Z) (output_l_2: (@list Z)) (i: Z) (j: Z) (output_size: Z) (out_len: Z) (rows: Z) (total: Z) (PreH1 : (j < 0)) (PreH2 : (total = (total_cells_prefix_87 (matrix) (rows)))) (PreH3 : (out_len = (output_size * 2 ))) (PreH4 : ((-1) <= j)) (PreH5 : (j < (Znth i sizes 0))) (PreH6 : (0 <= i)) (PreH7 : (i < rows)) (PreH8 : (0 <= output_size)) (PreH9 : (output_size <= total)) (PreH10 : (0 <= out_len)) (PreH11 : (out_len <= (total * 2 ))) (PreH12 : (scan_state_87 matrix x i j output_l_2 )) (PreH13 : ((Zlength (output_l_2)) = out_len)) (PreH14 : (row = (Znth (i) (matrix) ((@nil Z))))) (PreH15 : ((Zlength (row)) = (Znth i sizes 0))) (PreH16 : (0 <= (Znth i sizes 0))) (PreH17 : ((Znth i sizes 0) <= 100)) ,
  (IntPtrArray2.missing_i lst rows i row_ptr matrix )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Znth i sizes 0) row )
|--
  “ (prefix_state_87 matrix x (i + 1 ) output_l_2 ) ”
.

Definition get_row_entail_wit_7_split_goal_spatial := 
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (lst: Z) (row_ptr: Z) (row: (@list Z)) (x: Z) (output_l_2: (@list Z)) (i: Z) (j: Z) (output_size: Z) (out_len: Z) (rows: Z) (total: Z) (PreH1 : (j < 0)) (PreH2 : (total = (total_cells_prefix_87 (matrix) (rows)))) (PreH3 : (out_len = (output_size * 2 ))) (PreH4 : ((-1) <= j)) (PreH5 : (j < (Znth i sizes 0))) (PreH6 : (0 <= i)) (PreH7 : (i < rows)) (PreH8 : (0 <= output_size)) (PreH9 : (output_size <= total)) (PreH10 : (0 <= out_len)) (PreH11 : (out_len <= (total * 2 ))) (PreH12 : (scan_state_87 matrix x i j output_l_2 )) (PreH13 : ((Zlength (output_l_2)) = out_len)) (PreH14 : (row = (Znth (i) (matrix) ((@nil Z))))) (PreH15 : ((Zlength (row)) = (Znth i sizes 0))) (PreH16 : (0 <= (Znth i sizes 0))) (PreH17 : ((Znth i sizes 0) <= 100)) ,
  (IntPtrArray2.missing_i lst rows i row_ptr matrix )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Znth i sizes 0) row )
|--
  (IntPtrArray2.full lst rows matrix )
.

Definition get_row_return_wit_1 := 
(
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_sizes: Z) (lst: Z) (data_2: Z) (out: Z) (x: Z) (output_l_2: (@list Z)) (i: Z) (output_size_2: Z) (out_len: Z) (rows: Z) (total_2: Z)  __default__List_Z (PreH1 : (i >= rows)) (PreH2 : (total_2 = (total_cells_prefix_87 (matrix) (rows)))) (PreH3 : (out_len = (output_size_2 * 2 ))) (PreH4 : (0 <= i)) (PreH5 : (i <= rows)) (PreH6 : (0 <= output_size_2)) (PreH7 : (output_size_2 <= total_2)) (PreH8 : (0 <= out_len)) (PreH9 : (out_len <= (total_2 * 2 ))) (PreH10 : (prefix_state_87 matrix x i output_l_2 )) (PreH11 : ((Zlength (output_l_2)) = out_len)) (PreH12 : (0 <= rows)) (PreH13 : (rows <= 100)) (PreH14 : ((Zlength (matrix)) = rows)) (PreH15 : ((Zlength (sizes)) = rows)) (PreH16 : (row_sizes_match_87 matrix sizes )) (PreH17 : (problem_87_pre_z matrix x )) (PreH18 : (0 <= (total_cells_prefix_87 (matrix) (rows)))) (PreH19 : ((((total_cells_prefix_87 (matrix) (rows)) * 2 ) + 2 ) < INT_MAX)) (PreH20 : forall (r: Z) , (((0 <= r) /\ (r < rows)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH21 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size_2)
  **  (IntPtrArray2.full lst rows matrix )
  **  (IntArray.full row_sizes rows sizes )
  **  (IntArray.seg data_2 0 out_len output_l_2 )
  **  (IntArray.undef_seg data_2 out_len ((total_2 * 2 ) + 2 ) )
|--
  EX (data: Z)  (output_l: (@list Z))  (output_size: Z)  (total: Z) ,
  “ (out <> 0) ” 
  &&  “ (total = (total_cells_prefix_87 (matrix) (rows_pre))) ” 
  &&  “ ((output_size * 2 ) = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= (total + 1 )) ” 
  &&  “ (problem_87_spec_z matrix x_pre output_l ) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size)
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
  **  (IntArray.seg data 0 (output_size * 2 ) output_l )
  **  (IntArray.undef_seg data (output_size * 2 ) ((total * 2 ) + 2 ) )
) \/
(
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_sizes: Z) (lst: Z) (data_2: Z) (out: Z) (x: Z) (output_l_2: (@list Z)) (i: Z) (output_size_2: Z) (out_len: Z) (rows: Z) (total_2: Z)  __default__List_Z (PreH1 : (i >= rows)) (PreH2 : (total_2 = (total_cells_prefix_87 (matrix) (rows)))) (PreH3 : (out_len = (output_size_2 * 2 ))) (PreH4 : (0 <= i)) (PreH5 : (i <= rows)) (PreH6 : (0 <= output_size_2)) (PreH7 : (output_size_2 <= total_2)) (PreH8 : (0 <= out_len)) (PreH9 : (out_len <= (total_2 * 2 ))) (PreH10 : (prefix_state_87 matrix x i output_l_2 )) (PreH11 : ((Zlength (output_l_2)) = out_len)) (PreH12 : (0 <= rows)) (PreH13 : (rows <= 100)) (PreH14 : ((Zlength (matrix)) = rows)) (PreH15 : ((Zlength (sizes)) = rows)) (PreH16 : (row_sizes_match_87 matrix sizes )) (PreH17 : (problem_87_pre_z matrix x )) (PreH18 : (0 <= (total_cells_prefix_87 (matrix) (rows)))) (PreH19 : ((((total_cells_prefix_87 (matrix) (rows)) * 2 ) + 2 ) < INT_MAX)) (PreH20 : forall (r: Z) , (((0 <= r) /\ (r < rows)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH21 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  (IntPtrArray2.full lst rows matrix )
  **  (IntArray.full row_sizes rows sizes )
  **  (IntArray.seg data_2 0 out_len output_l_2 )
  **  (IntArray.undef_seg data_2 out_len ((total_2 * 2 ) + 2 ) )
|--
  EX (output_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ ((output_size_2 * 2 ) = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size_2) ” 
  &&  “ (output_size_2 <= ((total_cells_prefix_87 (matrix) (rows_pre)) + 1 )) ” 
  &&  “ (problem_87_spec_z matrix x_pre output_l ) ”
  &&  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
  **  (IntArray.seg data_2 0 (output_size_2 * 2 ) output_l )
  **  (IntArray.undef_seg data_2 (output_size_2 * 2 ) (((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) )
).

Definition get_row_partial_solve_wit_1 := 
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_sizes: Z) (lst: Z) (x: Z) (rows: Z) (i: Z) (total: Z)  __default__List_Z (PreH1 : (i < rows)) (PreH2 : (total = (total_cells_prefix_87 (matrix) (i)))) (PreH3 : (0 <= i)) (PreH4 : (i <= rows)) (PreH5 : (0 <= total)) (PreH6 : (0 <= rows)) (PreH7 : (rows <= 100)) (PreH8 : ((Zlength (matrix)) = rows)) (PreH9 : ((Zlength (sizes)) = rows)) (PreH10 : (row_sizes_match_87 matrix sizes )) (PreH11 : (problem_87_pre_z matrix x )) (PreH12 : (0 <= (total_cells_prefix_87 (matrix) (rows)))) (PreH13 : ((((total_cells_prefix_87 (matrix) (rows)) * 2 ) + 2 ) < INT_MAX)) (PreH14 : forall (r: Z) , (((0 <= r) /\ (r < rows)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH15 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  (IntPtrArray2.full lst rows matrix )
  **  (IntArray.full row_sizes rows sizes )
|--
  “ (i < rows) ” 
  &&  “ (total = (total_cells_prefix_87 (matrix) (i))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= rows) ” 
  &&  “ (0 <= total) ” 
  &&  “ (0 <= rows) ” 
  &&  “ (rows <= 100) ” 
  &&  “ ((Zlength (matrix)) = rows) ” 
  &&  “ ((Zlength (sizes)) = rows) ” 
  &&  “ (row_sizes_match_87 matrix sizes ) ” 
  &&  “ (problem_87_pre_z matrix x ) ” 
  &&  “ (0 <= (total_cells_prefix_87 (matrix) (rows))) ” 
  &&  “ ((((total_cells_prefix_87 (matrix) (rows)) * 2 ) + 2 ) < INT_MAX) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < rows)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100))) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX))) ”
  &&  (((row_sizes + (i * sizeof(INT) ) )) # Int  |-> (Znth i sizes 0))
  **  (IntArray.missing_i row_sizes i 0 rows sizes )
  **  (IntPtrArray2.full lst rows matrix )
.

Definition get_row_partial_solve_wit_2 := 
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_sizes: Z) (lst: Z) (x: Z) (rows: Z) (i: Z) (total: Z)  __default__List_Z (PreH1 : (i >= rows)) (PreH2 : (total = (total_cells_prefix_87 (matrix) (i)))) (PreH3 : (0 <= i)) (PreH4 : (i <= rows)) (PreH5 : (0 <= total)) (PreH6 : (0 <= rows)) (PreH7 : (rows <= 100)) (PreH8 : ((Zlength (matrix)) = rows)) (PreH9 : ((Zlength (sizes)) = rows)) (PreH10 : (row_sizes_match_87 matrix sizes )) (PreH11 : (problem_87_pre_z matrix x )) (PreH12 : (0 <= (total_cells_prefix_87 (matrix) (rows)))) (PreH13 : ((((total_cells_prefix_87 (matrix) (rows)) * 2 ) + 2 ) < INT_MAX)) (PreH14 : forall (r: Z) , (((0 <= r) /\ (r < rows)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH15 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  (IntPtrArray2.full lst rows matrix )
  **  (IntArray.full row_sizes rows sizes )
|--
  “ (i >= rows) ” 
  &&  “ (total = (total_cells_prefix_87 (matrix) (i))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= rows) ” 
  &&  “ (0 <= total) ” 
  &&  “ (0 <= rows) ” 
  &&  “ (rows <= 100) ” 
  &&  “ ((Zlength (matrix)) = rows) ” 
  &&  “ ((Zlength (sizes)) = rows) ” 
  &&  “ (row_sizes_match_87 matrix sizes ) ” 
  &&  “ (problem_87_pre_z matrix x ) ” 
  &&  “ (0 <= (total_cells_prefix_87 (matrix) (rows))) ” 
  &&  “ ((((total_cells_prefix_87 (matrix) (rows)) * 2 ) + 2 ) < INT_MAX) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < rows)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100))) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX))) ”
  &&  (IntPtrArray2.full lst rows matrix )
  **  (IntArray.full row_sizes rows sizes )
.

Definition get_row_partial_solve_wit_3_pure := 
(
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_sizes: Z) (lst: Z) (x: Z) (rows: Z) (i: Z) (total: Z) (retval: Z)  __default__List_Z (PreH1 : (retval <> 0)) (PreH2 : (i >= rows)) (PreH3 : (total = (total_cells_prefix_87 (matrix) (i)))) (PreH4 : (0 <= i)) (PreH5 : (i <= rows)) (PreH6 : (0 <= total)) (PreH7 : (0 <= rows)) (PreH8 : (rows <= 100)) (PreH9 : ((Zlength (matrix)) = rows)) (PreH10 : ((Zlength (sizes)) = rows)) (PreH11 : (row_sizes_match_87 matrix sizes )) (PreH12 : (problem_87_pre_z matrix x )) (PreH13 : (0 <= (total_cells_prefix_87 (matrix) (rows)))) (PreH14 : ((((total_cells_prefix_87 (matrix) (rows)) * 2 ) + 2 ) < INT_MAX)) (PreH15 : forall (r: Z) , (((0 <= r) /\ (r < rows)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH16 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (IntPtrArray2.full lst rows matrix )
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes)
  **  (IntArray.full row_sizes rows sizes )
|--
  “ (((total * 2 ) + 2 ) >= 0) ” 
  &&  “ (((total * 2 ) + 2 ) < INT_MAX) ”
) \/
(
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_sizes: Z) (lst: Z) (x: Z) (rows: Z) (i: Z) (total: Z) (retval: Z)  __default__List_Z (PreH1 : (x <= INT_MAX)) (PreH2 : (rows <= INT_MAX)) (PreH3 : (total <= INT_MAX)) (PreH4 : (0 <= INT_MAX)) (PreH5 : (x >= INT_MIN)) (PreH6 : (rows >= INT_MIN)) (PreH7 : (total >= INT_MIN)) (PreH8 : (0 >= INT_MIN)) (PreH9 : (retval <> 0)) (PreH10 : (i >= rows)) (PreH11 : (total = (total_cells_prefix_87 (matrix) (i)))) (PreH12 : (0 <= i)) (PreH13 : (i <= rows)) (PreH14 : (0 <= total)) (PreH15 : (0 <= rows)) (PreH16 : (rows <= 100)) (PreH17 : ((Zlength (matrix)) = rows)) (PreH18 : ((Zlength (sizes)) = rows)) (PreH19 : (row_sizes_match_87 matrix sizes )) (PreH20 : (problem_87_pre_z matrix x )) (PreH21 : (0 <= (total_cells_prefix_87 (matrix) (rows)))) (PreH22 : ((((total_cells_prefix_87 (matrix) (rows)) * 2 ) + 2 ) < INT_MAX)) (PreH23 : forall (r: Z) , (((0 <= r) /\ (r < rows)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH24 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (IntPtrArray2.full lst rows matrix )
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes)
  **  (IntArray.full row_sizes rows sizes )
|--
  “ (((total * 2 ) + 2 ) < INT_MAX) ”
).

Definition get_row_partial_solve_wit_3_pure_split_goal_1 := 
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_sizes: Z) (lst: Z) (x: Z) (rows: Z) (i: Z) (total: Z) (retval: Z)  __default__List_Z (PreH1 : (x <= INT_MAX)) (PreH2 : (rows <= INT_MAX)) (PreH3 : (total <= INT_MAX)) (PreH4 : (0 <= INT_MAX)) (PreH5 : (x >= INT_MIN)) (PreH6 : (rows >= INT_MIN)) (PreH7 : (total >= INT_MIN)) (PreH8 : (0 >= INT_MIN)) (PreH9 : (retval <> 0)) (PreH10 : (i >= rows)) (PreH11 : (total = (total_cells_prefix_87 (matrix) (i)))) (PreH12 : (0 <= i)) (PreH13 : (i <= rows)) (PreH14 : (0 <= total)) (PreH15 : (0 <= rows)) (PreH16 : (rows <= 100)) (PreH17 : ((Zlength (matrix)) = rows)) (PreH18 : ((Zlength (sizes)) = rows)) (PreH19 : (row_sizes_match_87 matrix sizes )) (PreH20 : (problem_87_pre_z matrix x )) (PreH21 : (0 <= (total_cells_prefix_87 (matrix) (rows)))) (PreH22 : ((((total_cells_prefix_87 (matrix) (rows)) * 2 ) + 2 ) < INT_MAX)) (PreH23 : forall (r: Z) , (((0 <= r) /\ (r < rows)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH24 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "rows" ) )) # Int  |-> rows)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "lst" ) )) # Ptr  |-> lst)
  **  (IntPtrArray2.full lst rows matrix )
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes)
  **  (IntArray.full row_sizes rows sizes )
|--
  “ (((total * 2 ) + 2 ) < INT_MAX) ”
.

Definition get_row_partial_solve_wit_3_aux := 
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_sizes: Z) (lst: Z) (x: Z) (rows: Z) (i: Z) (total: Z) (retval: Z)  __default__List_Z (PreH1 : (retval <> 0)) (PreH2 : (i >= rows)) (PreH3 : (total = (total_cells_prefix_87 (matrix) (i)))) (PreH4 : (0 <= i)) (PreH5 : (i <= rows)) (PreH6 : (0 <= total)) (PreH7 : (0 <= rows)) (PreH8 : (rows <= 100)) (PreH9 : ((Zlength (matrix)) = rows)) (PreH10 : ((Zlength (sizes)) = rows)) (PreH11 : (row_sizes_match_87 matrix sizes )) (PreH12 : (problem_87_pre_z matrix x )) (PreH13 : (0 <= (total_cells_prefix_87 (matrix) (rows)))) (PreH14 : ((((total_cells_prefix_87 (matrix) (rows)) * 2 ) + 2 ) < INT_MAX)) (PreH15 : forall (r: Z) , (((0 <= r) /\ (r < rows)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH16 : forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.full lst rows matrix )
  **  (IntArray.full row_sizes rows sizes )
|--
  “ (((total * 2 ) + 2 ) >= 0) ” 
  &&  “ (((total * 2 ) + 2 ) < INT_MAX) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (i >= rows) ” 
  &&  “ (total = (total_cells_prefix_87 (matrix) (i))) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= rows) ” 
  &&  “ (0 <= total) ” 
  &&  “ (0 <= rows) ” 
  &&  “ (rows <= 100) ” 
  &&  “ ((Zlength (matrix)) = rows) ” 
  &&  “ ((Zlength (sizes)) = rows) ” 
  &&  “ (row_sizes_match_87 matrix sizes ) ” 
  &&  “ (problem_87_pre_z matrix x ) ” 
  &&  “ (0 <= (total_cells_prefix_87 (matrix) (rows))) ” 
  &&  “ ((((total_cells_prefix_87 (matrix) (rows)) * 2 ) + 2 ) < INT_MAX) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < rows)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100))) ” 
  &&  “ forall (r_2: Z) , forall (c: Z) , (((((0 <= r_2) /\ (r_2 < rows)) /\ (0 <= c)) /\ (c < (Znth r_2 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_2 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_2 matrix __default__List_Z) 0) <= INT_MAX))) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.full lst rows matrix )
  **  (IntArray.full row_sizes rows sizes )
.

Definition get_row_partial_solve_wit_3 := get_row_partial_solve_wit_3_pure -> get_row_partial_solve_wit_3_aux.

Definition get_row_partial_solve_wit_4 := 
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (output_l: (@list Z)) (row_ptr: Z) (row: (@list Z)) (total: Z) (rows: Z) (out_len: Z) (output_size: Z) (i: Z) (x: Z) (out: Z) (data: Z) (lst: Z) (row_sizes: Z) (PreH1 : (total = (total_cells_prefix_87 (matrix) (rows)))) (PreH2 : (out_len = (output_size * 2 ))) (PreH3 : (0 <= i)) (PreH4 : (i < rows)) (PreH5 : (0 <= output_size)) (PreH6 : (output_size <= total)) (PreH7 : (0 <= out_len)) (PreH8 : (out_len <= (total * 2 ))) (PreH9 : (prefix_state_87 matrix x i output_l )) (PreH10 : ((Zlength (output_l)) = out_len)) (PreH11 : (row = (Znth (i) (matrix) ((@nil Z))))) (PreH12 : ((Zlength (row)) = (Znth i sizes 0))) (PreH13 : (0 <= (Znth i sizes 0))) (PreH14 : ((Znth i sizes 0) <= 100)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.missing_i lst rows i row_ptr matrix )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Znth i sizes 0) row )
  **  (IntArray.full row_sizes rows sizes )
  **  (IntArray.seg data 0 out_len output_l )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
|--
  “ (total = (total_cells_prefix_87 (matrix) (rows))) ” 
  &&  “ (out_len = (output_size * 2 )) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < rows) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= total) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len <= (total * 2 )) ” 
  &&  “ (prefix_state_87 matrix x i output_l ) ” 
  &&  “ ((Zlength (output_l)) = out_len) ” 
  &&  “ (row = (Znth (i) (matrix) ((@nil Z)))) ” 
  &&  “ ((Zlength (row)) = (Znth i sizes 0)) ” 
  &&  “ (0 <= (Znth i sizes 0)) ” 
  &&  “ ((Znth i sizes 0) <= 100) ”
  &&  (((row_sizes + (i * sizeof(INT) ) )) # Int  |-> (Znth i sizes 0))
  **  (IntArray.missing_i row_sizes i 0 rows sizes )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.missing_i lst rows i row_ptr matrix )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Znth i sizes 0) row )
  **  (IntArray.seg data 0 out_len output_l )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
.

Definition get_row_partial_solve_wit_5 := 
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_sizes: Z) (lst: Z) (row_ptr: Z) (data: Z) (out: Z) (row: (@list Z)) (x: Z) (output_l: (@list Z)) (i: Z) (j: Z) (output_size: Z) (out_len: Z) (rows: Z) (total: Z) (PreH1 : (j >= 0)) (PreH2 : (total = (total_cells_prefix_87 (matrix) (rows)))) (PreH3 : (out_len = (output_size * 2 ))) (PreH4 : ((-1) <= j)) (PreH5 : (j < (Znth i sizes 0))) (PreH6 : (0 <= i)) (PreH7 : (i < rows)) (PreH8 : (0 <= output_size)) (PreH9 : (output_size <= total)) (PreH10 : (0 <= out_len)) (PreH11 : (out_len <= (total * 2 ))) (PreH12 : (scan_state_87 matrix x i j output_l )) (PreH13 : ((Zlength (output_l)) = out_len)) (PreH14 : (row = (Znth (i) (matrix) ((@nil Z))))) (PreH15 : ((Zlength (row)) = (Znth i sizes 0))) (PreH16 : (0 <= (Znth i sizes 0))) (PreH17 : ((Znth i sizes 0) <= 100)) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.missing_i lst rows i row_ptr matrix )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Znth i sizes 0) row )
  **  (IntArray.full row_sizes rows sizes )
  **  (IntArray.seg data 0 out_len output_l )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
|--
  “ (j >= 0) ” 
  &&  “ (total = (total_cells_prefix_87 (matrix) (rows))) ” 
  &&  “ (out_len = (output_size * 2 )) ” 
  &&  “ ((-1) <= j) ” 
  &&  “ (j < (Znth i sizes 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < rows) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= total) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len <= (total * 2 )) ” 
  &&  “ (scan_state_87 matrix x i j output_l ) ” 
  &&  “ ((Zlength (output_l)) = out_len) ” 
  &&  “ (row = (Znth (i) (matrix) ((@nil Z)))) ” 
  &&  “ ((Zlength (row)) = (Znth i sizes 0)) ” 
  &&  “ (0 <= (Znth i sizes 0)) ” 
  &&  “ ((Znth i sizes 0) <= 100) ”
  &&  (((row_ptr + (j * sizeof(INT) ) )) # Int  |-> (Znth j row 0))
  **  (IntArray.missing_i row_ptr j 0 (Znth i sizes 0) row )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.missing_i lst rows i row_ptr matrix )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_sizes rows sizes )
  **  (IntArray.seg data 0 out_len output_l )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
.

Definition get_row_partial_solve_wit_6 := 
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_sizes: Z) (lst: Z) (row_ptr: Z) (data: Z) (out: Z) (row: (@list Z)) (x: Z) (output_l: (@list Z)) (i: Z) (j: Z) (output_size: Z) (out_len: Z) (rows: Z) (total: Z) (PreH1 : ((Znth j row 0) = x)) (PreH2 : (j >= 0)) (PreH3 : (total = (total_cells_prefix_87 (matrix) (rows)))) (PreH4 : (out_len = (output_size * 2 ))) (PreH5 : ((-1) <= j)) (PreH6 : (j < (Znth i sizes 0))) (PreH7 : (0 <= i)) (PreH8 : (i < rows)) (PreH9 : (0 <= output_size)) (PreH10 : (output_size <= total)) (PreH11 : (0 <= out_len)) (PreH12 : (out_len <= (total * 2 ))) (PreH13 : (scan_state_87 matrix x i j output_l )) (PreH14 : ((Zlength (output_l)) = out_len)) (PreH15 : (row = (Znth (i) (matrix) ((@nil Z))))) (PreH16 : ((Zlength (row)) = (Znth i sizes 0))) (PreH17 : (0 <= (Znth i sizes 0))) (PreH18 : ((Znth i sizes 0) <= 100)) ,
  (IntArray.full row_ptr (Znth i sizes 0) row )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.missing_i lst rows i row_ptr matrix )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_sizes rows sizes )
  **  (IntArray.seg data 0 out_len output_l )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
|--
  “ ((Znth j row 0) = x) ” 
  &&  “ (j >= 0) ” 
  &&  “ (total = (total_cells_prefix_87 (matrix) (rows))) ” 
  &&  “ (out_len = (output_size * 2 )) ” 
  &&  “ ((-1) <= j) ” 
  &&  “ (j < (Znth i sizes 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < rows) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= total) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len <= (total * 2 )) ” 
  &&  “ (scan_state_87 matrix x i j output_l ) ” 
  &&  “ ((Zlength (output_l)) = out_len) ” 
  &&  “ (row = (Znth (i) (matrix) ((@nil Z)))) ” 
  &&  “ ((Zlength (row)) = (Znth i sizes 0)) ” 
  &&  “ (0 <= (Znth i sizes 0)) ” 
  &&  “ ((Znth i sizes 0) <= 100) ”
  &&  (((data + (out_len * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg data (out_len + 1 ) ((total * 2 ) + 2 ) )
  **  (IntArray.full row_ptr (Znth i sizes 0) row )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.missing_i lst rows i row_ptr matrix )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_sizes rows sizes )
  **  (IntArray.seg data 0 out_len output_l )
.

Definition get_row_partial_solve_wit_7 := 
forall (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_sizes: Z) (lst: Z) (row_ptr: Z) (data: Z) (out: Z) (row: (@list Z)) (x: Z) (output_l: (@list Z)) (i: Z) (j: Z) (output_size: Z) (out_len: Z) (rows: Z) (total: Z) (PreH1 : ((Znth j row 0) = x)) (PreH2 : (j >= 0)) (PreH3 : (total = (total_cells_prefix_87 (matrix) (rows)))) (PreH4 : (out_len = (output_size * 2 ))) (PreH5 : ((-1) <= j)) (PreH6 : (j < (Znth i sizes 0))) (PreH7 : (0 <= i)) (PreH8 : (i < rows)) (PreH9 : (0 <= output_size)) (PreH10 : (output_size <= total)) (PreH11 : (0 <= out_len)) (PreH12 : (out_len <= (total * 2 ))) (PreH13 : (scan_state_87 matrix x i j output_l )) (PreH14 : ((Zlength (output_l)) = out_len)) (PreH15 : (row = (Znth (i) (matrix) ((@nil Z))))) (PreH16 : ((Zlength (row)) = (Znth i sizes 0))) (PreH17 : (0 <= (Znth i sizes 0))) (PreH18 : ((Znth i sizes 0) <= 100)) ,
  (IntArray.seg data 0 (out_len + 1 ) (app (output_l) ((cons (i) ((@nil Z))))) )
  **  (IntArray.undef_seg data (out_len + 1 ) ((total * 2 ) + 2 ) )
  **  (IntArray.full row_ptr (Znth i sizes 0) row )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.missing_i lst rows i row_ptr matrix )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_sizes rows sizes )
|--
  “ ((Znth j row 0) = x) ” 
  &&  “ (j >= 0) ” 
  &&  “ (total = (total_cells_prefix_87 (matrix) (rows))) ” 
  &&  “ (out_len = (output_size * 2 )) ” 
  &&  “ ((-1) <= j) ” 
  &&  “ (j < (Znth i sizes 0)) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < rows) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= total) ” 
  &&  “ (0 <= out_len) ” 
  &&  “ (out_len <= (total * 2 )) ” 
  &&  “ (scan_state_87 matrix x i j output_l ) ” 
  &&  “ ((Zlength (output_l)) = out_len) ” 
  &&  “ (row = (Znth (i) (matrix) ((@nil Z)))) ” 
  &&  “ ((Zlength (row)) = (Znth i sizes 0)) ” 
  &&  “ (0 <= (Znth i sizes 0)) ” 
  &&  “ ((Znth i sizes 0) <= 100) ”
  &&  (((data + ((out_len + 1 ) * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg data ((out_len + 1 ) + 1 ) ((total * 2 ) + 2 ) )
  **  (IntArray.seg data 0 (out_len + 1 ) (app (output_l) ((cons (i) ((@nil Z))))) )
  **  (IntArray.full row_ptr (Znth i sizes 0) row )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.missing_i lst rows i row_ptr matrix )
  **  (((lst + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_sizes rows sizes )
.

Module Type VC_Correct.

Include int_ptr_array2_Strategy_Correct.
Include int_array_Strategy_Correct.

Axiom proof_of_get_row_safety_wit_1 : get_row_safety_wit_1.
Axiom proof_of_get_row_safety_wit_2 : get_row_safety_wit_2.
Axiom proof_of_get_row_safety_wit_3 : get_row_safety_wit_3.
Axiom proof_of_get_row_safety_wit_4 : get_row_safety_wit_4.
Axiom proof_of_get_row_safety_wit_5 : get_row_safety_wit_5.
Axiom proof_of_get_row_safety_wit_6 : get_row_safety_wit_6.
Axiom proof_of_get_row_safety_wit_7 : get_row_safety_wit_7.
Axiom proof_of_get_row_safety_wit_8 : get_row_safety_wit_8.
Axiom proof_of_get_row_safety_wit_9 : get_row_safety_wit_9.
Axiom proof_of_get_row_safety_wit_10 : get_row_safety_wit_10.
Axiom proof_of_get_row_safety_wit_11 : get_row_safety_wit_11.
Axiom proof_of_get_row_safety_wit_12 : get_row_safety_wit_12.
Axiom proof_of_get_row_safety_wit_13 : get_row_safety_wit_13.
Axiom proof_of_get_row_safety_wit_14 : get_row_safety_wit_14.
Axiom proof_of_get_row_safety_wit_15 : get_row_safety_wit_15.
Axiom proof_of_get_row_safety_wit_16 : get_row_safety_wit_16.
Axiom proof_of_get_row_safety_wit_17 : get_row_safety_wit_17.
Axiom proof_of_get_row_safety_wit_18 : get_row_safety_wit_18.
Axiom proof_of_get_row_safety_wit_19 : get_row_safety_wit_19.
Axiom proof_of_get_row_safety_wit_20 : get_row_safety_wit_20.
Axiom proof_of_get_row_safety_wit_21 : get_row_safety_wit_21.
Axiom proof_of_get_row_safety_wit_22 : get_row_safety_wit_22.
Axiom proof_of_get_row_safety_wit_23 : get_row_safety_wit_23.
Axiom proof_of_get_row_safety_wit_24 : get_row_safety_wit_24.
Axiom proof_of_get_row_safety_wit_25 : get_row_safety_wit_25.
Axiom proof_of_get_row_safety_wit_26 : get_row_safety_wit_26.
Axiom proof_of_get_row_entail_wit_1 : get_row_entail_wit_1.
Axiom proof_of_get_row_entail_wit_2 : get_row_entail_wit_2.
Axiom proof_of_get_row_entail_wit_3 : get_row_entail_wit_3.
Axiom proof_of_get_row_entail_wit_4 : get_row_entail_wit_4.
Axiom proof_of_get_row_entail_wit_5 : get_row_entail_wit_5.
Axiom proof_of_get_row_entail_wit_6_1 : get_row_entail_wit_6_1.
Axiom proof_of_get_row_entail_wit_6_2 : get_row_entail_wit_6_2.
Axiom proof_of_get_row_entail_wit_7 : get_row_entail_wit_7.
Axiom proof_of_get_row_return_wit_1 : get_row_return_wit_1.
Axiom proof_of_get_row_partial_solve_wit_1 : get_row_partial_solve_wit_1.
Axiom proof_of_get_row_partial_solve_wit_2 : get_row_partial_solve_wit_2.
Axiom proof_of_get_row_partial_solve_wit_3_pure : get_row_partial_solve_wit_3_pure.
Axiom proof_of_get_row_partial_solve_wit_3 : get_row_partial_solve_wit_3.
Axiom proof_of_get_row_partial_solve_wit_4 : get_row_partial_solve_wit_4.
Axiom proof_of_get_row_partial_solve_wit_5 : get_row_partial_solve_wit_5.
Axiom proof_of_get_row_partial_solve_wit_6 : get_row_partial_solve_wit_6.
Axiom proof_of_get_row_partial_solve_wit_7 : get_row_partial_solve_wit_7.

End VC_Correct.
