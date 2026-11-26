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
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (i: Z) (PreH1 : (i < rows_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= rows_pre)) (PreH4 : (0 <= total)) (PreH5 : (total = (total_cells_prefix_87 (matrix) (i)))) (PreH6 : (row_sizes_match_87 matrix sizes )) (PreH7 : (0 <= (Znth i sizes 0))) (PreH8 : ((Znth i sizes 0) <= 100)) (PreH9 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) ,
  (IntArray.full row_sizes_pre rows_pre sizes )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
|--
  “ ((total + (Znth i sizes 0) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (total + (Znth i sizes 0) )) ”
) \/
(
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (i: Z) (PreH1 : (i < rows_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= rows_pre)) (PreH4 : (0 <= total)) (PreH5 : (total = (total_cells_prefix_87 (matrix) (i)))) (PreH6 : (row_sizes_match_87 matrix sizes )) (PreH7 : (0 <= (Znth i sizes 0))) (PreH8 : ((Znth i sizes 0) <= 100)) (PreH9 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) ,
  (IntArray.full row_sizes_pre rows_pre sizes )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
|--
  “ ((total + (Znth i sizes 0) ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (total + (Znth i sizes 0) )) ”
).

Definition get_row_safety_wit_3_split_goal_1 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (i: Z) (PreH1 : (i < rows_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= rows_pre)) (PreH4 : (0 <= total)) (PreH5 : (total = (total_cells_prefix_87 (matrix) (i)))) (PreH6 : (row_sizes_match_87 matrix sizes )) (PreH7 : (0 <= (Znth i sizes 0))) (PreH8 : ((Znth i sizes 0) <= 100)) (PreH9 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) ,
  (IntArray.full row_sizes_pre rows_pre sizes )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
|--
  “ ((total + (Znth i sizes 0) ) <= INT_MAX) ”
.

Definition get_row_safety_wit_3_split_goal_2 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (i: Z) (PreH1 : (i < rows_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= rows_pre)) (PreH4 : (0 <= total)) (PreH5 : (total = (total_cells_prefix_87 (matrix) (i)))) (PreH6 : (row_sizes_match_87 matrix sizes )) (PreH7 : (0 <= (Znth i sizes 0))) (PreH8 : ((Znth i sizes 0) <= 100)) (PreH9 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) ,
  (IntArray.full row_sizes_pre rows_pre sizes )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
|--
  “ ((INT_MIN) <= (total + (Znth i sizes 0) )) ”
.

Definition get_row_safety_wit_4 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (i: Z) (PreH1 : (i < rows_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= rows_pre)) (PreH4 : (0 <= total)) (PreH5 : (total = (total_cells_prefix_87 (matrix) (i)))) (PreH6 : (row_sizes_match_87 matrix sizes )) (PreH7 : (0 <= (Znth i sizes 0))) (PreH8 : ((Znth i sizes 0) <= 100)) (PreH9 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) ,
  (IntArray.full row_sizes_pre rows_pre sizes )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "total" ) )) # Int  |-> (total + (Znth i sizes 0) ))
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition get_row_safety_wit_5 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= total)) (PreH3 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH4 : (((total * 2 ) + 2 ) < INT_MAX)) (PreH5 : (row_sizes_match_87 matrix sizes )) (PreH6 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) ,
  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition get_row_safety_wit_6 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= total)) (PreH3 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH4 : (((total * 2 ) + 2 ) < INT_MAX)) (PreH5 : (row_sizes_match_87 matrix sizes )) (PreH6 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) ,
  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
|--
  “ (((total * 2 ) + 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= ((total * 2 ) + 2 )) ”
.

Definition get_row_safety_wit_7 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= total)) (PreH3 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH4 : (((total * 2 ) + 2 ) < INT_MAX)) (PreH5 : (row_sizes_match_87 matrix sizes )) (PreH6 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) ,
  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
|--
  “ ((total * 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (total * 2 )) ”
.

Definition get_row_safety_wit_8 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= total)) (PreH3 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH4 : (((total * 2 ) + 2 ) < INT_MAX)) (PreH5 : (row_sizes_match_87 matrix sizes )) (PreH6 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) ,
  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition get_row_safety_wit_9 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= total)) (PreH3 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH4 : (((total * 2 ) + 2 ) < INT_MAX)) (PreH5 : (row_sizes_match_87 matrix sizes )) (PreH6 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) ,
  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition get_row_safety_wit_10 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (0 <= total)) (PreH4 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH5 : (((total * 2 ) + 2 ) < INT_MAX)) (PreH6 : (row_sizes_match_87 matrix sizes )) (PreH7 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) ,
  ((( &( "output_size" ) )) # Int  |->_)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_2 ((total * 2 ) + 2 ) )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition get_row_safety_wit_11 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (0 <= total)) (PreH4 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH5 : (((total * 2 ) + 2 ) < INT_MAX)) (PreH6 : (row_sizes_match_87 matrix sizes )) (PreH7 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) ,
  ((( &( "out_len" ) )) # Int  |->_)
  **  ((( &( "output_size" ) )) # Int  |-> 0)
  **  ((( &( "data" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval_2 ((total * 2 ) + 2 ) )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition get_row_safety_wit_12 := 
forall (matrix: (@list (@list Z))) (output_l: (@list Z)) (x: Z) (out_len: Z) (output_size: Z) (data: Z) (total: Z) (PreH1 : (prefix_state_87 matrix x 0 output_l )) (PreH2 : (output_l = (@nil Z))) (PreH3 : (out_len = (Zlength (output_l)))) (PreH4 : ((output_size * 2 ) = (Zlength (output_l)))) ,
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  (IntArray.seg data 0 out_len output_l )
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition get_row_safety_wit_13 := 
forall (rows_pre: Z) (lst_pre: Z) (matrix: (@list (@list Z))) (row_size_i: Z) (i: Z) (row_ptr: Z) (PreH1 : (0 <= row_size_i)) (PreH2 : (row_size_i <= 100)) (PreH3 : (row_size_i = (Zlength ((Znth (i) (matrix) ((@nil Z))))))) ,
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "row_size_i" ) )) # Int  |-> row_size_i)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "row_ptr" ) )) # Ptr  |-> row_ptr)
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr row_size_i (Znth (i) (matrix) ((@nil Z))) )
|--
  “ ((row_size_i - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (row_size_i - 1 )) ”
.

Definition get_row_safety_wit_14 := 
forall (rows_pre: Z) (lst_pre: Z) (matrix: (@list (@list Z))) (row_size_i: Z) (i: Z) (row_ptr: Z) (PreH1 : (0 <= row_size_i)) (PreH2 : (row_size_i <= 100)) (PreH3 : (row_size_i = (Zlength ((Znth (i) (matrix) ((@nil Z))))))) ,
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "row_size_i" ) )) # Int  |-> row_size_i)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "row_ptr" ) )) # Ptr  |-> row_ptr)
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr row_size_i (Znth (i) (matrix) ((@nil Z))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition get_row_safety_wit_15 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_ptr: Z) (output_l: (@list Z)) (data: Z) (out: Z) (out_len: Z) (output_size: Z) (j: Z) (total: Z) (row_size_i: Z) (i: Z) (PreH1 : (0 <= i)) (PreH2 : (i < rows_pre)) (PreH3 : (row_size_i = (Zlength ((Znth (i) (matrix) ((@nil Z))))))) (PreH4 : (0 <= total)) (PreH5 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH6 : (row_sizes_match_87 matrix sizes )) (PreH7 : (0 <= (Znth i sizes 0))) (PreH8 : ((Znth i sizes 0) <= 100)) (PreH9 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH10 : ((-1) <= j)) (PreH11 : (j < row_size_i)) (PreH12 : (0 <= output_size)) (PreH13 : (out_len = (output_size * 2 ))) (PreH14 : (output_size <= total)) (PreH15 : (scan_state_87 matrix x_pre i j output_l )) (PreH16 : (out_len = (Zlength (output_l)))) (PreH17 : ((output_size * 2 ) = (Zlength (output_l)))) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "row_size_i" ) )) # Int  |-> row_size_i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "row_ptr" ) )) # Ptr  |-> row_ptr)
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr row_size_i (Znth (i) (matrix) ((@nil Z))) )
  **  (IntArray.seg data 0 out_len output_l )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition get_row_safety_wit_16 := 
(
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_ptr: Z) (output_l: (@list Z)) (data: Z) (out: Z) (out_len: Z) (output_size: Z) (j: Z) (total: Z) (row_size_i: Z) (i: Z) (PreH1 : ((Znth j (Znth (i) (matrix) ((@nil Z))) 0) = x_pre)) (PreH2 : (j >= 0)) (PreH3 : (0 <= i)) (PreH4 : (i < rows_pre)) (PreH5 : (row_size_i = (Zlength ((Znth (i) (matrix) ((@nil Z))))))) (PreH6 : (0 <= total)) (PreH7 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH8 : (row_sizes_match_87 matrix sizes )) (PreH9 : (0 <= (Znth i sizes 0))) (PreH10 : ((Znth i sizes 0) <= 100)) (PreH11 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH12 : ((-1) <= j)) (PreH13 : (j < row_size_i)) (PreH14 : (0 <= output_size)) (PreH15 : (out_len = (output_size * 2 ))) (PreH16 : (output_size <= total)) (PreH17 : (scan_state_87 matrix x_pre i j output_l )) (PreH18 : (out_len = (Zlength (output_l)))) (PreH19 : ((output_size * 2 ) = (Zlength (output_l)))) ,
  (IntArray.seg data 0 (out_len + 1 ) (app (output_l) ((cons (i) ((@nil Z))))) )
  **  (IntArray.undef_seg data (out_len + 1 ) ((total * 2 ) + 2 ) )
  **  (IntArray.full row_ptr row_size_i (Znth (i) (matrix) ((@nil Z))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "row_size_i" ) )) # Int  |-> row_size_i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "row_ptr" ) )) # Ptr  |-> row_ptr)
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
|--
  “ ((out_len + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_len + 1 )) ”
) \/
(
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_ptr: Z) (output_l: (@list Z)) (data: Z) (out: Z) (out_len: Z) (output_size: Z) (j: Z) (total: Z) (row_size_i: Z) (i: Z) (PreH1 : ((Znth j (Znth (i) (matrix) ((@nil Z))) 0) = x_pre)) (PreH2 : (j >= 0)) (PreH3 : (0 <= i)) (PreH4 : (i < rows_pre)) (PreH5 : (row_size_i = (Zlength ((Znth (i) (matrix) ((@nil Z))))))) (PreH6 : (0 <= total)) (PreH7 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH8 : (row_sizes_match_87 matrix sizes )) (PreH9 : (0 <= (Znth i sizes 0))) (PreH10 : ((Znth i sizes 0) <= 100)) (PreH11 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH12 : ((-1) <= j)) (PreH13 : (j < row_size_i)) (PreH14 : (0 <= output_size)) (PreH15 : (out_len = (output_size * 2 ))) (PreH16 : (output_size <= total)) (PreH17 : (scan_state_87 matrix x_pre i j output_l )) (PreH18 : (out_len = (Zlength (output_l)))) (PreH19 : ((output_size * 2 ) = (Zlength (output_l)))) ,
  (IntArray.seg data 0 (out_len + 1 ) (app (output_l) ((cons (i) ((@nil Z))))) )
  **  (IntArray.undef_seg data (out_len + 1 ) ((total * 2 ) + 2 ) )
  **  (IntArray.full row_ptr row_size_i (Znth (i) (matrix) ((@nil Z))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "row_size_i" ) )) # Int  |-> row_size_i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "row_ptr" ) )) # Ptr  |-> row_ptr)
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
|--
  “ ((out_len + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_len + 1 )) ”
).

Definition get_row_safety_wit_16_split_goal_1 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_ptr: Z) (output_l: (@list Z)) (data: Z) (out: Z) (out_len: Z) (output_size: Z) (j: Z) (total: Z) (row_size_i: Z) (i: Z) (PreH1 : ((Znth j (Znth (i) (matrix) ((@nil Z))) 0) = x_pre)) (PreH2 : (j >= 0)) (PreH3 : (0 <= i)) (PreH4 : (i < rows_pre)) (PreH5 : (row_size_i = (Zlength ((Znth (i) (matrix) ((@nil Z))))))) (PreH6 : (0 <= total)) (PreH7 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH8 : (row_sizes_match_87 matrix sizes )) (PreH9 : (0 <= (Znth i sizes 0))) (PreH10 : ((Znth i sizes 0) <= 100)) (PreH11 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH12 : ((-1) <= j)) (PreH13 : (j < row_size_i)) (PreH14 : (0 <= output_size)) (PreH15 : (out_len = (output_size * 2 ))) (PreH16 : (output_size <= total)) (PreH17 : (scan_state_87 matrix x_pre i j output_l )) (PreH18 : (out_len = (Zlength (output_l)))) (PreH19 : ((output_size * 2 ) = (Zlength (output_l)))) ,
  (IntArray.seg data 0 (out_len + 1 ) (app (output_l) ((cons (i) ((@nil Z))))) )
  **  (IntArray.undef_seg data (out_len + 1 ) ((total * 2 ) + 2 ) )
  **  (IntArray.full row_ptr row_size_i (Znth (i) (matrix) ((@nil Z))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "row_size_i" ) )) # Int  |-> row_size_i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "row_ptr" ) )) # Ptr  |-> row_ptr)
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
|--
  “ ((out_len + 1 ) <= INT_MAX) ”
.

Definition get_row_safety_wit_16_split_goal_2 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_ptr: Z) (output_l: (@list Z)) (data: Z) (out: Z) (out_len: Z) (output_size: Z) (j: Z) (total: Z) (row_size_i: Z) (i: Z) (PreH1 : ((Znth j (Znth (i) (matrix) ((@nil Z))) 0) = x_pre)) (PreH2 : (j >= 0)) (PreH3 : (0 <= i)) (PreH4 : (i < rows_pre)) (PreH5 : (row_size_i = (Zlength ((Znth (i) (matrix) ((@nil Z))))))) (PreH6 : (0 <= total)) (PreH7 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH8 : (row_sizes_match_87 matrix sizes )) (PreH9 : (0 <= (Znth i sizes 0))) (PreH10 : ((Znth i sizes 0) <= 100)) (PreH11 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH12 : ((-1) <= j)) (PreH13 : (j < row_size_i)) (PreH14 : (0 <= output_size)) (PreH15 : (out_len = (output_size * 2 ))) (PreH16 : (output_size <= total)) (PreH17 : (scan_state_87 matrix x_pre i j output_l )) (PreH18 : (out_len = (Zlength (output_l)))) (PreH19 : ((output_size * 2 ) = (Zlength (output_l)))) ,
  (IntArray.seg data 0 (out_len + 1 ) (app (output_l) ((cons (i) ((@nil Z))))) )
  **  (IntArray.undef_seg data (out_len + 1 ) ((total * 2 ) + 2 ) )
  **  (IntArray.full row_ptr row_size_i (Znth (i) (matrix) ((@nil Z))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "row_size_i" ) )) # Int  |-> row_size_i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "row_ptr" ) )) # Ptr  |-> row_ptr)
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
|--
  “ ((INT_MIN) <= (out_len + 1 )) ”
.

Definition get_row_safety_wit_17 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_ptr: Z) (output_l: (@list Z)) (data: Z) (out: Z) (out_len: Z) (output_size: Z) (j: Z) (total: Z) (row_size_i: Z) (i: Z) (PreH1 : ((Znth j (Znth (i) (matrix) ((@nil Z))) 0) = x_pre)) (PreH2 : (j >= 0)) (PreH3 : (0 <= i)) (PreH4 : (i < rows_pre)) (PreH5 : (row_size_i = (Zlength ((Znth (i) (matrix) ((@nil Z))))))) (PreH6 : (0 <= total)) (PreH7 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH8 : (row_sizes_match_87 matrix sizes )) (PreH9 : (0 <= (Znth i sizes 0))) (PreH10 : ((Znth i sizes 0) <= 100)) (PreH11 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH12 : ((-1) <= j)) (PreH13 : (j < row_size_i)) (PreH14 : (0 <= output_size)) (PreH15 : (out_len = (output_size * 2 ))) (PreH16 : (output_size <= total)) (PreH17 : (scan_state_87 matrix x_pre i j output_l )) (PreH18 : (out_len = (Zlength (output_l)))) (PreH19 : ((output_size * 2 ) = (Zlength (output_l)))) ,
  (IntArray.seg data 0 (out_len + 1 ) (app (output_l) ((cons (i) ((@nil Z))))) )
  **  (IntArray.undef_seg data (out_len + 1 ) ((total * 2 ) + 2 ) )
  **  (IntArray.full row_ptr row_size_i (Znth (i) (matrix) ((@nil Z))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "row_size_i" ) )) # Int  |-> row_size_i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "row_ptr" ) )) # Ptr  |-> row_ptr)
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition get_row_safety_wit_18 := 
(
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_ptr: Z) (output_l: (@list Z)) (data: Z) (out: Z) (out_len: Z) (output_size: Z) (j: Z) (total: Z) (row_size_i: Z) (i: Z) (PreH1 : ((Znth j (Znth (i) (matrix) ((@nil Z))) 0) = x_pre)) (PreH2 : (j >= 0)) (PreH3 : (0 <= i)) (PreH4 : (i < rows_pre)) (PreH5 : (row_size_i = (Zlength ((Znth (i) (matrix) ((@nil Z))))))) (PreH6 : (0 <= total)) (PreH7 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH8 : (row_sizes_match_87 matrix sizes )) (PreH9 : (0 <= (Znth i sizes 0))) (PreH10 : ((Znth i sizes 0) <= 100)) (PreH11 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH12 : ((-1) <= j)) (PreH13 : (j < row_size_i)) (PreH14 : (0 <= output_size)) (PreH15 : (out_len = (output_size * 2 ))) (PreH16 : (output_size <= total)) (PreH17 : (scan_state_87 matrix x_pre i j output_l )) (PreH18 : (out_len = (Zlength (output_l)))) (PreH19 : ((output_size * 2 ) = (Zlength (output_l)))) ,
  (IntArray.seg data 0 ((out_len + 1 ) + 1 ) (app ((app (output_l) ((cons (i) ((@nil Z)))))) ((cons (j) ((@nil Z))))) )
  **  (IntArray.undef_seg data ((out_len + 1 ) + 1 ) ((total * 2 ) + 2 ) )
  **  (IntArray.full row_ptr row_size_i (Znth (i) (matrix) ((@nil Z))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "row_size_i" ) )) # Int  |-> row_size_i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "row_ptr" ) )) # Ptr  |-> row_ptr)
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
|--
  “ ((out_len + 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_len + 2 )) ”
) \/
(
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_ptr: Z) (output_l: (@list Z)) (data: Z) (out: Z) (out_len: Z) (output_size: Z) (j: Z) (total: Z) (row_size_i: Z) (i: Z) (PreH1 : ((Znth j (Znth (i) (matrix) ((@nil Z))) 0) = x_pre)) (PreH2 : (j >= 0)) (PreH3 : (0 <= i)) (PreH4 : (i < rows_pre)) (PreH5 : (row_size_i = (Zlength ((Znth (i) (matrix) ((@nil Z))))))) (PreH6 : (0 <= total)) (PreH7 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH8 : (row_sizes_match_87 matrix sizes )) (PreH9 : (0 <= (Znth i sizes 0))) (PreH10 : ((Znth i sizes 0) <= 100)) (PreH11 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH12 : ((-1) <= j)) (PreH13 : (j < row_size_i)) (PreH14 : (0 <= output_size)) (PreH15 : (out_len = (output_size * 2 ))) (PreH16 : (output_size <= total)) (PreH17 : (scan_state_87 matrix x_pre i j output_l )) (PreH18 : (out_len = (Zlength (output_l)))) (PreH19 : ((output_size * 2 ) = (Zlength (output_l)))) ,
  (IntArray.seg data 0 ((out_len + 1 ) + 1 ) (app ((app (output_l) ((cons (i) ((@nil Z)))))) ((cons (j) ((@nil Z))))) )
  **  (IntArray.undef_seg data ((out_len + 1 ) + 1 ) ((total * 2 ) + 2 ) )
  **  (IntArray.full row_ptr row_size_i (Znth (i) (matrix) ((@nil Z))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "row_size_i" ) )) # Int  |-> row_size_i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "row_ptr" ) )) # Ptr  |-> row_ptr)
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
|--
  “ ((out_len + 2 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out_len + 2 )) ”
).

Definition get_row_safety_wit_18_split_goal_1 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_ptr: Z) (output_l: (@list Z)) (data: Z) (out: Z) (out_len: Z) (output_size: Z) (j: Z) (total: Z) (row_size_i: Z) (i: Z) (PreH1 : ((Znth j (Znth (i) (matrix) ((@nil Z))) 0) = x_pre)) (PreH2 : (j >= 0)) (PreH3 : (0 <= i)) (PreH4 : (i < rows_pre)) (PreH5 : (row_size_i = (Zlength ((Znth (i) (matrix) ((@nil Z))))))) (PreH6 : (0 <= total)) (PreH7 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH8 : (row_sizes_match_87 matrix sizes )) (PreH9 : (0 <= (Znth i sizes 0))) (PreH10 : ((Znth i sizes 0) <= 100)) (PreH11 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH12 : ((-1) <= j)) (PreH13 : (j < row_size_i)) (PreH14 : (0 <= output_size)) (PreH15 : (out_len = (output_size * 2 ))) (PreH16 : (output_size <= total)) (PreH17 : (scan_state_87 matrix x_pre i j output_l )) (PreH18 : (out_len = (Zlength (output_l)))) (PreH19 : ((output_size * 2 ) = (Zlength (output_l)))) ,
  (IntArray.seg data 0 ((out_len + 1 ) + 1 ) (app ((app (output_l) ((cons (i) ((@nil Z)))))) ((cons (j) ((@nil Z))))) )
  **  (IntArray.undef_seg data ((out_len + 1 ) + 1 ) ((total * 2 ) + 2 ) )
  **  (IntArray.full row_ptr row_size_i (Znth (i) (matrix) ((@nil Z))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "row_size_i" ) )) # Int  |-> row_size_i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "row_ptr" ) )) # Ptr  |-> row_ptr)
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
|--
  “ ((out_len + 2 ) <= INT_MAX) ”
.

Definition get_row_safety_wit_18_split_goal_2 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_ptr: Z) (output_l: (@list Z)) (data: Z) (out: Z) (out_len: Z) (output_size: Z) (j: Z) (total: Z) (row_size_i: Z) (i: Z) (PreH1 : ((Znth j (Znth (i) (matrix) ((@nil Z))) 0) = x_pre)) (PreH2 : (j >= 0)) (PreH3 : (0 <= i)) (PreH4 : (i < rows_pre)) (PreH5 : (row_size_i = (Zlength ((Znth (i) (matrix) ((@nil Z))))))) (PreH6 : (0 <= total)) (PreH7 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH8 : (row_sizes_match_87 matrix sizes )) (PreH9 : (0 <= (Znth i sizes 0))) (PreH10 : ((Znth i sizes 0) <= 100)) (PreH11 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH12 : ((-1) <= j)) (PreH13 : (j < row_size_i)) (PreH14 : (0 <= output_size)) (PreH15 : (out_len = (output_size * 2 ))) (PreH16 : (output_size <= total)) (PreH17 : (scan_state_87 matrix x_pre i j output_l )) (PreH18 : (out_len = (Zlength (output_l)))) (PreH19 : ((output_size * 2 ) = (Zlength (output_l)))) ,
  (IntArray.seg data 0 ((out_len + 1 ) + 1 ) (app ((app (output_l) ((cons (i) ((@nil Z)))))) ((cons (j) ((@nil Z))))) )
  **  (IntArray.undef_seg data ((out_len + 1 ) + 1 ) ((total * 2 ) + 2 ) )
  **  (IntArray.full row_ptr row_size_i (Znth (i) (matrix) ((@nil Z))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "row_size_i" ) )) # Int  |-> row_size_i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "row_ptr" ) )) # Ptr  |-> row_ptr)
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
|--
  “ ((INT_MIN) <= (out_len + 2 )) ”
.

Definition get_row_safety_wit_19 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_ptr: Z) (output_l: (@list Z)) (data: Z) (out: Z) (out_len: Z) (output_size: Z) (j: Z) (total: Z) (row_size_i: Z) (i: Z) (PreH1 : ((Znth j (Znth (i) (matrix) ((@nil Z))) 0) = x_pre)) (PreH2 : (j >= 0)) (PreH3 : (0 <= i)) (PreH4 : (i < rows_pre)) (PreH5 : (row_size_i = (Zlength ((Znth (i) (matrix) ((@nil Z))))))) (PreH6 : (0 <= total)) (PreH7 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH8 : (row_sizes_match_87 matrix sizes )) (PreH9 : (0 <= (Znth i sizes 0))) (PreH10 : ((Znth i sizes 0) <= 100)) (PreH11 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH12 : ((-1) <= j)) (PreH13 : (j < row_size_i)) (PreH14 : (0 <= output_size)) (PreH15 : (out_len = (output_size * 2 ))) (PreH16 : (output_size <= total)) (PreH17 : (scan_state_87 matrix x_pre i j output_l )) (PreH18 : (out_len = (Zlength (output_l)))) (PreH19 : ((output_size * 2 ) = (Zlength (output_l)))) ,
  (IntArray.seg data 0 ((out_len + 1 ) + 1 ) (app ((app (output_l) ((cons (i) ((@nil Z)))))) ((cons (j) ((@nil Z))))) )
  **  (IntArray.undef_seg data ((out_len + 1 ) + 1 ) ((total * 2 ) + 2 ) )
  **  (IntArray.full row_ptr row_size_i (Znth (i) (matrix) ((@nil Z))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "row_size_i" ) )) # Int  |-> row_size_i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "row_ptr" ) )) # Ptr  |-> row_ptr)
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition get_row_safety_wit_20 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_ptr: Z) (output_l: (@list Z)) (data: Z) (out: Z) (out_len: Z) (output_size: Z) (j: Z) (total: Z) (row_size_i: Z) (i: Z) (PreH1 : ((Znth j (Znth (i) (matrix) ((@nil Z))) 0) = x_pre)) (PreH2 : (j >= 0)) (PreH3 : (0 <= i)) (PreH4 : (i < rows_pre)) (PreH5 : (row_size_i = (Zlength ((Znth (i) (matrix) ((@nil Z))))))) (PreH6 : (0 <= total)) (PreH7 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH8 : (row_sizes_match_87 matrix sizes )) (PreH9 : (0 <= (Znth i sizes 0))) (PreH10 : ((Znth i sizes 0) <= 100)) (PreH11 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH12 : ((-1) <= j)) (PreH13 : (j < row_size_i)) (PreH14 : (0 <= output_size)) (PreH15 : (out_len = (output_size * 2 ))) (PreH16 : (output_size <= total)) (PreH17 : (scan_state_87 matrix x_pre i j output_l )) (PreH18 : (out_len = (Zlength (output_l)))) (PreH19 : ((output_size * 2 ) = (Zlength (output_l)))) ,
  (IntArray.seg data 0 ((out_len + 1 ) + 1 ) (app ((app (output_l) ((cons (i) ((@nil Z)))))) ((cons (j) ((@nil Z))))) )
  **  (IntArray.undef_seg data ((out_len + 1 ) + 1 ) ((total * 2 ) + 2 ) )
  **  (IntArray.full row_ptr row_size_i (Znth (i) (matrix) ((@nil Z))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "row_size_i" ) )) # Int  |-> row_size_i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "out_len" ) )) # Int  |-> (out_len + 2 ))
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "row_ptr" ) )) # Ptr  |-> row_ptr)
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
|--
  “ ((output_size + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (output_size + 1 )) ”
.

Definition get_row_safety_wit_21 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_ptr: Z) (output_l: (@list Z)) (data: Z) (out: Z) (out_len: Z) (output_size: Z) (j: Z) (total: Z) (row_size_i: Z) (i: Z) (PreH1 : ((Znth j (Znth (i) (matrix) ((@nil Z))) 0) = x_pre)) (PreH2 : (j >= 0)) (PreH3 : (0 <= i)) (PreH4 : (i < rows_pre)) (PreH5 : (row_size_i = (Zlength ((Znth (i) (matrix) ((@nil Z))))))) (PreH6 : (0 <= total)) (PreH7 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH8 : (row_sizes_match_87 matrix sizes )) (PreH9 : (0 <= (Znth i sizes 0))) (PreH10 : ((Znth i sizes 0) <= 100)) (PreH11 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH12 : ((-1) <= j)) (PreH13 : (j < row_size_i)) (PreH14 : (0 <= output_size)) (PreH15 : (out_len = (output_size * 2 ))) (PreH16 : (output_size <= total)) (PreH17 : (scan_state_87 matrix x_pre i j output_l )) (PreH18 : (out_len = (Zlength (output_l)))) (PreH19 : ((output_size * 2 ) = (Zlength (output_l)))) ,
  (IntArray.seg data 0 ((out_len + 1 ) + 1 ) (app ((app (output_l) ((cons (i) ((@nil Z)))))) ((cons (j) ((@nil Z))))) )
  **  (IntArray.undef_seg data ((out_len + 1 ) + 1 ) ((total * 2 ) + 2 ) )
  **  (IntArray.full row_ptr row_size_i (Znth (i) (matrix) ((@nil Z))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "row_size_i" ) )) # Int  |-> row_size_i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "out_len" ) )) # Int  |-> (out_len + 2 ))
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "row_ptr" ) )) # Ptr  |-> row_ptr)
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition get_row_safety_wit_22 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_ptr: Z) (output_l: (@list Z)) (data: Z) (out: Z) (out_len: Z) (output_size: Z) (j: Z) (total: Z) (row_size_i: Z) (i: Z) (PreH1 : ((Znth j (Znth (i) (matrix) ((@nil Z))) 0) = x_pre)) (PreH2 : (j >= 0)) (PreH3 : (0 <= i)) (PreH4 : (i < rows_pre)) (PreH5 : (row_size_i = (Zlength ((Znth (i) (matrix) ((@nil Z))))))) (PreH6 : (0 <= total)) (PreH7 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH8 : (row_sizes_match_87 matrix sizes )) (PreH9 : (0 <= (Znth i sizes 0))) (PreH10 : ((Znth i sizes 0) <= 100)) (PreH11 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH12 : ((-1) <= j)) (PreH13 : (j < row_size_i)) (PreH14 : (0 <= output_size)) (PreH15 : (out_len = (output_size * 2 ))) (PreH16 : (output_size <= total)) (PreH17 : (scan_state_87 matrix x_pre i j output_l )) (PreH18 : (out_len = (Zlength (output_l)))) (PreH19 : ((output_size * 2 ) = (Zlength (output_l)))) ,
  (IntArray.seg data 0 ((out_len + 1 ) + 1 ) (app ((app (output_l) ((cons (i) ((@nil Z)))))) ((cons (j) ((@nil Z))))) )
  **  (IntArray.undef_seg data ((out_len + 1 ) + 1 ) ((total * 2 ) + 2 ) )
  **  (IntArray.full row_ptr row_size_i (Znth (i) (matrix) ((@nil Z))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "row_size_i" ) )) # Int  |-> row_size_i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "output_size" ) )) # Int  |-> (output_size + 1 ))
  **  ((( &( "out_len" ) )) # Int  |-> (out_len + 2 ))
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "row_ptr" ) )) # Ptr  |-> row_ptr)
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
|--
  “ ((j - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition get_row_safety_wit_23 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_ptr: Z) (output_l: (@list Z)) (data: Z) (out: Z) (out_len: Z) (output_size: Z) (j: Z) (total: Z) (row_size_i: Z) (i: Z) (PreH1 : ((Znth j (Znth (i) (matrix) ((@nil Z))) 0) = x_pre)) (PreH2 : (j >= 0)) (PreH3 : (0 <= i)) (PreH4 : (i < rows_pre)) (PreH5 : (row_size_i = (Zlength ((Znth (i) (matrix) ((@nil Z))))))) (PreH6 : (0 <= total)) (PreH7 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH8 : (row_sizes_match_87 matrix sizes )) (PreH9 : (0 <= (Znth i sizes 0))) (PreH10 : ((Znth i sizes 0) <= 100)) (PreH11 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH12 : ((-1) <= j)) (PreH13 : (j < row_size_i)) (PreH14 : (0 <= output_size)) (PreH15 : (out_len = (output_size * 2 ))) (PreH16 : (output_size <= total)) (PreH17 : (scan_state_87 matrix x_pre i j output_l )) (PreH18 : (out_len = (Zlength (output_l)))) (PreH19 : ((output_size * 2 ) = (Zlength (output_l)))) ,
  (IntArray.seg data 0 ((out_len + 1 ) + 1 ) (app ((app (output_l) ((cons (i) ((@nil Z)))))) ((cons (j) ((@nil Z))))) )
  **  (IntArray.undef_seg data ((out_len + 1 ) + 1 ) ((total * 2 ) + 2 ) )
  **  (IntArray.full row_ptr row_size_i (Znth (i) (matrix) ((@nil Z))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "row_size_i" ) )) # Int  |-> row_size_i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "output_size" ) )) # Int  |-> (output_size + 1 ))
  **  ((( &( "out_len" ) )) # Int  |-> (out_len + 2 ))
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "row_ptr" ) )) # Ptr  |-> row_ptr)
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition get_row_safety_wit_24 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_ptr: Z) (output_l: (@list Z)) (data: Z) (out: Z) (out_len: Z) (output_size: Z) (j: Z) (total: Z) (row_size_i: Z) (i: Z) (PreH1 : ((Znth j (Znth (i) (matrix) ((@nil Z))) 0) <> x_pre)) (PreH2 : (j >= 0)) (PreH3 : (0 <= i)) (PreH4 : (i < rows_pre)) (PreH5 : (row_size_i = (Zlength ((Znth (i) (matrix) ((@nil Z))))))) (PreH6 : (0 <= total)) (PreH7 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH8 : (row_sizes_match_87 matrix sizes )) (PreH9 : (0 <= (Znth i sizes 0))) (PreH10 : ((Znth i sizes 0) <= 100)) (PreH11 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH12 : ((-1) <= j)) (PreH13 : (j < row_size_i)) (PreH14 : (0 <= output_size)) (PreH15 : (out_len = (output_size * 2 ))) (PreH16 : (output_size <= total)) (PreH17 : (scan_state_87 matrix x_pre i j output_l )) (PreH18 : (out_len = (Zlength (output_l)))) (PreH19 : ((output_size * 2 ) = (Zlength (output_l)))) ,
  (IntArray.full row_ptr row_size_i (Znth (i) (matrix) ((@nil Z))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "row_size_i" ) )) # Int  |-> row_size_i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "row_ptr" ) )) # Ptr  |-> row_ptr)
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.seg data 0 out_len output_l )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
|--
  “ ((j - 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition get_row_safety_wit_25 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_ptr: Z) (output_l: (@list Z)) (data: Z) (out: Z) (out_len: Z) (output_size: Z) (j: Z) (total: Z) (row_size_i: Z) (i: Z) (PreH1 : ((Znth j (Znth (i) (matrix) ((@nil Z))) 0) <> x_pre)) (PreH2 : (j >= 0)) (PreH3 : (0 <= i)) (PreH4 : (i < rows_pre)) (PreH5 : (row_size_i = (Zlength ((Znth (i) (matrix) ((@nil Z))))))) (PreH6 : (0 <= total)) (PreH7 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH8 : (row_sizes_match_87 matrix sizes )) (PreH9 : (0 <= (Znth i sizes 0))) (PreH10 : ((Znth i sizes 0) <= 100)) (PreH11 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH12 : ((-1) <= j)) (PreH13 : (j < row_size_i)) (PreH14 : (0 <= output_size)) (PreH15 : (out_len = (output_size * 2 ))) (PreH16 : (output_size <= total)) (PreH17 : (scan_state_87 matrix x_pre i j output_l )) (PreH18 : (out_len = (Zlength (output_l)))) (PreH19 : ((output_size * 2 ) = (Zlength (output_l)))) ,
  (IntArray.full row_ptr row_size_i (Znth (i) (matrix) ((@nil Z))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "row_size_i" ) )) # Int  |-> row_size_i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "row_ptr" ) )) # Ptr  |-> row_ptr)
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.seg data 0 out_len output_l )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition get_row_safety_wit_26 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_ptr: Z) (output_l: (@list Z)) (data: Z) (out: Z) (out_len: Z) (output_size: Z) (j: Z) (total: Z) (row_size_i: Z) (i: Z) (PreH1 : (j < 0)) (PreH2 : (0 <= i)) (PreH3 : (i < rows_pre)) (PreH4 : (row_size_i = (Zlength ((Znth (i) (matrix) ((@nil Z))))))) (PreH5 : (0 <= total)) (PreH6 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH7 : (row_sizes_match_87 matrix sizes )) (PreH8 : (0 <= (Znth i sizes 0))) (PreH9 : ((Znth i sizes 0) <= 100)) (PreH10 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH11 : ((-1) <= j)) (PreH12 : (j < row_size_i)) (PreH13 : (0 <= output_size)) (PreH14 : (out_len = (output_size * 2 ))) (PreH15 : (output_size <= total)) (PreH16 : (scan_state_87 matrix x_pre i j output_l )) (PreH17 : (out_len = (Zlength (output_l)))) (PreH18 : ((output_size * 2 ) = (Zlength (output_l)))) ,
  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr row_size_i (Znth (i) (matrix) ((@nil Z))) )
  **  (IntArray.seg data 0 out_len output_l )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
|--
  “ ((i + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition get_row_entail_wit_1 := 
(
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z)))  __default__List_Z (PreH1 : (0 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : ((Zlength (matrix)) = rows_pre)) (PreH4 : ((Zlength (sizes)) = rows_pre)) (PreH5 : (row_sizes_match_87 matrix sizes )) (PreH6 : (problem_87_pre_z matrix x_pre )) (PreH7 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH8 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH9 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < rows_pre)) -> ((0 <= (Znth r_2 sizes 0)) /\ ((Znth r_2 sizes 0) <= 100)))) (PreH10 : forall (r_3: Z) , forall (c: Z) , (((((0 <= r_3) /\ (r_3 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_3 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_3 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_3 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
|--
  “ (0 <= 0) ” 
  &&  “ (0 <= rows_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 = (total_cells_prefix_87 (matrix) (0))) ” 
  &&  “ (row_sizes_match_87 matrix sizes ) ” 
  &&  “ (0 <= (Znth 0 sizes 0)) ” 
  &&  “ ((Znth 0 sizes 0) <= 100) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100))) ”
  &&  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
) \/
(
forall (x_pre: Z) (rows_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z)))  __default__List_Z (PreH1 : (0 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : ((Zlength (matrix)) = rows_pre)) (PreH4 : ((Zlength (sizes)) = rows_pre)) (PreH5 : (row_sizes_match_87 matrix sizes )) (PreH6 : (problem_87_pre_z matrix x_pre )) (PreH7 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH8 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH9 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < rows_pre)) -> ((0 <= (Znth r_2 sizes 0)) /\ ((Znth r_2 sizes 0) <= 100)))) (PreH10 : forall (r_3: Z) , forall (c: Z) , (((((0 <= r_3) /\ (r_3 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_3 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_3 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_3 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  TT && emp 
|--
  “ (0 = (total_cells_prefix_87 (matrix) (0))) ”
  &&  emp
).

Definition get_row_entail_wit_1_split_goal_1 := 
forall (x_pre: Z) (rows_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z)))  __default__List_Z (PreH1 : (0 <= rows_pre)) (PreH2 : (rows_pre <= 100)) (PreH3 : ((Zlength (matrix)) = rows_pre)) (PreH4 : ((Zlength (sizes)) = rows_pre)) (PreH5 : (row_sizes_match_87 matrix sizes )) (PreH6 : (problem_87_pre_z matrix x_pre )) (PreH7 : (0 <= (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH8 : ((((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) < INT_MAX)) (PreH9 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < rows_pre)) -> ((0 <= (Znth r_2 sizes 0)) /\ ((Znth r_2 sizes 0) <= 100)))) (PreH10 : forall (r_3: Z) , forall (c: Z) , (((((0 <= r_3) /\ (r_3 < rows_pre)) /\ (0 <= c)) /\ (c < (Znth r_3 sizes 0))) -> ((INT_MIN <= (Znth c (Znth r_3 matrix __default__List_Z) 0)) /\ ((Znth c (Znth r_3 matrix __default__List_Z) 0) <= INT_MAX)))) ,
  TT && emp 
|--
  “ (0 = (total_cells_prefix_87 (matrix) (0))) ”
.

Definition get_row_entail_wit_2 := 
(
forall (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (i: Z) (PreH1 : (i < rows_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= rows_pre)) (PreH4 : (0 <= total)) (PreH5 : (total = (total_cells_prefix_87 (matrix) (i)))) (PreH6 : (row_sizes_match_87 matrix sizes )) (PreH7 : (0 <= (Znth i sizes 0))) (PreH8 : ((Znth i sizes 0) <= 100)) (PreH9 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) ,
  (IntArray.full row_sizes_pre rows_pre sizes )
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= rows_pre) ” 
  &&  “ (0 <= (total + (Znth i sizes 0) )) ” 
  &&  “ ((total + (Znth i sizes 0) ) = (total_cells_prefix_87 (matrix) ((i + 1 )))) ” 
  &&  “ (row_sizes_match_87 matrix sizes ) ” 
  &&  “ (0 <= (Znth (i + 1 ) sizes 0)) ” 
  &&  “ ((Znth (i + 1 ) sizes 0) <= 100) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100))) ”
  &&  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
) \/
(
forall (rows_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (i: Z) (PreH1 : (i < rows_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= rows_pre)) (PreH4 : (0 <= total)) (PreH5 : (total = (total_cells_prefix_87 (matrix) (i)))) (PreH6 : (row_sizes_match_87 matrix sizes )) (PreH7 : (0 <= (Znth i sizes 0))) (PreH8 : ((Znth i sizes 0) <= 100)) (PreH9 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) ,
  TT && emp 
|--
  “ ((Znth (i + 1 ) sizes 0) <= 100) ” 
  &&  “ (0 <= (Znth (i + 1 ) sizes 0)) ” 
  &&  “ ((total + (Znth i sizes 0) ) = (total_cells_prefix_87 (matrix) ((i + 1 )))) ”
  &&  emp
).

Definition get_row_entail_wit_2_split_goal_1 := 
forall (rows_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (i: Z) (PreH1 : (i < rows_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= rows_pre)) (PreH4 : (0 <= total)) (PreH5 : (total = (total_cells_prefix_87 (matrix) (i)))) (PreH6 : (row_sizes_match_87 matrix sizes )) (PreH7 : (0 <= (Znth i sizes 0))) (PreH8 : ((Znth i sizes 0) <= 100)) (PreH9 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) ,
  TT && emp 
|--
  “ ((Znth (i + 1 ) sizes 0) <= 100) ”
.

Definition get_row_entail_wit_2_split_goal_2 := 
forall (rows_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (i: Z) (PreH1 : (i < rows_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= rows_pre)) (PreH4 : (0 <= total)) (PreH5 : (total = (total_cells_prefix_87 (matrix) (i)))) (PreH6 : (row_sizes_match_87 matrix sizes )) (PreH7 : (0 <= (Znth i sizes 0))) (PreH8 : ((Znth i sizes 0) <= 100)) (PreH9 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) ,
  TT && emp 
|--
  “ (0 <= (Znth (i + 1 ) sizes 0)) ”
.

Definition get_row_entail_wit_2_split_goal_3 := 
forall (rows_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (i: Z) (PreH1 : (i < rows_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= rows_pre)) (PreH4 : (0 <= total)) (PreH5 : (total = (total_cells_prefix_87 (matrix) (i)))) (PreH6 : (row_sizes_match_87 matrix sizes )) (PreH7 : (0 <= (Znth i sizes 0))) (PreH8 : ((Znth i sizes 0) <= 100)) (PreH9 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) ,
  TT && emp 
|--
  “ ((total + (Znth i sizes 0) ) = (total_cells_prefix_87 (matrix) ((i + 1 )))) ”
.

Definition get_row_entail_wit_3 := 
(
forall (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (i: Z) (PreH1 : (i >= rows_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= rows_pre)) (PreH4 : (0 <= total)) (PreH5 : (total = (total_cells_prefix_87 (matrix) (i)))) (PreH6 : (row_sizes_match_87 matrix sizes )) (PreH7 : (0 <= (Znth i sizes 0))) (PreH8 : ((Znth i sizes 0) <= 100)) (PreH9 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < rows_pre)) -> ((0 <= (Znth r_2 sizes 0)) /\ ((Znth r_2 sizes 0) <= 100)))) ,
  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
|--
  “ (0 <= total) ” 
  &&  “ (total = (total_cells_prefix_87 (matrix) (rows_pre))) ” 
  &&  “ (((total * 2 ) + 2 ) < INT_MAX) ” 
  &&  “ (row_sizes_match_87 matrix sizes ) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100))) ”
  &&  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
) \/
(
forall (rows_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (i: Z) (PreH1 : (i >= rows_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= rows_pre)) (PreH4 : (0 <= total)) (PreH5 : (total = (total_cells_prefix_87 (matrix) (i)))) (PreH6 : (row_sizes_match_87 matrix sizes )) (PreH7 : (0 <= (Znth i sizes 0))) (PreH8 : ((Znth i sizes 0) <= 100)) (PreH9 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < rows_pre)) -> ((0 <= (Znth r_2 sizes 0)) /\ ((Znth r_2 sizes 0) <= 100)))) ,
  TT && emp 
|--
  “ (((total * 2 ) + 2 ) < INT_MAX) ” 
  &&  “ (total = (total_cells_prefix_87 (matrix) (rows_pre))) ”
  &&  emp
).

Definition get_row_entail_wit_3_split_goal_1 := 
forall (rows_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (i: Z) (PreH1 : (i >= rows_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= rows_pre)) (PreH4 : (0 <= total)) (PreH5 : (total = (total_cells_prefix_87 (matrix) (i)))) (PreH6 : (row_sizes_match_87 matrix sizes )) (PreH7 : (0 <= (Znth i sizes 0))) (PreH8 : ((Znth i sizes 0) <= 100)) (PreH9 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < rows_pre)) -> ((0 <= (Znth r_2 sizes 0)) /\ ((Znth r_2 sizes 0) <= 100)))) ,
  TT && emp 
|--
  “ (((total * 2 ) + 2 ) < INT_MAX) ”
.

Definition get_row_entail_wit_3_split_goal_2 := 
forall (rows_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (i: Z) (PreH1 : (i >= rows_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= rows_pre)) (PreH4 : (0 <= total)) (PreH5 : (total = (total_cells_prefix_87 (matrix) (i)))) (PreH6 : (row_sizes_match_87 matrix sizes )) (PreH7 : (0 <= (Znth i sizes 0))) (PreH8 : ((Znth i sizes 0) <= 100)) (PreH9 : forall (r_2: Z) , (((0 <= r_2) /\ (r_2 < rows_pre)) -> ((0 <= (Znth r_2 sizes 0)) /\ ((Znth r_2 sizes 0) <= 100)))) ,
  TT && emp 
|--
  “ (total = (total_cells_prefix_87 (matrix) (rows_pre))) ”
.

Definition get_row_entail_wit_4 := 
(
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (0 <= total)) (PreH4 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH5 : (((total * 2 ) + 2 ) < INT_MAX)) (PreH6 : (row_sizes_match_87 matrix sizes )) (PreH7 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) ,
  ((( &( "out_len" ) )) # Int  |-> 0)
  **  ((( &( "output_size" ) )) # Int  |-> 0)
  **  (IntArray.undef_full retval_2 ((total * 2 ) + 2 ) )
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
|--
  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
) \/
(
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (retval: Z) (retval_2: Z) (PreH1 : (total <= INT_MAX)) (PreH2 : (x_pre <= INT_MAX)) (PreH3 : (rows_pre <= INT_MAX)) (PreH4 : (0 <= INT_MAX)) (PreH5 : (total >= INT_MIN)) (PreH6 : (x_pre >= INT_MIN)) (PreH7 : (rows_pre >= INT_MIN)) (PreH8 : (0 >= INT_MIN)) (PreH9 : (retval_2 <> 0)) (PreH10 : (retval <> 0)) (PreH11 : (0 <= total)) (PreH12 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH13 : (((total * 2 ) + 2 ) < INT_MAX)) (PreH14 : (row_sizes_match_87 matrix sizes )) (PreH15 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) ,
  ((( &( "out_len" ) )) # Int  |-> 0)
  **  ((( &( "output_size" ) )) # Int  |-> 0)
  **  (IntArray.undef_full retval_2 ((total * 2 ) + 2 ) )
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
|--
  TT && emp 
).

Definition get_row_entail_wit_4_split_goal_emp := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (retval: Z) (retval_2: Z) (PreH1 : (total <= INT_MAX)) (PreH2 : (x_pre <= INT_MAX)) (PreH3 : (rows_pre <= INT_MAX)) (PreH4 : (0 <= INT_MAX)) (PreH5 : (total >= INT_MIN)) (PreH6 : (x_pre >= INT_MIN)) (PreH7 : (rows_pre >= INT_MIN)) (PreH8 : (0 >= INT_MIN)) (PreH9 : (retval_2 <> 0)) (PreH10 : (retval <> 0)) (PreH11 : (0 <= total)) (PreH12 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH13 : (((total * 2 ) + 2 ) < INT_MAX)) (PreH14 : (row_sizes_match_87 matrix sizes )) (PreH15 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) ,
  ((( &( "out_len" ) )) # Int  |-> 0)
  **  ((( &( "output_size" ) )) # Int  |-> 0)
  **  (IntArray.undef_full retval_2 ((total * 2 ) + 2 ) )
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
|--
  TT && emp 
.

Definition get_row_entail_wit_5 := 
(
forall (matrix: (@list (@list Z))) (out: Z) (data: Z) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
|--
  EX (total: Z)  (output_size: Z)  (out_len: Z)  (x: Z)  (output_l: (@list Z)) ,
  “ (prefix_state_87 matrix x 0 output_l ) ” 
  &&  “ (output_l = (@nil Z)) ” 
  &&  “ (out_len = (Zlength (output_l))) ” 
  &&  “ ((output_size * 2 ) = (Zlength (output_l))) ”
  &&  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  (IntArray.seg data 0 out_len output_l )
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
) \/
(
forall (matrix: (@list (@list Z))) (out: Z) (data: Z) (PreH1 : (0 <= INT_MAX)) (PreH2 : (0 >= INT_MIN)) ,
  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
|--
  EX (total: Z)  (output_size: Z)  (x: Z) ,
  “ (prefix_state_87 matrix x 0 (@nil Z) ) ” 
  &&  “ ((output_size * 2 ) = (Zlength ((@nil Z)))) ”
  &&  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "out_len" ) )) # Int  |-> (Zlength ((@nil Z))))
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  (IntArray.seg data 0 (Zlength ((@nil Z))) (@nil Z) )
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntArray.undef_seg data (Zlength ((@nil Z))) ((total * 2 ) + 2 ) )
).

Definition get_row_entail_wit_6 := 
(
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (output_l_2: (@list Z)) (x: Z) (out_len: Z) (output_size: Z) (data: Z) (total: Z) (PreH1 : (prefix_state_87 matrix x 0 output_l_2 )) (PreH2 : (output_l_2 = (@nil Z))) (PreH3 : (out_len = (Zlength (output_l_2)))) (PreH4 : ((output_size * 2 ) = (Zlength (output_l_2)))) ,
  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray.seg data 0 out_len output_l_2 )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
|--
  EX (output_l: (@list Z))  (out: Z) ,
  “ (0 <= 0) ” 
  &&  “ (0 <= rows_pre) ” 
  &&  “ (0 <= total) ” 
  &&  “ (total = (total_cells_prefix_87 (matrix) (rows_pre))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (out_len = (output_size * 2 )) ” 
  &&  “ (output_size <= total) ” 
  &&  “ (prefix_state_87 matrix x_pre 0 output_l ) ” 
  &&  “ (out_len = (Zlength (output_l))) ” 
  &&  “ ((output_size * 2 ) = (Zlength (output_l))) ”
  &&  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 out_len output_l )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
) \/
(
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (output_l_2: (@list Z)) (x: Z) (out_len: Z) (output_size: Z) (data: Z) (total: Z) (PreH1 : (prefix_state_87 matrix x 0 output_l_2 )) (PreH2 : (output_l_2 = (@nil Z))) (PreH3 : (out_len = (Zlength (output_l_2)))) (PreH4 : ((output_size * 2 ) = (Zlength (output_l_2)))) ,
  TT && emp 
|--
  EX (out: Z) ,
  “ (x = x_pre) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 <= rows_pre) ” 
  &&  “ (0 <= total) ” 
  &&  “ (total = (total_cells_prefix_87 (matrix) (rows_pre))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (out_len = (output_size * 2 )) ” 
  &&  “ (output_size <= total) ” 
  &&  “ (prefix_state_87 matrix x_pre 0 output_l_2 ) ” 
  &&  “ (out_len = (Zlength (output_l_2))) ” 
  &&  “ ((output_size * 2 ) = (Zlength (output_l_2))) ”
  &&  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
).

Definition get_row_entail_wit_7 := 
(
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (output_l: (@list Z)) (data: Z) (out: Z) (out_len: Z) (output_size: Z) (total: Z) (i: Z) (row_ptr: Z) (PreH1 : (i < rows_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= rows_pre)) (PreH4 : (0 <= total)) (PreH5 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH6 : (0 <= output_size)) (PreH7 : (out_len = (output_size * 2 ))) (PreH8 : (output_size <= total)) (PreH9 : (prefix_state_87 matrix x_pre i output_l )) (PreH10 : (out_len = (Zlength (output_l)))) (PreH11 : ((output_size * 2 ) = (Zlength (output_l)))) ,
  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 out_len output_l )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
|--
  “ (0 <= (Znth i sizes 0)) ” 
  &&  “ ((Znth i sizes 0) <= 100) ” 
  &&  “ ((Znth i sizes 0) = (Zlength ((Znth (i) (matrix) ((@nil Z)))))) ”
  &&  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Znth i sizes 0) (Znth (i) (matrix) ((@nil Z))) )
) \/
(
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (output_l: (@list Z)) (data: Z) (out: Z) (out_len: Z) (output_size: Z) (total: Z) (i: Z) (row_ptr: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= INT_MAX)) (PreH2 : (out_len <= INT_MAX)) (PreH3 : (output_size <= INT_MAX)) (PreH4 : (total <= INT_MAX)) (PreH5 : (x_pre <= INT_MAX)) (PreH6 : (rows_pre <= INT_MAX)) (PreH7 : (0 >= INT_MIN)) (PreH8 : (out_len >= INT_MIN)) (PreH9 : (output_size >= INT_MIN)) (PreH10 : (total >= INT_MIN)) (PreH11 : (x_pre >= INT_MIN)) (PreH12 : (rows_pre >= INT_MIN)) (PreH13 : (i < rows_pre)) (PreH14 : (0 <= i)) (PreH15 : (i <= rows_pre)) (PreH16 : (0 <= total)) (PreH17 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH18 : (0 <= output_size)) (PreH19 : (out_len = (output_size * 2 ))) (PreH20 : (output_size <= total)) (PreH21 : (prefix_state_87 matrix x_pre i output_l )) (PreH22 : (out_len = (Zlength (output_l)))) (PreH23 : ((output_size * 2 ) = (Zlength (output_l)))) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth i matrix __default__List_Z))) (Znth i matrix __default__List_Z) )
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr_2 matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 out_len output_l )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
|--
  “ ((Znth i sizes 0) = (Zlength ((Znth (i) (matrix) ((@nil Z)))))) ” 
  &&  “ ((Znth i sizes 0) <= 100) ” 
  &&  “ (0 <= (Znth i sizes 0)) ” 
  &&  “ (row_ptr = row_ptr_2) ”
  &&  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (IntArray.full row_ptr (Znth i sizes 0) (Znth (i) (matrix) ((@nil Z))) )
).

Definition get_row_entail_wit_7_split_goal_1 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (output_l: (@list Z)) (data: Z) (out: Z) (out_len: Z) (output_size: Z) (total: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= INT_MAX)) (PreH2 : (out_len <= INT_MAX)) (PreH3 : (output_size <= INT_MAX)) (PreH4 : (total <= INT_MAX)) (PreH5 : (x_pre <= INT_MAX)) (PreH6 : (rows_pre <= INT_MAX)) (PreH7 : (0 >= INT_MIN)) (PreH8 : (out_len >= INT_MIN)) (PreH9 : (output_size >= INT_MIN)) (PreH10 : (total >= INT_MIN)) (PreH11 : (x_pre >= INT_MIN)) (PreH12 : (rows_pre >= INT_MIN)) (PreH13 : (i < rows_pre)) (PreH14 : (0 <= i)) (PreH15 : (i <= rows_pre)) (PreH16 : (0 <= total)) (PreH17 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH18 : (0 <= output_size)) (PreH19 : (out_len = (output_size * 2 ))) (PreH20 : (output_size <= total)) (PreH21 : (prefix_state_87 matrix x_pre i output_l )) (PreH22 : (out_len = (Zlength (output_l)))) (PreH23 : ((output_size * 2 ) = (Zlength (output_l)))) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth i matrix __default__List_Z))) (Znth i matrix __default__List_Z) )
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr_2 matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 out_len output_l )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
|--
  “ ((Znth i sizes 0) = (Zlength ((Znth (i) (matrix) ((@nil Z)))))) ”
.

Definition get_row_entail_wit_7_split_goal_2 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (output_l: (@list Z)) (data: Z) (out: Z) (out_len: Z) (output_size: Z) (total: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= INT_MAX)) (PreH2 : (out_len <= INT_MAX)) (PreH3 : (output_size <= INT_MAX)) (PreH4 : (total <= INT_MAX)) (PreH5 : (x_pre <= INT_MAX)) (PreH6 : (rows_pre <= INT_MAX)) (PreH7 : (0 >= INT_MIN)) (PreH8 : (out_len >= INT_MIN)) (PreH9 : (output_size >= INT_MIN)) (PreH10 : (total >= INT_MIN)) (PreH11 : (x_pre >= INT_MIN)) (PreH12 : (rows_pre >= INT_MIN)) (PreH13 : (i < rows_pre)) (PreH14 : (0 <= i)) (PreH15 : (i <= rows_pre)) (PreH16 : (0 <= total)) (PreH17 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH18 : (0 <= output_size)) (PreH19 : (out_len = (output_size * 2 ))) (PreH20 : (output_size <= total)) (PreH21 : (prefix_state_87 matrix x_pre i output_l )) (PreH22 : (out_len = (Zlength (output_l)))) (PreH23 : ((output_size * 2 ) = (Zlength (output_l)))) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth i matrix __default__List_Z))) (Znth i matrix __default__List_Z) )
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr_2 matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 out_len output_l )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
|--
  “ ((Znth i sizes 0) <= 100) ”
.

Definition get_row_entail_wit_7_split_goal_3 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (output_l: (@list Z)) (data: Z) (out: Z) (out_len: Z) (output_size: Z) (total: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= INT_MAX)) (PreH2 : (out_len <= INT_MAX)) (PreH3 : (output_size <= INT_MAX)) (PreH4 : (total <= INT_MAX)) (PreH5 : (x_pre <= INT_MAX)) (PreH6 : (rows_pre <= INT_MAX)) (PreH7 : (0 >= INT_MIN)) (PreH8 : (out_len >= INT_MIN)) (PreH9 : (output_size >= INT_MIN)) (PreH10 : (total >= INT_MIN)) (PreH11 : (x_pre >= INT_MIN)) (PreH12 : (rows_pre >= INT_MIN)) (PreH13 : (i < rows_pre)) (PreH14 : (0 <= i)) (PreH15 : (i <= rows_pre)) (PreH16 : (0 <= total)) (PreH17 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH18 : (0 <= output_size)) (PreH19 : (out_len = (output_size * 2 ))) (PreH20 : (output_size <= total)) (PreH21 : (prefix_state_87 matrix x_pre i output_l )) (PreH22 : (out_len = (Zlength (output_l)))) (PreH23 : ((output_size * 2 ) = (Zlength (output_l)))) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth i matrix __default__List_Z))) (Znth i matrix __default__List_Z) )
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr_2 matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 out_len output_l )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
|--
  “ (0 <= (Znth i sizes 0)) ”
.

Definition get_row_entail_wit_7_split_goal_4 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (output_l: (@list Z)) (data: Z) (out: Z) (out_len: Z) (output_size: Z) (total: Z) (i: Z) (row_ptr: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= INT_MAX)) (PreH2 : (out_len <= INT_MAX)) (PreH3 : (output_size <= INT_MAX)) (PreH4 : (total <= INT_MAX)) (PreH5 : (x_pre <= INT_MAX)) (PreH6 : (rows_pre <= INT_MAX)) (PreH7 : (0 >= INT_MIN)) (PreH8 : (out_len >= INT_MIN)) (PreH9 : (output_size >= INT_MIN)) (PreH10 : (total >= INT_MIN)) (PreH11 : (x_pre >= INT_MIN)) (PreH12 : (rows_pre >= INT_MIN)) (PreH13 : (i < rows_pre)) (PreH14 : (0 <= i)) (PreH15 : (i <= rows_pre)) (PreH16 : (0 <= total)) (PreH17 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH18 : (0 <= output_size)) (PreH19 : (out_len = (output_size * 2 ))) (PreH20 : (output_size <= total)) (PreH21 : (prefix_state_87 matrix x_pre i output_l )) (PreH22 : (out_len = (Zlength (output_l)))) (PreH23 : ((output_size * 2 ) = (Zlength (output_l)))) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth i matrix __default__List_Z))) (Znth i matrix __default__List_Z) )
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr_2 matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 out_len output_l )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
|--
  “ (row_ptr = row_ptr_2) ”
.

Definition get_row_entail_wit_7_split_goal_spatial := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (output_l: (@list Z)) (data: Z) (out: Z) (out_len: Z) (output_size: Z) (total: Z) (i: Z) (row_ptr: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : (0 <= INT_MAX)) (PreH2 : (out_len <= INT_MAX)) (PreH3 : (output_size <= INT_MAX)) (PreH4 : (total <= INT_MAX)) (PreH5 : (x_pre <= INT_MAX)) (PreH6 : (rows_pre <= INT_MAX)) (PreH7 : (0 >= INT_MIN)) (PreH8 : (out_len >= INT_MIN)) (PreH9 : (output_size >= INT_MIN)) (PreH10 : (total >= INT_MIN)) (PreH11 : (x_pre >= INT_MIN)) (PreH12 : (rows_pre >= INT_MIN)) (PreH13 : (i < rows_pre)) (PreH14 : (0 <= i)) (PreH15 : (i <= rows_pre)) (PreH16 : (0 <= total)) (PreH17 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH18 : (0 <= output_size)) (PreH19 : (out_len = (output_size * 2 ))) (PreH20 : (output_size <= total)) (PreH21 : (prefix_state_87 matrix x_pre i output_l )) (PreH22 : (out_len = (Zlength (output_l)))) (PreH23 : ((output_size * 2 ) = (Zlength (output_l)))) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth i matrix __default__List_Z))) (Znth i matrix __default__List_Z) )
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr_2 matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 out_len output_l )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
|--
  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (IntArray.full row_ptr (Znth i sizes 0) (Znth (i) (matrix) ((@nil Z))) )
.

Definition get_row_entail_wit_8 := 
(
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_size_i: Z) (i: Z) (row_ptr: Z) (PreH1 : (0 <= row_size_i)) (PreH2 : (row_size_i <= 100)) (PreH3 : (row_size_i = (Zlength ((Znth (i) (matrix) ((@nil Z))))))) ,
  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr row_size_i (Znth (i) (matrix) ((@nil Z))) )
|--
  EX (output_l: (@list Z))  (data: Z)  (out: Z)  (out_len: Z)  (output_size: Z)  (total: Z) ,
  “ (0 <= i) ” 
  &&  “ (i < rows_pre) ” 
  &&  “ (row_size_i = (Zlength ((Znth (i) (matrix) ((@nil Z)))))) ” 
  &&  “ (0 <= total) ” 
  &&  “ (total = (total_cells_prefix_87 (matrix) (rows_pre))) ” 
  &&  “ (row_sizes_match_87 matrix sizes ) ” 
  &&  “ (0 <= (Znth i sizes 0)) ” 
  &&  “ ((Znth i sizes 0) <= 100) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100))) ” 
  &&  “ ((-1) <= (row_size_i - 1 )) ” 
  &&  “ ((row_size_i - 1 ) < row_size_i) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (out_len = (output_size * 2 )) ” 
  &&  “ (output_size <= total) ” 
  &&  “ (scan_state_87 matrix x_pre i (row_size_i - 1 ) output_l ) ” 
  &&  “ (out_len = (Zlength (output_l))) ” 
  &&  “ ((output_size * 2 ) = (Zlength (output_l))) ”
  &&  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "out_len" ) )) # Int  |-> out_len)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr row_size_i (Znth (i) (matrix) ((@nil Z))) )
  **  (IntArray.seg data 0 out_len output_l )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
) \/
(
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_size_i: Z) (i: Z) (PreH1 : (0 <= row_size_i)) (PreH2 : (row_size_i <= 100)) (PreH3 : (row_size_i = (Zlength ((Znth (i) (matrix) ((@nil Z))))))) ,
  TT && emp 
|--
  EX (output_l: (@list Z))  (data: Z)  (out: Z)  (output_size: Z) ,
  “ (0 <= i) ” 
  &&  “ (i < rows_pre) ” 
  &&  “ (row_size_i = (Zlength ((Znth (i) (matrix) ((@nil Z)))))) ” 
  &&  “ (0 <= (total_cells_prefix_87 (matrix) (rows_pre))) ” 
  &&  “ (row_sizes_match_87 matrix sizes ) ” 
  &&  “ (0 <= (Znth i sizes 0)) ” 
  &&  “ ((Znth i sizes 0) <= 100) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100))) ” 
  &&  “ ((-1) <= (row_size_i - 1 )) ” 
  &&  “ ((row_size_i - 1 ) < row_size_i) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (output_size <= (total_cells_prefix_87 (matrix) (rows_pre))) ” 
  &&  “ (scan_state_87 matrix x_pre i (row_size_i - 1 ) output_l ) ” 
  &&  “ ((output_size * 2 ) = (Zlength (output_l))) ” 
  &&  “ ((output_size * 2 ) = (Zlength (output_l))) ”
  &&  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "total" ) )) # Int  |-> (total_cells_prefix_87 (matrix) (rows_pre)))
  **  ((( &( "output_size" ) )) # Int  |-> output_size)
  **  ((( &( "out_len" ) )) # Int  |-> (output_size * 2 ))
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "data" ) )) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 (output_size * 2 ) output_l )
  **  (IntArray.undef_seg data (output_size * 2 ) (((total_cells_prefix_87 (matrix) (rows_pre)) * 2 ) + 2 ) )
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
).

Definition get_row_entail_wit_9_1 := 
(
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_ptr: Z) (output_l_2: (@list Z)) (data: Z) (out: Z) (out_len: Z) (output_size: Z) (j: Z) (total: Z) (row_size_i: Z) (i: Z) (PreH1 : ((Znth j (Znth (i) (matrix) ((@nil Z))) 0) = x_pre)) (PreH2 : (j >= 0)) (PreH3 : (0 <= i)) (PreH4 : (i < rows_pre)) (PreH5 : (row_size_i = (Zlength ((Znth (i) (matrix) ((@nil Z))))))) (PreH6 : (0 <= total)) (PreH7 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH8 : (row_sizes_match_87 matrix sizes )) (PreH9 : (0 <= (Znth i sizes 0))) (PreH10 : ((Znth i sizes 0) <= 100)) (PreH11 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH12 : ((-1) <= j)) (PreH13 : (j < row_size_i)) (PreH14 : (0 <= output_size)) (PreH15 : (out_len = (output_size * 2 ))) (PreH16 : (output_size <= total)) (PreH17 : (scan_state_87 matrix x_pre i j output_l_2 )) (PreH18 : (out_len = (Zlength (output_l_2)))) (PreH19 : ((output_size * 2 ) = (Zlength (output_l_2)))) ,
  (IntArray.seg data 0 ((out_len + 1 ) + 1 ) (app ((app (output_l_2) ((cons (i) ((@nil Z)))))) ((cons (j) ((@nil Z))))) )
  **  (IntArray.undef_seg data ((out_len + 1 ) + 1 ) ((total * 2 ) + 2 ) )
  **  (IntArray.full row_ptr row_size_i (Znth (i) (matrix) ((@nil Z))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
|--
  EX (output_l: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < rows_pre) ” 
  &&  “ (row_size_i = (Zlength ((Znth (i) (matrix) ((@nil Z)))))) ” 
  &&  “ (0 <= total) ” 
  &&  “ (total = (total_cells_prefix_87 (matrix) (rows_pre))) ” 
  &&  “ (row_sizes_match_87 matrix sizes ) ” 
  &&  “ (0 <= (Znth i sizes 0)) ” 
  &&  “ ((Znth i sizes 0) <= 100) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100))) ” 
  &&  “ ((-1) <= (j - 1 )) ” 
  &&  “ ((j - 1 ) < row_size_i) ” 
  &&  “ (0 <= (output_size + 1 )) ” 
  &&  “ ((out_len + 2 ) = ((output_size + 1 ) * 2 )) ” 
  &&  “ ((output_size + 1 ) <= total) ” 
  &&  “ (scan_state_87 matrix x_pre i (j - 1 ) output_l ) ” 
  &&  “ ((out_len + 2 ) = (Zlength (output_l))) ” 
  &&  “ (((output_size + 1 ) * 2 ) = (Zlength (output_l))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr row_size_i (Znth (i) (matrix) ((@nil Z))) )
  **  (IntArray.seg data 0 (out_len + 2 ) output_l )
  **  (IntArray.undef_seg data (out_len + 2 ) ((total * 2 ) + 2 ) )
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
) \/
(
forall (x_pre: Z) (rows_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_ptr: Z) (output_l_2: (@list Z)) (data: Z) (out_len: Z) (output_size: Z) (j: Z) (total: Z) (row_size_i: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : ((Znth j (Znth (i) (matrix) ((@nil Z))) 0) = x_pre)) (PreH2 : (j >= 0)) (PreH3 : (0 <= i)) (PreH4 : (i < rows_pre)) (PreH5 : (row_size_i = (Zlength ((Znth (i) (matrix) ((@nil Z))))))) (PreH6 : (0 <= total)) (PreH7 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH8 : (row_sizes_match_87 matrix sizes )) (PreH9 : (0 <= (Znth i sizes 0))) (PreH10 : ((Znth i sizes 0) <= 100)) (PreH11 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH12 : ((-1) <= j)) (PreH13 : (j < row_size_i)) (PreH14 : (0 <= output_size)) (PreH15 : (out_len = (output_size * 2 ))) (PreH16 : (output_size <= total)) (PreH17 : (scan_state_87 matrix x_pre i j output_l_2 )) (PreH18 : (out_len = (Zlength (output_l_2)))) (PreH19 : ((output_size * 2 ) = (Zlength (output_l_2)))) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth i matrix __default__List_Z))) (Znth i matrix __default__List_Z) )
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr_2 matrix )
  **  (IntArray.seg data 0 ((out_len + 1 ) + 1 ) (app ((app (output_l_2) ((cons (i) ((@nil Z)))))) ((cons (j) ((@nil Z))))) )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  EX (output_l: (@list Z)) ,
  “ (row_ptr = row_ptr_2) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < rows_pre) ” 
  &&  “ (row_size_i = (Zlength ((Znth (i) (matrix) ((@nil Z)))))) ” 
  &&  “ (0 <= total) ” 
  &&  “ (total = (total_cells_prefix_87 (matrix) (rows_pre))) ” 
  &&  “ (row_sizes_match_87 matrix sizes ) ” 
  &&  “ (0 <= (Znth i sizes 0)) ” 
  &&  “ ((Znth i sizes 0) <= 100) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100))) ” 
  &&  “ ((-1) <= (j - 1 )) ” 
  &&  “ ((j - 1 ) < row_size_i) ” 
  &&  “ (0 <= (output_size + 1 )) ” 
  &&  “ ((out_len + 2 ) = ((output_size + 1 ) * 2 )) ” 
  &&  “ ((output_size + 1 ) <= total) ” 
  &&  “ (scan_state_87 matrix x_pre i (j - 1 ) output_l ) ” 
  &&  “ ((out_len + 2 ) = (Zlength (output_l))) ” 
  &&  “ (((output_size + 1 ) * 2 ) = (Zlength (output_l))) ”
  &&  (IntArray.seg data 0 (out_len + 2 ) output_l )
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
).

Definition get_row_entail_wit_9_2 := 
(
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_ptr: Z) (output_l_2: (@list Z)) (data: Z) (out: Z) (out_len: Z) (output_size: Z) (j: Z) (total: Z) (row_size_i: Z) (i: Z) (PreH1 : ((Znth j (Znth (i) (matrix) ((@nil Z))) 0) <> x_pre)) (PreH2 : (j >= 0)) (PreH3 : (0 <= i)) (PreH4 : (i < rows_pre)) (PreH5 : (row_size_i = (Zlength ((Znth (i) (matrix) ((@nil Z))))))) (PreH6 : (0 <= total)) (PreH7 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH8 : (row_sizes_match_87 matrix sizes )) (PreH9 : (0 <= (Znth i sizes 0))) (PreH10 : ((Znth i sizes 0) <= 100)) (PreH11 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH12 : ((-1) <= j)) (PreH13 : (j < row_size_i)) (PreH14 : (0 <= output_size)) (PreH15 : (out_len = (output_size * 2 ))) (PreH16 : (output_size <= total)) (PreH17 : (scan_state_87 matrix x_pre i j output_l_2 )) (PreH18 : (out_len = (Zlength (output_l_2)))) (PreH19 : ((output_size * 2 ) = (Zlength (output_l_2)))) ,
  (IntArray.full row_ptr row_size_i (Znth (i) (matrix) ((@nil Z))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.seg data 0 out_len output_l_2 )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
|--
  EX (output_l: (@list Z)) ,
  “ (0 <= i) ” 
  &&  “ (i < rows_pre) ” 
  &&  “ (row_size_i = (Zlength ((Znth (i) (matrix) ((@nil Z)))))) ” 
  &&  “ (0 <= total) ” 
  &&  “ (total = (total_cells_prefix_87 (matrix) (rows_pre))) ” 
  &&  “ (row_sizes_match_87 matrix sizes ) ” 
  &&  “ (0 <= (Znth i sizes 0)) ” 
  &&  “ ((Znth i sizes 0) <= 100) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100))) ” 
  &&  “ ((-1) <= (j - 1 )) ” 
  &&  “ ((j - 1 ) < row_size_i) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (out_len = (output_size * 2 )) ” 
  &&  “ (output_size <= total) ” 
  &&  “ (scan_state_87 matrix x_pre i (j - 1 ) output_l ) ” 
  &&  “ (out_len = (Zlength (output_l))) ” 
  &&  “ ((output_size * 2 ) = (Zlength (output_l))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr row_size_i (Znth (i) (matrix) ((@nil Z))) )
  **  (IntArray.seg data 0 out_len output_l )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
) \/
(
forall (x_pre: Z) (rows_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_ptr: Z) (output_l_2: (@list Z)) (out_len: Z) (output_size: Z) (j: Z) (total: Z) (row_size_i: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : ((Znth j (Znth (i) (matrix) ((@nil Z))) 0) <> x_pre)) (PreH2 : (j >= 0)) (PreH3 : (0 <= i)) (PreH4 : (i < rows_pre)) (PreH5 : (row_size_i = (Zlength ((Znth (i) (matrix) ((@nil Z))))))) (PreH6 : (0 <= total)) (PreH7 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH8 : (row_sizes_match_87 matrix sizes )) (PreH9 : (0 <= (Znth i sizes 0))) (PreH10 : ((Znth i sizes 0) <= 100)) (PreH11 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH12 : ((-1) <= j)) (PreH13 : (j < row_size_i)) (PreH14 : (0 <= output_size)) (PreH15 : (out_len = (output_size * 2 ))) (PreH16 : (output_size <= total)) (PreH17 : (scan_state_87 matrix x_pre i j output_l_2 )) (PreH18 : (out_len = (Zlength (output_l_2)))) (PreH19 : ((output_size * 2 ) = (Zlength (output_l_2)))) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth i matrix __default__List_Z))) (Znth i matrix __default__List_Z) )
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr_2 matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (scan_state_87 matrix x_pre i (j - 1 ) output_l_2 ) ” 
  &&  “ (row_ptr = row_ptr_2) ”
  &&  (IntPtrArray2.full lst_pre rows_pre matrix )
).

Definition get_row_entail_wit_9_2_split_goal_1 := 
forall (x_pre: Z) (rows_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_ptr: Z) (output_l_2: (@list Z)) (out_len: Z) (output_size: Z) (j: Z) (total: Z) (row_size_i: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : ((Znth j (Znth (i) (matrix) ((@nil Z))) 0) <> x_pre)) (PreH2 : (j >= 0)) (PreH3 : (0 <= i)) (PreH4 : (i < rows_pre)) (PreH5 : (row_size_i = (Zlength ((Znth (i) (matrix) ((@nil Z))))))) (PreH6 : (0 <= total)) (PreH7 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH8 : (row_sizes_match_87 matrix sizes )) (PreH9 : (0 <= (Znth i sizes 0))) (PreH10 : ((Znth i sizes 0) <= 100)) (PreH11 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH12 : ((-1) <= j)) (PreH13 : (j < row_size_i)) (PreH14 : (0 <= output_size)) (PreH15 : (out_len = (output_size * 2 ))) (PreH16 : (output_size <= total)) (PreH17 : (scan_state_87 matrix x_pre i j output_l_2 )) (PreH18 : (out_len = (Zlength (output_l_2)))) (PreH19 : ((output_size * 2 ) = (Zlength (output_l_2)))) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth i matrix __default__List_Z))) (Znth i matrix __default__List_Z) )
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr_2 matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (scan_state_87 matrix x_pre i (j - 1 ) output_l_2 ) ”
.

Definition get_row_entail_wit_9_2_split_goal_2 := 
forall (x_pre: Z) (rows_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_ptr: Z) (output_l_2: (@list Z)) (out_len: Z) (output_size: Z) (j: Z) (total: Z) (row_size_i: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : ((Znth j (Znth (i) (matrix) ((@nil Z))) 0) <> x_pre)) (PreH2 : (j >= 0)) (PreH3 : (0 <= i)) (PreH4 : (i < rows_pre)) (PreH5 : (row_size_i = (Zlength ((Znth (i) (matrix) ((@nil Z))))))) (PreH6 : (0 <= total)) (PreH7 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH8 : (row_sizes_match_87 matrix sizes )) (PreH9 : (0 <= (Znth i sizes 0))) (PreH10 : ((Znth i sizes 0) <= 100)) (PreH11 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH12 : ((-1) <= j)) (PreH13 : (j < row_size_i)) (PreH14 : (0 <= output_size)) (PreH15 : (out_len = (output_size * 2 ))) (PreH16 : (output_size <= total)) (PreH17 : (scan_state_87 matrix x_pre i j output_l_2 )) (PreH18 : (out_len = (Zlength (output_l_2)))) (PreH19 : ((output_size * 2 ) = (Zlength (output_l_2)))) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth i matrix __default__List_Z))) (Znth i matrix __default__List_Z) )
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr_2 matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  “ (row_ptr = row_ptr_2) ”
.

Definition get_row_entail_wit_9_2_split_goal_spatial := 
forall (x_pre: Z) (rows_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_ptr: Z) (output_l_2: (@list Z)) (out_len: Z) (output_size: Z) (j: Z) (total: Z) (row_size_i: Z) (i: Z) (row_ptr_2: Z)  __default__List_Z (PreH1 : ((Znth j (Znth (i) (matrix) ((@nil Z))) 0) <> x_pre)) (PreH2 : (j >= 0)) (PreH3 : (0 <= i)) (PreH4 : (i < rows_pre)) (PreH5 : (row_size_i = (Zlength ((Znth (i) (matrix) ((@nil Z))))))) (PreH6 : (0 <= total)) (PreH7 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH8 : (row_sizes_match_87 matrix sizes )) (PreH9 : (0 <= (Znth i sizes 0))) (PreH10 : ((Znth i sizes 0) <= 100)) (PreH11 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH12 : ((-1) <= j)) (PreH13 : (j < row_size_i)) (PreH14 : (0 <= output_size)) (PreH15 : (out_len = (output_size * 2 ))) (PreH16 : (output_size <= total)) (PreH17 : (scan_state_87 matrix x_pre i j output_l_2 )) (PreH18 : (out_len = (Zlength (output_l_2)))) (PreH19 : ((output_size * 2 ) = (Zlength (output_l_2)))) ,
  (IntArray.full row_ptr_2 (Zlength ((Znth i matrix __default__List_Z))) (Znth i matrix __default__List_Z) )
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr_2 matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
|--
  (IntPtrArray2.full lst_pre rows_pre matrix )
.

Definition get_row_entail_wit_10 := 
(
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_ptr: Z) (output_l_2: (@list Z)) (data: Z) (out: Z) (out_len: Z) (output_size: Z) (j: Z) (total: Z) (row_size_i: Z) (i: Z) (PreH1 : (j < 0)) (PreH2 : (0 <= i)) (PreH3 : (i < rows_pre)) (PreH4 : (row_size_i = (Zlength ((Znth (i) (matrix) ((@nil Z))))))) (PreH5 : (0 <= total)) (PreH6 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH7 : (row_sizes_match_87 matrix sizes )) (PreH8 : (0 <= (Znth i sizes 0))) (PreH9 : ((Znth i sizes 0) <= 100)) (PreH10 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH11 : ((-1) <= j)) (PreH12 : (j < row_size_i)) (PreH13 : (0 <= output_size)) (PreH14 : (out_len = (output_size * 2 ))) (PreH15 : (output_size <= total)) (PreH16 : (scan_state_87 matrix x_pre i j output_l_2 )) (PreH17 : (out_len = (Zlength (output_l_2)))) (PreH18 : ((output_size * 2 ) = (Zlength (output_l_2)))) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr row_size_i (Znth (i) (matrix) ((@nil Z))) )
  **  (IntArray.seg data 0 out_len output_l_2 )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
|--
  EX (output_l: (@list Z)) ,
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= rows_pre) ” 
  &&  “ (0 <= total) ” 
  &&  “ (total = (total_cells_prefix_87 (matrix) (rows_pre))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (out_len = (output_size * 2 )) ” 
  &&  “ (output_size <= total) ” 
  &&  “ (prefix_state_87 matrix x_pre (i + 1 ) output_l ) ” 
  &&  “ (out_len = (Zlength (output_l))) ” 
  &&  “ ((output_size * 2 ) = (Zlength (output_l))) ”
  &&  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 out_len output_l )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
) \/
(
forall (x_pre: Z) (rows_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_ptr: Z) (output_l_2: (@list Z)) (out_len: Z) (output_size: Z) (j: Z) (total: Z) (row_size_i: Z) (i: Z) (PreH1 : (j < 0)) (PreH2 : (0 <= i)) (PreH3 : (i < rows_pre)) (PreH4 : (row_size_i = (Zlength ((Znth (i) (matrix) ((@nil Z))))))) (PreH5 : (0 <= total)) (PreH6 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH7 : (row_sizes_match_87 matrix sizes )) (PreH8 : (0 <= (Znth i sizes 0))) (PreH9 : ((Znth i sizes 0) <= 100)) (PreH10 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH11 : ((-1) <= j)) (PreH12 : (j < row_size_i)) (PreH13 : (0 <= output_size)) (PreH14 : (out_len = (output_size * 2 ))) (PreH15 : (output_size <= total)) (PreH16 : (scan_state_87 matrix x_pre i j output_l_2 )) (PreH17 : (out_len = (Zlength (output_l_2)))) (PreH18 : ((output_size * 2 ) = (Zlength (output_l_2)))) ,
  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr row_size_i (Znth (i) (matrix) ((@nil Z))) )
|--
  “ (prefix_state_87 matrix x_pre (i + 1 ) output_l_2 ) ”
  &&  emp
).

Definition get_row_entail_wit_10_split_goal_1 := 
forall (x_pre: Z) (rows_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_ptr: Z) (output_l_2: (@list Z)) (out_len: Z) (output_size: Z) (j: Z) (total: Z) (row_size_i: Z) (i: Z) (PreH1 : (j < 0)) (PreH2 : (0 <= i)) (PreH3 : (i < rows_pre)) (PreH4 : (row_size_i = (Zlength ((Znth (i) (matrix) ((@nil Z))))))) (PreH5 : (0 <= total)) (PreH6 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH7 : (row_sizes_match_87 matrix sizes )) (PreH8 : (0 <= (Znth i sizes 0))) (PreH9 : ((Znth i sizes 0) <= 100)) (PreH10 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH11 : ((-1) <= j)) (PreH12 : (j < row_size_i)) (PreH13 : (0 <= output_size)) (PreH14 : (out_len = (output_size * 2 ))) (PreH15 : (output_size <= total)) (PreH16 : (scan_state_87 matrix x_pre i j output_l_2 )) (PreH17 : (out_len = (Zlength (output_l_2)))) (PreH18 : ((output_size * 2 ) = (Zlength (output_l_2)))) ,
  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr row_size_i (Znth (i) (matrix) ((@nil Z))) )
|--
  “ (prefix_state_87 matrix x_pre (i + 1 ) output_l_2 ) ”
.

Definition get_row_return_wit_1 := 
(
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (output_l_2: (@list Z)) (data_2: Z) (out: Z) (out_len: Z) (output_size_2: Z) (total_2: Z) (i: Z) (PreH1 : (i >= rows_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= rows_pre)) (PreH4 : (0 <= total_2)) (PreH5 : (total_2 = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH6 : (0 <= output_size_2)) (PreH7 : (out_len = (output_size_2 * 2 ))) (PreH8 : (output_size_2 <= total_2)) (PreH9 : (prefix_state_87 matrix x_pre i output_l_2 )) (PreH10 : (out_len = (Zlength (output_l_2)))) (PreH11 : ((output_size_2 * 2 ) = (Zlength (output_l_2)))) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_2)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> output_size_2)
  **  (IntArray.seg data_2 0 out_len output_l_2 )
  **  (IntArray.undef_seg data_2 out_len ((total_2 * 2 ) + 2 ) )
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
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
forall (x_pre: Z) (rows_pre: Z) (matrix: (@list (@list Z))) (output_l_2: (@list Z)) (data_2: Z) (out: Z) (out_len: Z) (output_size_2: Z) (total_2: Z) (i: Z) (PreH1 : (i >= rows_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= rows_pre)) (PreH4 : (0 <= total_2)) (PreH5 : (total_2 = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH6 : (0 <= output_size_2)) (PreH7 : (out_len = (output_size_2 * 2 ))) (PreH8 : (output_size_2 <= total_2)) (PreH9 : (prefix_state_87 matrix x_pre i output_l_2 )) (PreH10 : (out_len = (Zlength (output_l_2)))) (PreH11 : ((output_size_2 * 2 ) = (Zlength (output_l_2)))) ,
  (IntArray.seg data_2 0 out_len output_l_2 )
|--
  EX (output_l: (@list Z)) ,
  “ (out <> 0) ” 
  &&  “ ((output_size_2 * 2 ) = (Zlength (output_l))) ” 
  &&  “ (0 <= output_size_2) ” 
  &&  “ (output_size_2 <= ((total_cells_prefix_87 (matrix) (rows_pre)) + 1 )) ” 
  &&  “ (problem_87_spec_z matrix x_pre output_l ) ”
  &&  (IntArray.seg data_2 0 (output_size_2 * 2 ) output_l )
).

Definition get_row_partial_solve_wit_1 := 
forall (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (i: Z) (PreH1 : (i < rows_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= rows_pre)) (PreH4 : (0 <= total)) (PreH5 : (total = (total_cells_prefix_87 (matrix) (i)))) (PreH6 : (row_sizes_match_87 matrix sizes )) (PreH7 : (0 <= (Znth i sizes 0))) (PreH8 : ((Znth i sizes 0) <= 100)) (PreH9 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) ,
  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
|--
  “ (i < rows_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= rows_pre) ” 
  &&  “ (0 <= total) ” 
  &&  “ (total = (total_cells_prefix_87 (matrix) (i))) ” 
  &&  “ (row_sizes_match_87 matrix sizes ) ” 
  &&  “ (0 <= (Znth i sizes 0)) ” 
  &&  “ ((Znth i sizes 0) <= 100) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100))) ”
  &&  (((row_sizes_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth i sizes 0))
  **  (IntArray.missing_i row_sizes_pre i 0 rows_pre sizes )
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
.

Definition get_row_partial_solve_wit_2 := 
forall (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (PreH1 : (0 <= total)) (PreH2 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH3 : (((total * 2 ) + 2 ) < INT_MAX)) (PreH4 : (row_sizes_match_87 matrix sizes )) (PreH5 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) ,
  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
|--
  “ (0 <= total) ” 
  &&  “ (total = (total_cells_prefix_87 (matrix) (rows_pre))) ” 
  &&  “ (((total * 2 ) + 2 ) < INT_MAX) ” 
  &&  “ (row_sizes_match_87 matrix sizes ) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100))) ”
  &&  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
.

Definition get_row_partial_solve_wit_3_pure := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= total)) (PreH3 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH4 : (((total * 2 ) + 2 ) < INT_MAX)) (PreH5 : (row_sizes_match_87 matrix sizes )) (PreH6 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) ,
  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  ((( &( "out" ) )) # Ptr  |-> retval)
  **  ((( &( "rows" ) )) # Int  |-> rows_pre)
  **  ((( &( "row_sizes" ) )) # Ptr  |-> row_sizes_pre)
  **  ((( &( "lst" ) )) # Ptr  |-> lst_pre)
  **  ((( &( "x" ) )) # Int  |-> x_pre)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
|--
  “ (((total * 2 ) + 2 ) >= 0) ” 
  &&  “ (((total * 2 ) + 2 ) < INT_MAX) ”
.

Definition get_row_partial_solve_wit_3_aux := 
forall (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (total: Z) (retval: Z) (PreH1 : (retval <> 0)) (PreH2 : (0 <= total)) (PreH3 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH4 : (((total * 2 ) + 2 ) < INT_MAX)) (PreH5 : (row_sizes_match_87 matrix sizes )) (PreH6 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) ,
  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
|--
  “ (((total * 2 ) + 2 ) >= 0) ” 
  &&  “ (((total * 2 ) + 2 ) < INT_MAX) ” 
  &&  “ (retval <> 0) ” 
  &&  “ (0 <= total) ” 
  &&  “ (total = (total_cells_prefix_87 (matrix) (rows_pre))) ” 
  &&  “ (((total * 2 ) + 2 ) < INT_MAX) ” 
  &&  “ (row_sizes_match_87 matrix sizes ) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100))) ”
  &&  ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_)
  **  ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
.

Definition get_row_partial_solve_wit_3 := get_row_partial_solve_wit_3_pure -> get_row_partial_solve_wit_3_aux.

Definition get_row_partial_solve_wit_4 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (output_l: (@list Z)) (data: Z) (out: Z) (out_len: Z) (output_size: Z) (total: Z) (i: Z) (PreH1 : (i < rows_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= rows_pre)) (PreH4 : (0 <= total)) (PreH5 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH6 : (0 <= output_size)) (PreH7 : (out_len = (output_size * 2 ))) (PreH8 : (output_size <= total)) (PreH9 : (prefix_state_87 matrix x_pre i output_l )) (PreH10 : (out_len = (Zlength (output_l)))) (PreH11 : ((output_size * 2 ) = (Zlength (output_l)))) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 out_len output_l )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
|--
  “ (i < rows_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= rows_pre) ” 
  &&  “ (0 <= total) ” 
  &&  “ (total = (total_cells_prefix_87 (matrix) (rows_pre))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (out_len = (output_size * 2 )) ” 
  &&  “ (output_size <= total) ” 
  &&  “ (prefix_state_87 matrix x_pre i output_l ) ” 
  &&  “ (out_len = (Zlength (output_l))) ” 
  &&  “ ((output_size * 2 ) = (Zlength (output_l))) ”
  &&  (((row_sizes_pre + (i * sizeof(INT) ) )) # Int  |-> (Znth i sizes 0))
  **  (IntArray.missing_i row_sizes_pre i 0 rows_pre sizes )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 out_len output_l )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
.

Definition get_row_partial_solve_wit_5 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (output_l: (@list Z)) (data: Z) (out: Z) (out_len: Z) (output_size: Z) (total: Z) (i: Z)  __default__List_Z (PreH1 : (i < rows_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= rows_pre)) (PreH4 : (0 <= total)) (PreH5 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH6 : (0 <= output_size)) (PreH7 : (out_len = (output_size * 2 ))) (PreH8 : (output_size <= total)) (PreH9 : (prefix_state_87 matrix x_pre i output_l )) (PreH10 : (out_len = (Zlength (output_l)))) (PreH11 : ((output_size * 2 ) = (Zlength (output_l)))) ,
  (IntArray.full row_sizes_pre rows_pre sizes )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 out_len output_l )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
|--
  EX (row_ptr: Z) ,
  “ (i < rows_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= rows_pre) ” 
  &&  “ (0 <= total) ” 
  &&  “ (total = (total_cells_prefix_87 (matrix) (rows_pre))) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (out_len = (output_size * 2 )) ” 
  &&  “ (output_size <= total) ” 
  &&  “ (prefix_state_87 matrix x_pre i output_l ) ” 
  &&  “ (out_len = (Zlength (output_l))) ” 
  &&  “ ((output_size * 2 ) = (Zlength (output_l))) ”
  &&  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr (Zlength ((Znth i matrix __default__List_Z))) (Znth i matrix __default__List_Z) )
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntArray.seg data 0 out_len output_l )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
.

Definition get_row_partial_solve_wit_6 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_ptr: Z) (output_l: (@list Z)) (data: Z) (out: Z) (out_len: Z) (output_size: Z) (j: Z) (total: Z) (row_size_i: Z) (i: Z) (PreH1 : (j >= 0)) (PreH2 : (0 <= i)) (PreH3 : (i < rows_pre)) (PreH4 : (row_size_i = (Zlength ((Znth (i) (matrix) ((@nil Z))))))) (PreH5 : (0 <= total)) (PreH6 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH7 : (row_sizes_match_87 matrix sizes )) (PreH8 : (0 <= (Znth i sizes 0))) (PreH9 : ((Znth i sizes 0) <= 100)) (PreH10 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH11 : ((-1) <= j)) (PreH12 : (j < row_size_i)) (PreH13 : (0 <= output_size)) (PreH14 : (out_len = (output_size * 2 ))) (PreH15 : (output_size <= total)) (PreH16 : (scan_state_87 matrix x_pre i j output_l )) (PreH17 : (out_len = (Zlength (output_l)))) (PreH18 : ((output_size * 2 ) = (Zlength (output_l)))) ,
  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.full row_ptr row_size_i (Znth (i) (matrix) ((@nil Z))) )
  **  (IntArray.seg data 0 out_len output_l )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
|--
  “ (j >= 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < rows_pre) ” 
  &&  “ (row_size_i = (Zlength ((Znth (i) (matrix) ((@nil Z)))))) ” 
  &&  “ (0 <= total) ” 
  &&  “ (total = (total_cells_prefix_87 (matrix) (rows_pre))) ” 
  &&  “ (row_sizes_match_87 matrix sizes ) ” 
  &&  “ (0 <= (Znth i sizes 0)) ” 
  &&  “ ((Znth i sizes 0) <= 100) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100))) ” 
  &&  “ ((-1) <= j) ” 
  &&  “ (j < row_size_i) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (out_len = (output_size * 2 )) ” 
  &&  “ (output_size <= total) ” 
  &&  “ (scan_state_87 matrix x_pre i j output_l ) ” 
  &&  “ (out_len = (Zlength (output_l))) ” 
  &&  “ ((output_size * 2 ) = (Zlength (output_l))) ”
  &&  (((row_ptr + (j * sizeof(INT) ) )) # Int  |-> (Znth j (Znth (i) (matrix) ((@nil Z))) 0))
  **  (IntArray.missing_i row_ptr j 0 row_size_i (Znth (i) (matrix) ((@nil Z))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.seg data 0 out_len output_l )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
.

Definition get_row_partial_solve_wit_7 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_ptr: Z) (output_l: (@list Z)) (data: Z) (out: Z) (out_len: Z) (output_size: Z) (j: Z) (total: Z) (row_size_i: Z) (i: Z) (PreH1 : ((Znth j (Znth (i) (matrix) ((@nil Z))) 0) = x_pre)) (PreH2 : (j >= 0)) (PreH3 : (0 <= i)) (PreH4 : (i < rows_pre)) (PreH5 : (row_size_i = (Zlength ((Znth (i) (matrix) ((@nil Z))))))) (PreH6 : (0 <= total)) (PreH7 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH8 : (row_sizes_match_87 matrix sizes )) (PreH9 : (0 <= (Znth i sizes 0))) (PreH10 : ((Znth i sizes 0) <= 100)) (PreH11 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH12 : ((-1) <= j)) (PreH13 : (j < row_size_i)) (PreH14 : (0 <= output_size)) (PreH15 : (out_len = (output_size * 2 ))) (PreH16 : (output_size <= total)) (PreH17 : (scan_state_87 matrix x_pre i j output_l )) (PreH18 : (out_len = (Zlength (output_l)))) (PreH19 : ((output_size * 2 ) = (Zlength (output_l)))) ,
  (IntArray.full row_ptr row_size_i (Znth (i) (matrix) ((@nil Z))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.seg data 0 out_len output_l )
  **  (IntArray.undef_seg data out_len ((total * 2 ) + 2 ) )
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
|--
  “ ((Znth j (Znth (i) (matrix) ((@nil Z))) 0) = x_pre) ” 
  &&  “ (j >= 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < rows_pre) ” 
  &&  “ (row_size_i = (Zlength ((Znth (i) (matrix) ((@nil Z)))))) ” 
  &&  “ (0 <= total) ” 
  &&  “ (total = (total_cells_prefix_87 (matrix) (rows_pre))) ” 
  &&  “ (row_sizes_match_87 matrix sizes ) ” 
  &&  “ (0 <= (Znth i sizes 0)) ” 
  &&  “ ((Znth i sizes 0) <= 100) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100))) ” 
  &&  “ ((-1) <= j) ” 
  &&  “ (j < row_size_i) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (out_len = (output_size * 2 )) ” 
  &&  “ (output_size <= total) ” 
  &&  “ (scan_state_87 matrix x_pre i j output_l ) ” 
  &&  “ (out_len = (Zlength (output_l))) ” 
  &&  “ ((output_size * 2 ) = (Zlength (output_l))) ”
  &&  (((data + (out_len * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg data (out_len + 1 ) ((total * 2 ) + 2 ) )
  **  (IntArray.full row_ptr row_size_i (Znth (i) (matrix) ((@nil Z))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntArray.seg data 0 out_len output_l )
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
.

Definition get_row_partial_solve_wit_8 := 
forall (x_pre: Z) (rows_pre: Z) (row_sizes_pre: Z) (lst_pre: Z) (sizes: (@list Z)) (matrix: (@list (@list Z))) (row_ptr: Z) (output_l: (@list Z)) (data: Z) (out: Z) (out_len: Z) (output_size: Z) (j: Z) (total: Z) (row_size_i: Z) (i: Z) (PreH1 : ((Znth j (Znth (i) (matrix) ((@nil Z))) 0) = x_pre)) (PreH2 : (j >= 0)) (PreH3 : (0 <= i)) (PreH4 : (i < rows_pre)) (PreH5 : (row_size_i = (Zlength ((Znth (i) (matrix) ((@nil Z))))))) (PreH6 : (0 <= total)) (PreH7 : (total = (total_cells_prefix_87 (matrix) (rows_pre)))) (PreH8 : (row_sizes_match_87 matrix sizes )) (PreH9 : (0 <= (Znth i sizes 0))) (PreH10 : ((Znth i sizes 0) <= 100)) (PreH11 : forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100)))) (PreH12 : ((-1) <= j)) (PreH13 : (j < row_size_i)) (PreH14 : (0 <= output_size)) (PreH15 : (out_len = (output_size * 2 ))) (PreH16 : (output_size <= total)) (PreH17 : (scan_state_87 matrix x_pre i j output_l )) (PreH18 : (out_len = (Zlength (output_l)))) (PreH19 : ((output_size * 2 ) = (Zlength (output_l)))) ,
  (IntArray.seg data 0 (out_len + 1 ) (app (output_l) ((cons (i) ((@nil Z))))) )
  **  (IntArray.undef_seg data (out_len + 1 ) ((total * 2 ) + 2 ) )
  **  (IntArray.full row_ptr row_size_i (Znth (i) (matrix) ((@nil Z))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
|--
  “ ((Znth j (Znth (i) (matrix) ((@nil Z))) 0) = x_pre) ” 
  &&  “ (j >= 0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i < rows_pre) ” 
  &&  “ (row_size_i = (Zlength ((Znth (i) (matrix) ((@nil Z)))))) ” 
  &&  “ (0 <= total) ” 
  &&  “ (total = (total_cells_prefix_87 (matrix) (rows_pre))) ” 
  &&  “ (row_sizes_match_87 matrix sizes ) ” 
  &&  “ (0 <= (Znth i sizes 0)) ” 
  &&  “ ((Znth i sizes 0) <= 100) ” 
  &&  “ forall (r: Z) , (((0 <= r) /\ (r < rows_pre)) -> ((0 <= (Znth r sizes 0)) /\ ((Znth r sizes 0) <= 100))) ” 
  &&  “ ((-1) <= j) ” 
  &&  “ (j < row_size_i) ” 
  &&  “ (0 <= output_size) ” 
  &&  “ (out_len = (output_size * 2 )) ” 
  &&  “ (output_size <= total) ” 
  &&  “ (scan_state_87 matrix x_pre i j output_l ) ” 
  &&  “ (out_len = (Zlength (output_l))) ” 
  &&  “ ((output_size * 2 ) = (Zlength (output_l))) ”
  &&  (((data + ((out_len + 1 ) * sizeof(INT) ) )) # Int  |->_)
  **  (IntArray.undef_seg data ((out_len + 1 ) + 1 ) ((total * 2 ) + 2 ) )
  **  (IntArray.seg data 0 (out_len + 1 ) (app (output_l) ((cons (i) ((@nil Z))))) )
  **  (IntArray.full row_ptr row_size_i (Znth (i) (matrix) ((@nil Z))) )
  **  ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data)
  **  ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0)
  **  (IntPtrArray2.missing_i lst_pre rows_pre i row_ptr matrix )
  **  (((lst_pre + (i * sizeof(PTR) ) )) # Ptr  |-> row_ptr)
  **  (IntPtrArray2.full lst_pre rows_pre matrix )
  **  (IntArray.full row_sizes_pre rows_pre sizes )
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
Axiom proof_of_get_row_entail_wit_6 : get_row_entail_wit_6.
Axiom proof_of_get_row_entail_wit_7 : get_row_entail_wit_7.
Axiom proof_of_get_row_entail_wit_8 : get_row_entail_wit_8.
Axiom proof_of_get_row_entail_wit_9_1 : get_row_entail_wit_9_1.
Axiom proof_of_get_row_entail_wit_9_2 : get_row_entail_wit_9_2.
Axiom proof_of_get_row_entail_wit_10 : get_row_entail_wit_10.
Axiom proof_of_get_row_return_wit_1 : get_row_return_wit_1.
Axiom proof_of_get_row_partial_solve_wit_1 : get_row_partial_solve_wit_1.
Axiom proof_of_get_row_partial_solve_wit_2 : get_row_partial_solve_wit_2.
Axiom proof_of_get_row_partial_solve_wit_3_pure : get_row_partial_solve_wit_3_pure.
Axiom proof_of_get_row_partial_solve_wit_3 : get_row_partial_solve_wit_3.
Axiom proof_of_get_row_partial_solve_wit_4 : get_row_partial_solve_wit_4.
Axiom proof_of_get_row_partial_solve_wit_5 : get_row_partial_solve_wit_5.
Axiom proof_of_get_row_partial_solve_wit_6 : get_row_partial_solve_wit_6.
Axiom proof_of_get_row_partial_solve_wit_7 : get_row_partial_solve_wit_7.
Axiom proof_of_get_row_partial_solve_wit_8 : get_row_partial_solve_wit_8.

End VC_Correct.
