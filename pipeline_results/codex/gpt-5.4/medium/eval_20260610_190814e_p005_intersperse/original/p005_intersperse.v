Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.

Import ListNotations.
Open Scope Z_scope.

Fixpoint problem_5_output (l : list Z) (delimeter : Z) : list Z :=
  match l with
  | [] => []
  | [x] => [x]
  | x :: xs => x :: delimeter :: problem_5_output xs delimeter
  end.
