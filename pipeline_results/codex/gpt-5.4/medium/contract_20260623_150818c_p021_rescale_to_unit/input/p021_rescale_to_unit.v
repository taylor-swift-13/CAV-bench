From Coq Require Import ZArith Lists.List QArith.

Import ListNotations.
Open Scope Z_scope.
Open Scope Q_scope.

Definition p021_rescale_to_unit_zlength {A} (xs : list A) : Z :=
  Z.of_nat (length xs).

Definition p021_rescale_to_unit_znth (i : Z) (xs : list Z) (d : Z) : Z :=
  nth (Z.to_nat i) xs d.

Definition p021_rescale_to_unit_qnth (i : Z) (xs : list Q) : Q :=
  nth (Z.to_nat i) xs 0.

Definition p021_rescale_to_unit_list_min (xs : list Z) : Z :=
  match xs with
  | [] => 0
  | x :: xs' => fold_left Z.min xs' x
  end.

Definition p021_rescale_to_unit_list_max (xs : list Z) : Z :=
  match xs with
  | [] => 0
  | x :: xs' => fold_left Z.max xs' x
  end.

Definition p021_rescale_to_unit_bounded_value (x : Z) : Prop :=
  (-100000 <= x <= 100000)%Z.

Definition p021_rescale_to_unit_input_payload
    (n : Z) (nums : list Z) : Prop :=
  p021_rescale_to_unit_zlength nums = n /\
  Forall p021_rescale_to_unit_bounded_value nums.

Definition p021_rescale_to_unit_input_model
    (_addr n : Z) : Prop :=
  exists nums, p021_rescale_to_unit_input_payload n nums.

Definition p021_rescale_to_unit_all_zero (xs : list Q) : Prop :=
  Forall (fun y => Qeq y 0) xs.

Definition p021_rescale_to_unit_rescaled_value (lo hi x : Z) : Q :=
  (inject_Z (x - lo) / inject_Z (hi - lo))%Q.

Definition p021_rescale_to_unit_values_spec
    (nums : list Z) (out : list Q) : Prop :=
  let n := p021_rescale_to_unit_zlength nums in
  let lo := p021_rescale_to_unit_list_min nums in
  let hi := p021_rescale_to_unit_list_max nums in
  p021_rescale_to_unit_zlength out = n /\
  if Z.eqb hi lo then
    p021_rescale_to_unit_all_zero out
  else
    forall (i : Z),
      (0 <= i < n)%Z ->
      Qeq
        (p021_rescale_to_unit_qnth i out)
        (p021_rescale_to_unit_rescaled_value
           lo hi (p021_rescale_to_unit_znth i nums 0)).

Definition p021_rescale_to_unit_result_model
    (_addr n _out : Z) : Prop :=
  exists nums out,
    p021_rescale_to_unit_input_payload n nums /\
    p021_rescale_to_unit_values_spec nums out.

Definition p021_rescale_to_unit_result_exists
    (_addr n : Z) : Prop :=
  exists nums out,
    p021_rescale_to_unit_input_payload n nums /\
    p021_rescale_to_unit_values_spec nums out.
