Require Import List ZArith.

Import ListNotations.
Open Scope Z_scope.

Definition int_min : Z := -2147483648.

Definition int_max : Z := 2147483647.

Definition sum_list (l : list Z) : Z :=
  fold_left Z.add l 0.

Definition product_list (l : list Z) : Z :=
  fold_left Z.mul l 1.

Definition list_int_range (l : list Z) : Prop :=
  forall x, In x l -> int_min <= x <= int_max.

Definition prefix_sum_product_int_range (l : list Z) : Prop :=
  forall prefix suffix,
    l = prefix ++ suffix ->
    int_min <= sum_list prefix <= int_max /\
    int_min <= product_list prefix <= int_max.
