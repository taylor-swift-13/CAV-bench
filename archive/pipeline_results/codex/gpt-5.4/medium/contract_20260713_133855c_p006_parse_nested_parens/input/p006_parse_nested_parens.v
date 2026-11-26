Require Import Coq.Lists.List.
Require Import Coq.ZArith.ZArith.

Import ListNotations.
Open Scope Z_scope.

Fixpoint split_groups_aux (s current_rev : list Z) : list (list Z) :=
  match s with
  | [] =>
      match current_rev with
      | [] => []
      | _ => [rev current_rev]
      end
  | x :: xs =>
      if Z.eqb x 32 then
        match current_rev with
        | [] => split_groups_aux xs []
        | _ => rev current_rev :: split_groups_aux xs []
        end
      else split_groups_aux xs (x :: current_rev)
  end.

Definition split_groups (s : list Z) : list (list Z) :=
  split_groups_aux s [].

Fixpoint valid_paren_group_aux (depth : Z) (g : list Z) : Prop :=
  match g with
  | [] => depth = 0
  | x :: xs =>
      ((x = 40 /\ 0 <= depth /\ valid_paren_group_aux (depth + 1) xs) \/
       (x = 41 /\ 0 < depth /\ valid_paren_group_aux (depth - 1) xs))
  end.

Definition valid_paren_group (g : list Z) : Prop :=
  g <> [] /\ valid_paren_group_aux 0 g.

Definition valid_paren_string (s : list Z) : Prop :=
  Forall valid_paren_group (split_groups s).

Fixpoint group_depth_aux (depth max_depth : Z) (g : list Z) : Z :=
  match g with
  | [] => max_depth
  | x :: xs =>
      if Z.eqb x 40 then
        let depth' := depth + 1 in
        group_depth_aux depth' (Z.max max_depth depth') xs
      else group_depth_aux (depth - 1) max_depth xs
  end.

Definition group_depth (g : list Z) : Z :=
  group_depth_aux 0 0 g.

Fixpoint map_group_depth (groups : list (list Z)) : list Z :=
  match groups with
  | [] => []
  | g :: gs => group_depth g :: map_group_depth gs
  end.

Definition parse_nested_parens_result (s : list Z) : list Z :=
  map_group_depth (split_groups s).
