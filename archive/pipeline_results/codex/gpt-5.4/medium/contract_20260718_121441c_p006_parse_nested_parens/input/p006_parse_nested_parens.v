Require Import ZArith.
Require Import List.

Import ListNotations.
Open Scope Z_scope.

Definition is_space (c : Z) : Prop := c = 32.

Definition is_open_paren (c : Z) : Prop := c = 40.

Definition is_close_paren (c : Z) : Prop := c = 41.

Definition is_paren_char (c : Z) : Prop :=
  is_open_paren c \/ is_close_paren c.

Fixpoint take_group (s : list Z) : list Z * list Z :=
  match s with
  | [] => ([], [])
  | c :: rest =>
      if Z.eq_dec c 32 then ([], rest)
      else
        let '(grp, tail) := take_group rest in
        (c :: grp, tail)
  end.

Fixpoint split_groups_fuel (fuel : nat) (s : list Z) : list (list Z) :=
  match fuel with
  | O => []
  | S fuel' =>
      match s with
      | [] => []
      | c :: rest =>
          if Z.eq_dec c 32 then split_groups_fuel fuel' rest
          else
            let '(grp, tail) := take_group s in
            grp :: split_groups_fuel fuel' tail
      end
  end.

Definition split_groups (s : list Z) : list (list Z) :=
  split_groups_fuel (length s) s.

Fixpoint depth_scan (g : list Z) (level max_level : Z) : Z :=
  match g with
  | [] => max_level
  | c :: rest =>
      if Z.eq_dec c 40 then
        let next_level := level + 1 in
        depth_scan rest next_level (Z.max max_level next_level)
      else
        if Z.eq_dec c 41 then
          depth_scan rest (Z.max 0 (level - 1)) max_level
        else
          depth_scan rest level max_level
  end.

Definition group_depth (g : list Z) : Z := depth_scan g 0 0.

Fixpoint final_level (g : list Z) : Z :=
  match g with
  | [] => 0
  | c :: rest =>
      if Z.eq_dec c 40 then 1 + final_level rest
      else if Z.eq_dec c 41 then final_level rest - 1
      else final_level rest
  end.

Fixpoint prefix_levels_nonnegative (g : list Z) (level : Z) : Prop :=
  match g with
  | [] => 0 <= level
  | c :: rest =>
      if Z.eq_dec c 40 then
        0 <= level /\ prefix_levels_nonnegative rest (level + 1)
      else if Z.eq_dec c 41 then
        0 <= level /\ prefix_levels_nonnegative rest (level - 1)
      else False
  end.

Definition ValidGroup (g : list Z) : Prop :=
  g <> [] /\
  Forall is_paren_char g /\
  prefix_levels_nonnegative g 0 /\
  final_level g = 0.

Definition ValidNestedParensInput (s : list Z) : Prop :=
  Forall (fun c => is_space c \/ is_paren_char c) s /\
  Forall ValidGroup (split_groups s).

Definition ParseNestedParensSpec (s out : list Z) : Prop :=
  ValidNestedParensInput s /\
  out = map group_depth (split_groups s).
