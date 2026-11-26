Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Lia.
From AUXLib Require Import ListLib.

Import ListNotations.
Open Scope Z_scope.

Definition is_space (c : Z) : bool := Z.eqb c 32.

Definition paren_char (c : Z) : Prop := c = 40 \/ c = 41.

Definition paren_or_space (c : Z) : Prop := c = 32 \/ paren_char c.

Definition paren_delta (c : Z) : Z :=
  if Z.eqb c 40 then 1 else if Z.eqb c 41 then -1 else 0.

Fixpoint split_paren_groups_aux (current input : list Z) : list (list Z) :=
  match input with
  | [] =>
      match current with
      | [] => []
      | _ => [rev current]
      end
  | ch :: rest =>
      if is_space ch then
        match current with
        | [] => split_paren_groups_aux [] rest
        | _ => rev current :: split_paren_groups_aux [] rest
        end
      else
        split_paren_groups_aux (ch :: current) rest
  end.

Definition split_paren_groups (input : list Z) : list (list Z) :=
  split_paren_groups_aux [] input.

Definition group_balance_upto (group : list Z) (i : Z) : Z :=
  fold_left Z.add (map paren_delta (sublist 0 i group)) 0.

Definition balanced_paren_group (group : list Z) : Prop :=
  Forall paren_char group /\
  0 < Zlength group /\
  group_balance_upto group (Zlength group) = 0 /\
  (forall i, 0 <= i <= Zlength group -> 0 <= group_balance_upto group i).

Definition group_max_depth (group : list Z) (depth : Z) : Prop :=
  0 <= depth /\
  (forall i, 0 <= i <= Zlength group -> group_balance_upto group i <= depth) /\
  (exists i, 0 <= i <= Zlength group /\ group_balance_upto group i = depth).

Definition group_output_spec (group : list Z) (depth : Z) : Prop :=
  balanced_paren_group group /\ group_max_depth group depth.

Definition problem_6_pre (input : list Z) : Prop :=
  Forall paren_or_space input /\
  Forall balanced_paren_group (split_paren_groups input).

Definition problem_6_spec (input output : list Z) : Prop :=
  Forall2 group_output_spec (split_paren_groups input) output.
