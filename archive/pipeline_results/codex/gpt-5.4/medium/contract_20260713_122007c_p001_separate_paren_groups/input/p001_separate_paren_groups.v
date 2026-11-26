Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.

Import ListNotations.
Open Scope Z_scope.

Fixpoint filter_parens (s : list Z) : list Z :=
  match s with
  | [] => []
  | c :: tl =>
      if Z.eq_dec c 40 then 40 :: filter_parens tl
      else if Z.eq_dec c 41 then 41 :: filter_parens tl
      else filter_parens tl
  end.

Fixpoint primitive_group_body_aux (body : list Z) (depth : Z) : Prop :=
  match body with
  | [] => depth = 0
  | c :: tl =>
      (c = 40 /\ primitive_group_body_aux tl (depth + 1)) \/
      (c = 41 /\
       0 < depth /\
       match tl with
       | [] => depth - 1 = 0
       | _ :: _ => 0 < depth - 1 /\ primitive_group_body_aux tl (depth - 1)
       end)
  end.

Definition primitive_group_body (body : list Z) : Prop :=
  body <> [] /\ primitive_group_body_aux body 0.

Inductive rows_match_filtered : list (list Z) -> list Z -> Prop :=
| rows_match_filtered_nil :
    rows_match_filtered [] []
| rows_match_filtered_cons : forall body rows rest,
    primitive_group_body body ->
    rows_match_filtered rows rest ->
    rows_match_filtered ((body ++ [0]) :: rows) (body ++ rest).

Definition separate_paren_groups_result
           (chars : list Z)
           (rows : list (list Z)) : Prop :=
  rows_match_filtered rows (filter_parens chars).

Definition separate_paren_groups_input (chars : list Z) : Prop :=
  exists rows, separate_paren_groups_result chars rows.
