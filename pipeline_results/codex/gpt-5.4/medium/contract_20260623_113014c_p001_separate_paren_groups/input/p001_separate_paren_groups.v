Require Import Coq.Lists.List.
Require Import Coq.ZArith.ZArith.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.

Import ListNotations.
Local Open Scope Z_scope.
Import naive_C_Rules.
Local Open Scope sac.

Fixpoint concat_groups (groups : list (list Z)) : list Z :=
  match groups with
  | [] => []
  | g :: rest => g ++ concat_groups rest
  end.

Fixpoint keep_parens (chars : list Z) : list Z :=
  match chars with
  | [] => []
  | ch :: rest =>
      if Z.eq_dec ch 32 then keep_parens rest else ch :: keep_parens rest
  end.

Fixpoint space_or_paren_chars (chars : list Z) : Prop :=
  match chars with
  | [] => True
  | ch :: rest =>
      (ch = 32 \/ ch = 40 \/ ch = 41) /\ space_or_paren_chars rest
  end.

Fixpoint no_zero_chars (chars : list Z) : Prop :=
  match chars with
  | [] => True
  | ch :: rest => ch <> 0 /\ no_zero_chars rest
  end.

Definition paren_step (depth ch : Z) : Z :=
  if Z.eq_dec ch 40 then depth + 1 else depth - 1.

Fixpoint balanced_group_from (depth : Z) (group : list Z) : Prop :=
  match group with
  | [] => depth = 0
  | ch :: rest =>
      (ch = 40 \/ ch = 41) /\
      let depth' := paren_step depth ch in
      0 <= depth' /\
      match rest with
      | [] => depth' = 0
      | _ => 0 < depth' /\ balanced_group_from depth' rest
      end
  end.

Definition BalancedParenGroup (group : list Z) : Prop :=
  group <> [] /\ balanced_group_from 0 group.

Fixpoint balanced_groups (groups : list (list Z)) : Prop :=
  match groups with
  | [] => True
  | group :: rest => BalancedParenGroup group /\ balanced_groups rest
  end.

Definition SeparateParenGroupsSpec (chars : list Z) (groups : list (list Z)) : Prop :=
  space_or_paren_chars chars /\
  keep_parens chars = concat_groups groups /\
  balanced_groups groups.

Definition SeparateParenInput (chars : list Z) : Prop :=
  exists groups, groups <> [] /\ SeparateParenGroupsSpec chars groups.

Definition CStringArraySlots (data : addr) (n : Z) : Assertion :=
  PtrArray.undef_full data n.

Definition CStringParenGroup (p : addr) (group : list Z) : Assertion :=
  “ BalancedParenGroup group /\ no_zero_chars group ” &&
  CharArray.full p (Zlength group + 1) (group ++ [0]).

Fixpoint CStringGroupsAt (ptrs : list Z) (groups : list (list Z)) : Assertion :=
  match ptrs, groups with
  | [], [] => emp
  | p :: ptrs', group :: groups' =>
      CStringParenGroup p group ** CStringGroupsAt ptrs' groups'
  | _, _ => “ False ” && emp
  end.

Definition StringArrayResult (data : addr) (groups : list (list Z)) : Assertion :=
  EX ptrs : list Z,
    “ Zlength ptrs = Zlength groups ” &&
    PtrArray.full data (Zlength groups) ptrs **
    CStringGroupsAt ptrs groups.
