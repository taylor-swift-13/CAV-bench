Require Import Coq.Lists.List.
Require Import Coq.ZArith.ZArith.
Require Import SimpleC.SL.SeparationLogic.

Import ListNotations.
Local Open Scope Z_scope.

Definition StartsWithNonSpaceOrEmpty (text : list Z) : Prop :=
  match text with
  | [] => True
  | c :: _ => c <> 32
  end.

Definition AllSpaces (text : list Z) : Prop :=
  Forall (fun c => c = 32) text.

Inductive FixSpacesOutput : list Z -> list Z -> Prop :=
| fix_spaces_nil :
    FixSpacesOutput [] []
| fix_spaces_char : forall c text out,
    c <> 32 ->
    FixSpacesOutput text out ->
    FixSpacesOutput (c :: text) (c :: out)
| fix_spaces_one : forall text out,
    StartsWithNonSpaceOrEmpty text ->
    FixSpacesOutput text out ->
    FixSpacesOutput (32 :: text) (95 :: out)
| fix_spaces_two : forall text out,
    StartsWithNonSpaceOrEmpty text ->
    FixSpacesOutput text out ->
    FixSpacesOutput (32 :: 32 :: text) (95 :: 95 :: out)
| fix_spaces_many : forall spaces text out,
    3 <= Zlength spaces ->
    AllSpaces spaces ->
    StartsWithNonSpaceOrEmpty text ->
    FixSpacesOutput text out ->
    FixSpacesOutput (spaces ++ text) (45 :: out).
