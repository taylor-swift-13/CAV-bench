Require Import Coq.ZArith.ZArith.
Require Import Coq.micromega.Psatz.
Require Import Coq.Lists.List.
Import ListNotations.
From SimpleC.SL Require Import Mem SeparationLogic.
From AUXLib Require Import int_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Import naive_C_Rules.
Local Open Scope sac.
Local Open Scope Z_scope.

Lemma gt_restore_pure_precondition : forall (P:Prop) (A B:Assertion),
  ( “ P ” && A |-- B) -> P -> (A |-- B).
Proof.
  intros P A B HPQ HP.
  eapply derivable1_trans; [ | exact HPQ ].
  entailer!.
Qed.

Ltac gt_unlift H :=
  let P := type of H in
  eapply (gt_restore_pure_precondition P); [ clear H | exact H ].

From Ltac2 Require Import Ltac2.
Set Default Proof Mode "Classic".

Ltac2 gt_restore_generated () :=
  List.iter (fun hyp =>
    let (id, _, _) := hyp in
    let name := Ident.to_string id in
    if Int.ge (String.length name) 4 then
      if String.equal (String.sub name 0 4) "PreH" then
        (ltac1:(h |- gt_unlift h)) (Ltac1.of_ident id)
      else ()
    else ()) (List.rev (Control.hyps ())).

Ltac gt_restore_preconditions := ltac2:(gt_restore_generated ()).

Ltac gt_enter_vc :=
  try match goal with |- _ \/ _ => left; intros end;
  gt_restore_preconditions.

Ltac gt_pre_process :=
  try Unfold;
  match goal with |- _ \/ _ => left | _ => idtac end;
  intros;
  gt_restore_preconditions;
  poly_store_unfold;
  Rename pre_process_pure;
  try (solve [entailer_with ltac:(lia || nia || int_auto)]).

Ltac gt_close_small_array :=
  first [
    match goal with |- _ |-- IntArray.seg _ _ _ [_] =>
      rewrite IntArray.seg_unfold;
      rewrite IntArray.seg_empty;
      cbn [StoreIntAsElement.storeA];
      entailer_with ltac:(lia || nia || int_auto)
    end
  | match goal with |- _ |-- CharArray.full _ 1 [_] =>
      rewrite CharArray.full_unfold;
      rewrite CharArray.seg_empty;
      cbn [StoreCharAsElement.storeA];
      entailer_with ltac:(lia || nia || int_auto)
    end ].

Tactic Notation "entailer!" :=
  gt_enter_vc;
  repeat rewrite CharArray.undef_seg_empty;
  repeat rewrite IntArray.undef_seg_empty;
  repeat rewrite PtrArray.undef_seg_empty;
  entailer_with ltac:(lia || nia || int_auto);
  try solve [gt_close_small_array].

Tactic Notation "Intros" :=
  gt_enter_vc;
  set_String_name; pureIntros; subst_all_strings.
