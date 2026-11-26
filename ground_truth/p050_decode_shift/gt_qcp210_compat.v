Require Import Coq.ZArith.ZArith.
Require Import Coq.micromega.Psatz.
From SimpleC.SL Require Import Mem SeparationLogic.
From AUXLib Require Import int_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Import naive_C_Rules.
Local Open Scope sac.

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

Ltac gt_restore_preconditions :=
  repeat match goal with H : ?P |- _ =>
    lazymatch type of P with Prop => gt_unlift H end
  end.

Ltac gt_pre_process :=
  try Unfold;
  match goal with |- _ \/ _ => left | _ => idtac end;
  intros;
  gt_restore_preconditions;
  poly_store_unfold;
  Rename pre_process_pure;
  try (solve [entailer_with ltac:(lia || nia || int_auto)]).

Tactic Notation "entailer!" :=
  repeat rewrite CharArray.undef_seg_empty;
  repeat rewrite IntArray.undef_seg_empty;
  repeat rewrite PtrArray.undef_seg_empty;
  entailer_with ltac:(lia || nia || int_auto).
