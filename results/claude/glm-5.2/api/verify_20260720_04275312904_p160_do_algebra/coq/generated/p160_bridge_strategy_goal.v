Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Lists.List.
Require Import Coq.Strings.String.
Require Import Coq.micromega.Psatz.
From SimpleC.SL Require Import SeparationLogic.
Import naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope sac.
Local Open Scope string.

(* Bridge rule id 100: match CharArray.full(p, n, l) (available) against
   CharArray.full(p, n2, l2) (goal) sharing the same pointer, discharging
   the size/content difference via pure VCs (n = n2) and (l = l2).
   This connects store_string's rewrite (string_length(payload)+1, c_string(payload))
   to CharPtrArray2's decomposition (Zlength(rows[i]), rows[i]) using the pure
   facts rows[i] = c_string(row_payload_z_160(rows[i])) and
   Zlength(rows[i]) = string_length(row_payload_z_160(rows[i])) + 1. *)
Definition p160_bridge_strategy100 :=
  forall (p : Z) (n : Z) (l : (@list Z)),
    TT &&
    emp **
    ((CharArray.full p n l))
    |--
    (
    TT &&
    emp
    ) ** (
    ALL (n2 : Z),
    ALL (l2 : (@list Z)),
      TT &&
      (“ (n = n2) ”) &&
      (“ (l = l2) ”) &&
      emp -*
      TT &&
      emp **
      ((CharArray.full p n2 l2))
    ).

Module Type p160_bridge_Strategy_Correct.
  Axiom p160_bridge_strategy100_correctness : p160_bridge_strategy100.
End p160_bridge_Strategy_Correct.
