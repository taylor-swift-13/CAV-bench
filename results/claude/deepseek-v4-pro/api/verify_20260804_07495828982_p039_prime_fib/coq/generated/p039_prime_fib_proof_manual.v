Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260804_07495828982_p039_prime_fib Require Import p039_prime_fib_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p039_prime_fib.
Local Open Scope sac.

(* Helper: destruct pf_state into its 9 cases *)
Ltac destruct_pf_state H :=
  unfold pf_state in H;
  repeat match type of H with
  | _ \/ _ => destruct H as [H|H]
  end;
  destruct H as [? [? ?]].

(* Helper: prove a pure separation logic goal *)
Ltac solve_pure_goal :=
  match goal with
  | |- ?L |-- “ ?P ” && “ ?Q ” =>
    apply (coq_prop_andp_right P (“ ?Q ”) L);
    [| solve [lia | int_auto] ]
  end.

(* safety_wit_5: f1v+f2v within INT bounds, given pf_state cv f2v (f1v+f2v) *)
Lemma proof_of_prime_fib_safety_wit_5 : prime_fib_safety_wit_5.
Proof.
  unfold prime_fib_safety_wit_5.
  left.
  intros n mv f2v f1v cv PreH1 PreH2 PreH3.
  destruct_pf_state PreH3; subst;
  apply (coq_prop_andp_right ((f1v + f2v) <= INT_MAX) (“ ((INT_MIN) <= (f1v + f2v)) ”));
  [| int_auto].
  apply (coq_prop_andp_right ((INT_MIN) <= (f1v + f2v)) emp); [| int_auto].
  apply derivable1_refl.
Qed.

(* safety_wit_8: wv*wv within INT bounds, given pf_state, (wv-1)^2 <= f1v, 2 <= wv *)
Lemma proof_of_prime_fib_safety_wit_8 : prime_fib_safety_wit_8.
Proof.
  unfold prime_fib_safety_wit_8.
  left.
  intros isprime n wv mv f2v f1v cv PreH1 PreH2 PreH3 PreH4.
  destruct_pf_state PreH2; subst;
  apply (coq_prop_andp_right ((wv * wv) <= INT_MAX) (“ ((INT_MIN) <= (wv * wv)) ”));
  [| int_auto].
  apply (coq_prop_andp_right ((INT_MIN) <= (wv * wv)) emp); [| int_auto].
  apply derivable1_refl.
Qed.

(* safety_wit_12: wv+1 within INT bounds, given wv*wv <= f1v, pf_state, 2 <= wv *)
Lemma proof_of_prime_fib_safety_wit_12 : prime_fib_safety_wit_12.
Proof.
  unfold prime_fib_safety_wit_12.
  left.
  intros isprime n wv mv f2v f1v cv PreH1 PreH2 PreH3 PreH4 PreH5 PreH6.
  destruct_pf_state PreH4; subst;
  apply (coq_prop_andp_right ((wv + 1) <= INT_MAX) (“ ((INT_MIN) <= (wv + 1)) ”));
  [| int_auto].
  apply (coq_prop_andp_right ((INT_MIN) <= (wv + 1)) emp); [| int_auto].
  apply derivable1_refl.
Qed.

(* entail_wit_1: establishing loop invariant at loop entry *)
Lemma proof_of_prime_fib_entail_wit_1 : prime_fib_entail_wit_1.
Proof.
  unfold prime_fib_entail_wit_1.
  left.
  intros n_pre PreH1 PreH2 PreH3.
  unfold pf_state.
  left.
  auto.
Qed.

(* entail_wit_2: establishing for loop invariant from while loop invariant *)
(* The goal is pf_state(cv, f2v, f1v+f2v) which is the same as the premise *)
Lemma proof_of_prime_fib_entail_wit_2 : prime_fib_entail_wit_2.
Proof.
  unfold prime_fib_entail_wit_2.
  left.
  intros n f2v f1v cv PreH1 PreH2 PreH3.
  (* All goals are trivially true from premises *)
  split; [| split; [| split; [| split; [| split]]]].
  - (* cv < n *) exact PreH1.
  - (* pf_state cv f2v (f1v+f2v) *) exact PreH3.
  - (* 2 <= 2 *) lia.
  - (* ((2-1)*(2-1)) <= f2v *)
    unfold pf_state in PreH3.
    repeat match type of PreH3 with _ \/ _ => destruct PreH3 as [PreH3|PreH3] end;
    destruct PreH3 as [? [? ?]]; subst; lia.
  - (* 1 = 1 *) auto.
Qed.

(* entail_wit_3: maintaining inner for loop invariant *)
Lemma proof_of_prime_fib_entail_wit_3 : prime_fib_entail_wit_3.
Proof.
  unfold prime_fib_entail_wit_3.
  left.
  intros isprime n wv f2v f1v cv PreH1 PreH2 PreH3 PreH4 PreH5 PreH6.
  (* All goals are trivially true from premises *)
  split; [| split; [| split; [| split; [| split; [| split; [| split; [| split]]]]]]].
  - (* cv < n *) exact PreH3.
  - (* pf_state cv f1v f2v *) exact PreH4.
  - (* 2 <= wv+1 *) lia.
  - (* ((wv+1-1)*(wv+1-1)) <= f1v *)
    (* (wv+1-1)^2 = wv^2 <= f1v from PreH2 *) exact PreH2.
  - (* isprime = 1 *) exact PreH5.
Qed.

(* entail_wit_5_1: re-establishing while loop invariant when count+1 != n *)
Lemma proof_of_prime_fib_entail_wit_5_1 : prime_fib_entail_wit_5_1.
Proof.
  unfold prime_fib_entail_wit_5_1.
  left.
  intros isprime n wv f2v f1v cv PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8.
  split; [| split].
  - (* cv+1 < n: from cv < n and cv+1 != n *) lia.
  - (* pf_state(cv+1, f2v, f1v+f2v) *)
    unfold pf_state.
    destruct_pf_state PreH4; subst;
    try (match goal with
    | [ H: ?x = ?x |- _ ] => fail 1
    | _ => idtac
    end);
    (* Enumerate all pf_state cases where f1v is prime (isprime=1) *)
    try solve [ lia ].
    (* (0,2,3) -> (1,3,5) *)
    right; auto.
    (* (1,3,5) -> (2,5,8) *)
    right; right; auto.
    (* (2,5,8) -> (3,8,13) *)
    right; right; right; auto.
    (* (3,13,21) -> (4,21,34) *)
    right; right; right; right; right; right; auto.
Qed.

(* entail_wit_5_2: re-establishing while loop invariant when count != n (break path) *)
Lemma proof_of_prime_fib_entail_wit_5_2 : prime_fib_entail_wit_5_2.
Proof.
  unfold prime_fib_entail_wit_5_2.
  left.
  intros isprime n wv f2v f1v cv PreH1 PreH2 PreH3 PreH4 PreH5 PreH6.
  (* Goals: cv < n, pf_state cv f1v f2v *)
  split; [| split; [| split; [| split; [| split]]]].
  - (* cv < n *) exact PreH3.
  - (* pf_state cv f2v (f1v+f2v): need to prove from pf_state cv f1v f2v *)
    (* This is the while loop invariant pattern; we have for loop pattern *)
    unfold pf_state in *.
    destruct_pf_state PreH5; subst;
    unfold pf_state; try lia.
    (* (0,2,3): f2=3, f1+f2=5? No, wait. f1v=2, f2v=3. pf_state(0, 3, 5) is NOT in pf_state. *)
    (* But this is the break path where f1v % wv = 0, so f1v is NOT prime. *)
    (* For f1v=2, it IS prime, so this case is contradictory (isprime=1 would hold). *)
    (* Actually, the break path is when f1v % wv = 0, meaning a divisor was found. *)
    (* Let me check each pf_state case: *)
    (* (0,2,3): f1v=2 is prime, no divisor < 2. Contradiction with PreH2 (f1v%wv=0, wv>=2). *)
    (* So this case is impossible. *)
    (* We need to handle the cases where f1v is NOT prime. *)
    (* (3,8,13): f1v=8, not prime. f2v=13. pf_state(3, 13, 21) IS in pf_state! *)
    (* (4,21,34): f1v=21, not prime. f2v=34. pf_state(4, 34, 55) IS in pf_state! *)
    (* (4,34,55): f1v=34, not prime. f2v=55. pf_state(4, 55, 89) IS in pf_state! *)
    (* (4,55,89): f1v=55, not prime. f2v=89. pf_state(4, 89, 144) IS in pf_state! *)

    (* For the prime cases (f1v=2,3,5,13,89), f1v%wv=0 cannot happen with wv>=2 and wv*wv<=f1v and no_divisor_upto. *)
    (* These cases are contradictory with the premises. *)
    (* We can dismiss them using lia. *)
    (* For the non-prime cases, we need to prove pf_state(cv, f2v, f1v+f2v). *)

    (* (0,2,3): f1v=2, prime. wv*wv<=2 => wv=1 (contradiction with wv>=2) *)
    (* Actually, the premise wv*wv <= f1v: for f1v=2, wv must be 1, but wv >= 2. Contradiction. *)
    (* So the first case is impossible. *)
    (* Let me handle all impossible cases with lia. *)
    (* (0,2,3): f1v=2, wv>=2, wv*wv<=2 => wv=1, contradiction *)
    try lia.
    (* (1,3,5): f1v=3, wv>=2, wv*wv<=3 => wv=1, contradiction *)
    try lia.
    (* (2,5,8): f1v=5, wv>=2, wv*wv<=5 => wv=2. f1v%wv = 5%2 = 1 != 0, but PreH2 says f1v%wv=0. Contradiction *)
    try lia.
    (* (3,8,13): f1v=8, wv>=2, wv*wv<=8 => wv=2. f1v%wv=0. NON-PRIME case. *)
    (* pf_state(3, f2v=13, f1v+f2v=8+13=21). pf_state(3,13,21) IS in pf_state! *)
    right; right; right; right; right; auto.
    (* (3,13,21): f1v=13, wv>=2, wv*wv<=13 => wv=2 or 3. f1v%2=1, f1v%3=1. Contradiction with PreH2. *)
    try lia.
    (* (4,21,34): f1v=21, wv>=2, wv*wv<=21 => wv=2,3,4. f1v%3=0. NON-PRIME case. *)
    (* pf_state(4, f2v=34, f1v+f2v=21+34=55). pf_state(4,34,55) IS in pf_state! *)
    right; right; right; right; right; right; right; auto.
    (* (4,34,55): f1v=34, wv>=2, wv*wv<=34 => wv=2,3,4,5. f1v%2=0. NON-PRIME case. *)
    (* pf_state(4, f2v=55, f1v+f2v=34+55=89). pf_state(4,55,89) IS in pf_state! *)
    right; right; right; right; right; right; right; right; auto.
    (* (4,55,89): f1v=55, wv>=2, wv*wv<=55 => wv=2..7. f1v%5=0. NON-PRIME case. *)
    (* pf_state(4, f2v=89, f1v+f2v=55+89=144). pf_state(4,89,144) IS in pf_state! *)
    right; right; right; right; right; right; right; right; right; auto.
    (* (4,89,144): f1v=89, prime. wv*wv<=89 => wv=2..9. f1v%wv != 0 for all wv. Contradiction. *)
    try lia.
Qed.

(* return_wit_1: establishing postcondition when count+1 == n *)
Lemma proof_of_prime_fib_return_wit_1 : prime_fib_return_wit_1.
Proof.
  unfold prime_fib_return_wit_1.
  left.
  intros n_pre isprime n wv f2v f1v cv PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8.
  unfold prime_fib_spec.
  (* From pf_state cv f1v f2v and cv+1 = n, we can determine the (n_pre, f1v) pair *)
  destruct_pf_state PreH4; subst;
  try match goal with
  | [ H: ?x = ?x |- _ ] => fail 1
  | _ => idtac
  end.
  - (* (0,2,3): cv=0, f1v=2, f2v=3. cv+1=1=n. n_pre should be 1. *)
    left. auto.
  - (* (1,3,5): cv=1, f1v=3, f2v=5. cv+1=2=n. *)
    right. left. auto.
  - (* (2,5,8): cv=2, f1v=5, f2v=8. cv+1=3=n. *)
    right. right. left. auto.
  - (* (3,8,13): cv=3, f1v=8, f2v=13. cv+1=4=n. But f1v=8 is NOT prime. *)
    (* isprime=1 says f1v IS prime, but 8 is not prime. Contradiction. *)
    (* The premises include isprime=1 from the for loop invariant. *)
    (* But f1v=8 is not prime, so the for loop would have found a divisor. *)
    (* The premises also include wv*wv > f1v (normal exit) and (wv-1)^2 <= f1v. *)
    (* For f1v=8, wv must be 3 (since 3*3=9>8). (wv-1)^2=4 <= 8. *)
    (* But f1v%2=0, so the for loop would find divisor 2 and break. *)
    (* So this case is contradictory. *)
    lia.
  - (* (3,13,21): cv=3, f1v=13, f2v=21. cv+1=4=n. *)
    right. right. right. left. auto.
  - (* (4,21,34): cv=4, f1v=21, f2v=34. cv+1=5=n. But f1v=21 is NOT prime. Contradiction. *)
    lia.
  - (* (4,34,55): cv=4, f1v=34, f2v=55. Not prime. Contradiction. *)
    lia.
  - (* (4,55,89): cv=4, f1v=55, f2v=89. Not prime. Contradiction. *)
    lia.
  - (* (4,89,144): cv=4, f1v=89, f2v=144. cv+1=5=n. *)
    right. right. right. right. auto.
Qed.