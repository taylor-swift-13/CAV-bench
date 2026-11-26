Require Import Coq.ZArith.ZArith.
Require Import Coq.micromega.Psatz.

Local Open Scope Z_scope.

Definition problem_39_pre_z (n : Z) : Prop :=
  1 <= n <= 5.

Definition pf_state (count curr nxt : Z) : Prop :=
  (count = 0 /\ curr = 2 /\ nxt = 3) \/
  (count = 1 /\ curr = 3 /\ nxt = 5) \/
  (count = 2 /\ curr = 5 /\ nxt = 8) \/
  (count = 3 /\ curr = 8 /\ nxt = 13) \/
  (count = 3 /\ curr = 13 /\ nxt = 21) \/
  (count = 4 /\ curr = 21 /\ nxt = 34) \/
  (count = 4 /\ curr = 34 /\ nxt = 55) \/
  (count = 4 /\ curr = 55 /\ nxt = 89) \/
  (count = 4 /\ curr = 89 /\ nxt = 144).

Definition prime_fib_spec (n r : Z) : Prop :=
  (n = 1 /\ r = 2) \/
  (n = 2 /\ r = 3) \/
  (n = 3 /\ r = 5) \/
  (n = 4 /\ r = 13) \/
  (n = 5 /\ r = 89).

Lemma pf_state_init : pf_state 0 2 3.
Proof.
  left; repeat split.
Qed.

Lemma pf_state_prime_continue :
  forall count curr nxt n,
    pf_state count curr nxt ->
    count < n ->
    n <= 5 ->
    count + 1 <> n ->
    curr <> 8 ->
    curr <> 21 ->
    curr <> 34 ->
    curr <> 55 ->
    pf_state (count + 1) nxt (curr + nxt).
Proof.
  intros count curr nxt n Hstate Hlt Hn Hneq H8 H21 H34 H55.
  unfold pf_state in *.
  firstorder nia.
Qed.

Lemma pf_state_composite_continue :
  forall count curr nxt,
    pf_state count curr nxt ->
    curr <> 2 ->
    curr <> 3 ->
    curr <> 5 ->
    curr <> 13 ->
    curr <> 89 ->
    pf_state count nxt (curr + nxt).
Proof.
  intros count curr nxt Hstate H2 H3 H5 H13 H89.
  unfold pf_state in *.
  firstorder nia.
Qed.

Lemma pf_state_prime_result :
  forall count curr nxt n,
    pf_state count curr nxt ->
    count + 1 = n ->
    curr <> 8 ->
    curr <> 21 ->
    curr <> 34 ->
    curr <> 55 ->
    prime_fib_spec n curr.
Proof.
  intros count curr nxt n Hstate Hn H8 H21 H34 H55.
  unfold pf_state, prime_fib_spec in *.
  firstorder nia.
Qed.
