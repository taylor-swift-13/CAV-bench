Require Import ZArith.
Require Import Lia.

Local Open Scope Z_scope.

Definition problem_39_pre_z (n : Z) : Prop :=
  1 <= n <= 5.

Definition prime_fib_spec (n r : Z) : Prop :=
  match n with
  | 1 => r = 2
  | 2 => r = 3
  | 3 => r = 5
  | 4 => r = 13
  | 5 => r = 89
  | _ => False
  end.

Definition pf_state (count f1 f2 : Z) : Prop :=
  (count = 0 /\ f1 = 2 /\ f2 = 3) \/
  (count = 1 /\ f1 = 3 /\ f2 = 5) \/
  (count = 2 /\ f1 = 5 /\ f2 = 8) \/
  (count = 3 /\ ((f1 = 8 /\ f2 = 13) \/ (f1 = 13 /\ f2 = 21))) \/
  (count = 4 /\ ((f1 = 21 /\ f2 = 34) \/ (f1 = 34 /\ f2 = 55) \/ (f1 = 55 /\ f2 = 89) \/ (f1 = 89 /\ f2 = 144))).

Lemma pf_state_prime_transition :
  forall n count f1 f2 w,
    pf_state count f1 f2 ->
    count < n ->
    1 <= n <= 5 ->
    count + 1 <> n ->
    2 <= w ->
    w * w > f1 ->
    (forall k, 2 <= k < w -> f1 mod k <> 0) ->
    pf_state (count + 1) f2 (f1 + f2).
Proof.
  intros n count f1 f2 w Hstate Hlt Hn Hneq Hw Hsq Hprime.
  unfold pf_state in *.
  destruct Hstate as [[-> [-> ->]]
    | [[-> [-> ->]]
    | [[-> [-> ->]]
    | [[-> [[-> ->] | [-> ->]]]
    | [-> [[-> ->] | [[-> ->] | [[-> ->] | [-> ->]]]]]]]]].
  - right; left; repeat split; lia.
  - right; right; left; repeat split; lia.
  - right; right; right; left. split; [lia|left; repeat split; lia].
  - assert (2 < w) by nia.
    assert (2 <= 2 < w) by lia.
    specialize (Hprime 2 H0). vm_compute in Hprime. contradiction.
  - right; right; right; right. split; [lia|left; repeat split; lia].
  - assert (3 < w) by nia.
    assert (2 <= 3 < w) by lia.
    specialize (Hprime 3 H0). vm_compute in Hprime. contradiction.
  - assert (2 < w) by nia.
    assert (2 <= 2 < w) by lia.
    specialize (Hprime 2 H0). vm_compute in Hprime. contradiction.
  - assert (5 < w) by nia.
    assert (2 <= 5 < w) by lia.
    specialize (Hprime 5 H0). vm_compute in Hprime. contradiction.
  - exfalso. lia.
Qed.

Lemma pf_state_composite_transition :
  forall count f1 f2,
    pf_state count f1 f2 ->
    (((f1 <> 2 /\ f1 <> 3) /\ f1 <> 5) /\ f1 <> 13) /\ f1 <> 89 ->
    pf_state count f2 (f1 + f2).
Proof.
  intros count f1 f2 Hstate Hnp.
  unfold pf_state in *.
  destruct Hstate as [[-> [-> ->]]
    | [[-> [-> ->]]
    | [[-> [-> ->]]
    | [[-> [[-> ->] | [-> ->]]]
    | [-> [[-> ->] | [[-> ->] | [[-> ->] | [-> ->]]]]]]]]].
  - tauto.
  - tauto.
  - tauto.
  - right; right; right; left. split; [lia|right; repeat split; lia].
  - tauto.
  - right; right; right; right. split; [lia|right; left; repeat split; lia].
  - right; right; right; right. split; [lia|right; right; left; repeat split; lia].
  - right; right; right; right. split; [lia|right; right; right; repeat split; lia].
  - tauto.
Qed.

Lemma pf_state_return_spec :
  forall n count f1 f2 w,
    pf_state count f1 f2 ->
    count + 1 = n ->
    1 <= n <= 5 ->
    2 <= w ->
    w * w > f1 ->
    (forall k, 2 <= k < w -> f1 mod k <> 0) ->
    prime_fib_spec n f1.
Proof.
  intros n count f1 f2 w Hstate Heq Hn Hw Hsq Hprime.
  unfold pf_state, prime_fib_spec in *.
  destruct Hstate as [Hstate | [Hstate | [Hstate | [Hstate | Hstate]]]].
  - destruct Hstate as [Hcount [Hf1 Hf2]]. subst. now simpl.
  - destruct Hstate as [Hcount [Hf1 Hf2]]. subst. now simpl.
  - destruct Hstate as [Hcount [Hf1 Hf2]]. subst. now simpl.
  - destruct Hstate as [Hcount [[Hf1 Hf2] | [Hf1 Hf2]]].
    + subst.
      assert (w <> 2) by nia.
      assert (3 <= w) by lia.
      assert (2 <= 2 < w) by lia.
      specialize (Hprime 2 H1). vm_compute in Hprime. contradiction.
    + subst. now simpl.
  - destruct Hstate as [Hcount [[Hf1 Hf2] | [[Hf1 Hf2] | [[Hf1 Hf2] | [Hf1 Hf2]]]]].
    + subst.
      assert (w <> 2) by nia.
      assert (w <> 3) by nia.
      assert (w <> 4) by nia.
      assert (5 <= w) by lia.
      assert (Hk : 2 <= 3 < w) by lia.
      specialize (Hprime 3 Hk). vm_compute in Hprime. contradiction.
    + subst.
      assert (w <> 2) by nia.
      assert (3 <= w) by lia.
      assert (Hk : 2 <= 2 < w) by lia.
      specialize (Hprime 2 Hk). vm_compute in Hprime. contradiction.
    + subst.
      assert (w <> 2) by nia.
      assert (w <> 3) by nia.
      assert (w <> 4) by nia.
      assert (w <> 5) by nia.
      assert (6 <= w) by lia.
      assert (Hk : 2 <= 5 < w) by lia.
      specialize (Hprime 5 Hk). vm_compute in Hprime. contradiction.
    + subst. now simpl.
Qed.
