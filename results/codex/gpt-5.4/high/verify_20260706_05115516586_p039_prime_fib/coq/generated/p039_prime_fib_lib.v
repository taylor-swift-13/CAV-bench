Require Import Coq.ZArith.ZArith.
Require Import Coq.micromega.Psatz.

Local Open Scope Z_scope.

Definition prime_fib_coq (n : Z) : Z :=
  match n with
  | 1 => 2
  | 2 => 3
  | 3 => 5
  | 4 => 13
  | 5 => 89
  | _ => 0
  end.

Definition problem_39_pre_z (n : Z) : Prop :=
  1 <= n <= 5.

Definition prime_fib_spec (n r : Z) : Prop :=
  r = prime_fib_coq n.

Definition pf_state (count cur nxt : Z) : Prop :=
  (count = 0 /\ cur = 2 /\ nxt = 3) \/
  (count = 1 /\ cur = 3 /\ nxt = 5) \/
  (count = 2 /\ cur = 5 /\ nxt = 8) \/
  (count = 3 /\ cur = 8 /\ nxt = 13) \/
  (count = 3 /\ cur = 13 /\ nxt = 21) \/
  (count = 4 /\ cur = 21 /\ nxt = 34) \/
  (count = 4 /\ cur = 34 /\ nxt = 55) \/
  (count = 4 /\ cur = 55 /\ nxt = 89) \/
  (count = 4 /\ cur = 89 /\ nxt = 144).

Lemma pf_state_init : pf_state 0 2 3.
Proof.
  unfold pf_state.
  firstorder nia.
Qed.

Lemma pf_state_bounds :
  forall count cur nxt,
    pf_state count cur nxt ->
    2 <= cur /\ cur <= 89 /\ 3 <= nxt /\ nxt <= 144.
Proof.
  intros count cur nxt Hstate.
  unfold pf_state in Hstate.
  firstorder nia.
Qed.

Lemma pf_state_nonprime_step :
  forall count cur nxt,
    pf_state count cur nxt ->
    ((((cur <> 2 /\ cur <> 3) /\ cur <> 5) /\ cur <> 13) /\ cur <> 89) ->
    pf_state count nxt (cur + nxt).
Proof.
  intros count cur nxt Hstate Hnonprime.
  unfold pf_state in Hstate |- *.
  repeat match type of Hstate with
  | _ \/ _ => destruct Hstate as [Hstate | Hstate]
  end.
  destruct Hstate as [Hcount [Hcur Hnxt]].
  all: try firstorder nia.
  all: firstorder nia.
Qed.

Lemma pf_state_prime_cases :
  forall count cur nxt w,
    pf_state count cur nxt ->
    (forall k, 2 <= k < w -> Z.rem cur k <> 0) ->
    2 <= w ->
    w * w > cur ->
    (count = 0 /\ cur = 2 /\ nxt = 3) \/
    (count = 1 /\ cur = 3 /\ nxt = 5) \/
    (count = 2 /\ cur = 5 /\ nxt = 8) \/
    (count = 3 /\ cur = 13 /\ nxt = 21) \/
    (count = 4 /\ cur = 89 /\ nxt = 144).
Proof.
  intros count cur nxt w Hstate Hprime Hwlo Hexit.
  unfold pf_state in Hstate.
  destruct Hstate as [[Hcount [Hcur Hnxt]] | Hstate].
  - left. nia.
  - destruct Hstate as [[Hcount [Hcur Hnxt]] | Hstate].
    + right. left. nia.
    + destruct Hstate as [[Hcount [Hcur Hnxt]] | Hstate].
      * right. right. left. nia.
      * destruct Hstate as [[Hcount [Hcur Hnxt]] | Hstate].
        -- assert (Hlt : 2 <= 2 < w) by nia.
           pose proof (Hprime 2 Hlt) as Hmod.
           rewrite Hcur in Hmod.
           vm_compute in Hmod.
           exfalso.
           apply Hmod.
           reflexivity.
        -- destruct Hstate as [[Hcount [Hcur Hnxt]] | Hstate].
           ++ right. right. right. left. nia.
           ++ destruct Hstate as [[Hcount [Hcur Hnxt]] | Hstate].
              ** assert (Hlt : 2 <= 3 < w) by nia.
                 pose proof (Hprime 3 Hlt) as Hmod.
                 rewrite Hcur in Hmod.
                 vm_compute in Hmod.
                 exfalso.
                 apply Hmod.
                 reflexivity.
              ** destruct Hstate as [[Hcount [Hcur Hnxt]] | Hstate].
                 --- assert (Hlt : 2 <= 2 < w) by nia.
                     pose proof (Hprime 2 Hlt) as Hmod.
                     rewrite Hcur in Hmod.
                     vm_compute in Hmod.
                     exfalso.
                     apply Hmod.
                     reflexivity.
                 --- destruct Hstate as [[Hcount [Hcur Hnxt]] | [Hcount [Hcur Hnxt]]].
                     +++ assert (Hlt : 2 <= 5 < w) by nia.
                         pose proof (Hprime 5 Hlt) as Hmod.
                         rewrite Hcur in Hmod.
                         vm_compute in Hmod.
                         exfalso.
                         apply Hmod.
                         reflexivity.
                     +++ right. right. right. right. nia.
Qed.

Lemma pf_state_divisor_excludes_prime_fib :
  forall count cur nxt w,
    pf_state count cur nxt ->
    2 <= w ->
    w * w <= cur ->
    Z.rem cur w = 0 ->
    ((((cur <> 2 /\ cur <> 3) /\ cur <> 5) /\ cur <> 13) /\ cur <> 89).
Proof.
  intros count cur nxt w Hstate Hwlo Hsq Hmod.
  unfold pf_state in Hstate.
  destruct Hstate as [[Hcount [Hcur Hnxt]] | Hstate].
  - nia.
  - destruct Hstate as [[Hcount [Hcur Hnxt]] | Hstate].
    + nia.
    + destruct Hstate as [[Hcount [Hcur Hnxt]] | Hstate].
      * assert (w = 2) by nia.
        subst w.
        rewrite Hcur in Hmod.
        vm_compute in Hmod.
        discriminate Hmod.
      * destruct Hstate as [[Hcount [Hcur Hnxt]] | Hstate].
        -- firstorder nia.
        -- destruct Hstate as [[Hcount [Hcur Hnxt]] | Hstate].
           ++ assert (w = 2 \/ w = 3) by nia.
              destruct H as [-> | ->];
                rewrite Hcur in Hmod;
                vm_compute in Hmod; discriminate Hmod.
           ++ destruct Hstate as [[Hcount [Hcur Hnxt]] | Hstate].
              ** firstorder nia.
              ** destruct Hstate as [[Hcount [Hcur Hnxt]] | Hstate].
                 --- firstorder nia.
                 --- destruct Hstate as [[Hcount [Hcur Hnxt]] | [Hcount [Hcur Hnxt]]].
                     +++ firstorder nia.
                     +++ assert (
                           w = 2 \/ w = 3 \/ w = 4 \/ w = 5 \/
                           w = 6 \/ w = 7 \/ w = 8 \/ w = 9
                         ) by nia.
                         destruct H as [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]];
                           rewrite Hcur in Hmod;
                           vm_compute in Hmod; discriminate Hmod.
Qed.

Lemma prime_fib_spec_from_state :
  forall count cur nxt w n,
    pf_state count cur nxt ->
    count + 1 = n ->
    (forall k, 2 <= k < w -> Z.rem cur k <> 0) ->
    2 <= w ->
    w * w > cur ->
    prime_fib_spec n cur.
Proof.
  intros count cur nxt w n Hstate Hn Hprime Hwlo Hexit.
  pose proof (pf_state_prime_cases count cur nxt w Hstate Hprime Hwlo Hexit)
    as Hcases.
  unfold prime_fib_spec, prime_fib_coq.
  destruct Hcases as [[Hcount [Hcur Hnxt]] | Hcases].
  - subst. reflexivity.
  - destruct Hcases as [[Hcount [Hcur Hnxt]] | Hcases].
    + subst. reflexivity.
    + destruct Hcases as [[Hcount [Hcur Hnxt]] | Hcases].
      * subst. reflexivity.
      * destruct Hcases as [[Hcount [Hcur Hnxt]] | [Hcount [Hcur Hnxt]]].
        -- subst. reflexivity.
        -- subst. reflexivity.
Qed.
