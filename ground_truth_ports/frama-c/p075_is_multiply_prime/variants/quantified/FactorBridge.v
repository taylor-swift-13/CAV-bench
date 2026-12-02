From Coq Require Import ZArith Lia List Bool.
Import ListNotations.
Open Scope Z_scope.

Definition prime_factor (p : Z) :=
  2 <= p /\ forall d, d < p -> 2 <= d -> Z.rem p d <> 0.
Definition primes : list Z := [2;3;5;7;11;13;17;19;23].

Ltac cases_from z lo n :=
  lazymatch n with
  | O => try lia
  | S ?k => let h := fresh in
      destruct (Z.eq_dec z lo) as [h|h];
      [ subst z | let lo' := eval vm_compute in (lo+1) in cases_from z lo' k ]
  end.

Lemma small_primes p : 2 <= p <= 24 -> (prime_factor p <-> In p primes).
Proof.
  intros H; split.
  - intros [_ F]. cases_from p 2 23%nat;
      first [solve [simpl; intuition congruence] | exfalso;
        first [solve [apply (F 2); vm_compute; congruence]
              |solve [apply (F 3); vm_compute; congruence]
              |solve [apply (F 5); vm_compute; congruence]]].
  - cbv [primes In]. intros Hmem. repeat destruct Hmem as [Hmem|Hmem];
      try contradiction; subst p; split; try lia;
      intros d D E; cases_from d 2 22%nat; vm_compute; discriminate.
Qed.

Definition products := flat_map (fun p => flat_map
    (fun q => map (fun r => p*q*r) primes) primes) primes.

Lemma product_spec a : 2<=a<=99 ->
  ((exists p q r, (((p*q*r=a /\ prime_factor p) /\ prime_factor q) /\ prime_factor r))
   <-> In a products).
Proof.
  intros A. unfold products. split.
  - intros [p [q [r [[[E P] Q] R]]]].
    assert (B: 2<=p /\ 2<=q /\ 2<=r) by (unfold prime_factor in *; tauto).
    destruct B as [Bp [Bq Br]].
    assert (lower: forall x y z:Z, 2<=x -> 2<=y -> 2<=z -> 4*x<=x*y*z).
    { intros x y z X Y Zz. replace (4*x) with ((x*2)*2) by ring.
      apply Z.mul_le_mono_nonneg; nia. }
    pose proof (lower p q r Bp Bq Br).
    pose proof (lower q p r Bq Bp Br).
    pose proof (lower r p q Br Bp Bq).
    replace (q*p*r) with (p*q*r) in * by ring.
    replace (r*p*q) with (p*q*r) in * by ring.
    apply in_flat_map. exists p. split; [apply small_primes; lia || assumption|].
    apply in_flat_map. exists q. split; [apply small_primes; lia || assumption|].
    apply in_map_iff. exists r. split; [assumption|apply small_primes; lia || assumption].
  - intros H. apply in_flat_map in H as [p [P H]].
    apply in_flat_map in H as [q [Q H]]. apply in_map_iff in H as [r [E R]].
    assert (ok: forall v, In v primes -> prime_factor v).
    { intros v V. apply small_primes; [|exact V].
      cbv [primes In] in V; intuition lia. }
    exists p,q,r. repeat split; try assumption; apply ok; assumption.
Qed.

Fixpoint inner (fuel:nat) (v i:Z) : Z*Z :=
  match fuel with
  | O => (v,0)
  | S k => if ((Z.rem v i =? 0) && (i <? v) && (1 <? i))%bool then
      let '(s,c) := inner k (Z.quot v i) i in (s,1+c)
    else (v,0)
  end.
Fixpoint outer (fuel:nat) (v i:Z) : Z :=
  match fuel with
  | O => 0
  | S k => if ((i*i <=? v) && (1 <? i))%bool then
      let '(s,c) := inner 100 v i in c + outer k s (1+i)
    else 0
  end.

Section Equations.
Variables strip count remain : Z -> Z -> Z.
Definition stop v i := ((Z.rem v i <> 0 \/ v<=i) \/ i<=1).
Hypothesis strip_eq : forall v i, (stop v i -> strip v i=v) /\
  (~stop v i -> strip v i=strip (Z.quot v i) i).
Hypothesis count_eq : forall v i, (stop v i -> count v i=0) /\
  (~stop v i -> count v i=1+count (Z.quot v i) i).
Hypothesis remain_eq : forall v i,
  ((v<i*i \/ i<=1) -> remain v i=0) /\
  (~(v<i*i \/ i<=1) -> remain v i=count v i+remain (strip v i) (1+i)).

Lemma inner_correct k : forall v i, 0<=v<Z.of_nat k -> 2<=i ->
    inner k v i=(strip v i,count v i) /\ 0<=strip v i<=v.
Proof.
  induction k as [|k IH]; intros v i B I; [simpl in B; lia|].
  rewrite Nat2Z.inj_succ in B. cbn [inner].
  rewrite (proj2 (Z.ltb_lt 1 i)) by lia. rewrite andb_true_r.
  destruct (Z.rem v i =? 0) eqn:R; destruct (i <? v) eqn:T;
      cbn [andb];
      apply Z.eqb_eq in R || apply Z.eqb_neq in R;
      apply Z.ltb_lt in T || apply Z.ltb_ge in T.
  all: try solve [assert (S:stop v i) by (unfold stop; tauto || lia);
      rewrite (proj1 (strip_eq v i) S), (proj1 (count_eq v i) S); split; [reflexivity|lia]].
  assert (S:~stop v i) by (unfold stop; lia).
  assert (D:0<=Z.quot v i<v).
  { rewrite Z.quot_div_nonneg by lia. split; [apply Z.div_pos; lia|apply Z.div_lt; lia]. }
  destruct (IH (Z.quot v i) i ltac:(lia) I) as [E L].
  rewrite E, (proj2 (strip_eq v i) S), (proj2 (count_eq v i) S).
  split; [reflexivity|lia].
Qed.

Lemma outer_correct k : forall v i, 0<=v<=99 -> 2<=i -> 10<=i+Z.of_nat k ->
  outer k v i=remain v i.
Proof.
  induction k as [|k IH]; intros v i B I K.
  - simpl in K. cbn [outer]. symmetry. apply (proj1 (remain_eq v i)); nia.
  - rewrite Nat2Z.inj_succ in K. cbn [outer].
    rewrite (proj2 (Z.ltb_lt 1 i)) by lia. rewrite andb_true_r.
    destruct (i*i <=? v) eqn:T.
    + apply Z.leb_le in T.
      destruct (inner_correct 100%nat v i ltac:(change (0<=v<100); lia) I) as [E L].
      rewrite E, (proj2 (remain_eq v i)) by lia.
      rewrite IH; lia.
    + apply Z.leb_gt in T. symmetry; apply (proj1 (remain_eq v i)); lia.
Qed.

Lemma bridge a : 2<=a -> a<=99 ->
  ((exists p q r, (((p*q*r=a /\ prime_factor p) /\ prime_factor q) /\ prime_factor r))
     <-> remain a 2=2).
Proof.
  intros A B. rewrite product_spec by lia.
  rewrite <- (outer_correct 9%nat a 2) by (simpl; lia).
  assert (H: forallb (fun a => Bool.eqb
        (existsb (Z.eqb a) products) (outer 9 a 2 =? 2))
        (map Z.of_nat (seq 2 98)) = true) by (vm_compute; reflexivity).
  apply forallb_forall with (x:=a) in H.
  - apply Bool.eqb_prop in H. rewrite <- Z.eqb_eq, <- H, existsb_exists.
    split; [intros V; exists a; split; [assumption|apply Z.eqb_refl]|
        intros [v [V E]]; apply Z.eqb_eq in E; now subst].
  - apply in_map_iff. exists (Z.to_nat a); split; [apply Z2Nat.id; lia|].
    apply in_seq. lia.
Qed.
End Equations.
