Require Import Coq.ZArith.ZArith.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import p024_largest_divisor.

Local Open Scope Z_scope.

Definition problem_24_pre_z (input : Z) : Prop :=
  0 <= input /\ problem_24_pre (Z.to_nat input).

Definition problem_24_spec_z (input output : Z) : Prop :=
  input mod output = 0 /\
  output < input /\
  (forall i : Z, 0 < i /\ i < input -> input mod i = 0 -> i <= output).

Lemma quotient_divisor_lt_input :
  forall n d,
    2 <= n ->
    2 <= d ->
    d < n ->
    Z.rem n d = 0 ->
    2 <= n / d < n.
Proof.
  intros n d Hn Hd Hlt Hmod.
  assert (Hd1 : 1 < d) by lia.
  split.
  - assert (Hdiv : (d | n)) by (apply Z.rem_divide; lia).
    pose proof (Znumtheory.Zdivide_Zdiv_lt_pos d n Hd1 ltac:(lia) Hdiv) as [Hqpos Hqlt].
    assert (Heq : n = d * (n / d)).
    { apply Znumtheory.Zdivide_Zdiv_eq; [lia | exact Hdiv]. }
    assert (n / d <> 1) by (intro Hq1; rewrite Hq1 in Heq; lia).
    lia.
  - assert (Hdiv : (d | n)) by (apply Z.rem_divide; lia).
    pose proof (Znumtheory.Zdivide_Zdiv_lt_pos d n Hd1 ltac:(lia) Hdiv) as [Hqpos Hqlt].
    lia.
Qed.

Lemma no_small_divisor_implies_spec_1 :
  forall n i,
    i * i > n ->
    2 <= i ->
    (forall k : Z, 2 <= k /\ k < i -> Z.rem n k <> 0) ->
    2 <= n ->
    problem_24_spec_z n 1.
Proof.
  intros n i Hsq Hi Hnodiv Hn.
  unfold problem_24_spec_z.
  split.
  - apply Z.mod_1_r.
  - split; [lia|].
    intros d [Hdpos Hdlt] Hdiv.
    destruct (Z_le_gt_dec d 1) as [Hdle | Hdgt]; [lia|].
    assert (Hd2 : 2 <= d) by lia.
    destruct (Z_lt_ge_dec d i) as [Hdi | Hge].
    + exfalso.
      pose proof (Hnodiv d) as Hbad.
      assert ((2 <= d /\ d < i)%Z) by lia.
      specialize (Hbad H).
      assert (Z.rem n d = 0) by (apply Z.rem_mod_eq_0; lia).
      contradiction.
    + assert (Hqrange : 2 <= n / d < n).
      { apply quotient_divisor_lt_input.
        - exact Hn.
        - exact Hd2.
        - exact Hdlt.
        - apply Z.rem_mod_eq_0; lia. }
      destruct Hqrange as [Hq2 _].
      assert (Hqdiv : Z.rem n (n / d) = 0).
      { assert (Hdiv0 : (d | n)) by (apply Z.mod_divide; lia).
        pose proof (Znumtheory.Zdivide_Zdiv_eq d n ltac:(lia) Hdiv0) as Hdiv_exact.
        apply Z.rem_divide; try lia.
        unfold Z.divide.
        exists d.
        replace (n / d * d) with (d * (n / d)) by ring.
        exact Hdiv_exact. }
      assert (Hq_lt_i : n / d < i).
      { apply Z.div_lt_upper_bound; nia. }
      exfalso.
      pose proof (Hnodiv (n / d)) as Hbad.
      assert ((2 <= n / d /\ n / d < i)%Z) by lia.
      specialize (Hbad H).
      contradiction.
Qed.

Lemma smallest_factor_implies_largest_divisor_spec :
  forall n i,
    Z.rem n i = 0 ->
    i * i <= n ->
    2 <= i ->
    (forall k : Z, 2 <= k /\ k < i -> Z.rem n k <> 0) ->
    2 <= n ->
    problem_24_spec_z n (n ÷ i).
Proof.
  intros n i Hmod Hsq Hi Hnodiv Hn.
  assert (Hdiv : (i | n)) by (apply Z.rem_divide; lia).
  assert (Hquot_eq : n ÷ i = n / i).
  { apply Z.quot_div_exact; [lia | exact Hdiv]. }
  unfold problem_24_spec_z.
  rewrite Hquot_eq.
  split.
  - pose proof (Znumtheory.Zdivide_Zdiv_eq i n ltac:(lia) Hdiv) as Hdiv_exact.
    apply Z.mod_divide; try lia.
    unfold Z.divide.
    exists i.
    replace (n / i * i) with (i * (n / i)) by ring.
    exact Hdiv_exact.
  - split.
    + apply Z.div_lt_upper_bound; nia.
    + intros d [Hdpos Hdlt] Hdmod.
      assert (Hout_ge_2 : 2 <= n / i).
      { apply Z.div_le_lower_bound; nia. }
      destruct (Z_le_gt_dec d 1) as [Hdle | Hdgt]; [lia|].
      assert (Hd2 : 2 <= d) by lia.
      assert (Hmrange : 2 <= n / d < n).
      { assert (Hremd : Z.rem n d = 0) by (apply Z.rem_mod_eq_0; lia).
        apply quotient_divisor_lt_input; [exact Hn | exact Hd2 | exact Hdlt | exact Hremd]. }
      destruct Hmrange as [Hm2 _].
      assert (Hi_le_m : i <= n / d).
      { destruct (Z_lt_ge_dec (n / d) i) as [Hltm | Hgem]; [|lia].
        exfalso.
        assert (Hmqdiv : Z.rem n (n / d) = 0).
        { assert (Hdiv0 : (d | n)) by (apply Z.mod_divide; lia).
          pose proof (Znumtheory.Zdivide_Zdiv_eq d n ltac:(lia) Hdiv0) as Hdiv_exact.
          apply Z.rem_divide; try lia.
          unfold Z.divide.
          exists d.
          replace (n / d * d) with (d * (n / d)) by ring.
          exact Hdiv_exact. }
        pose proof (Hnodiv (n / d)) as Hbad.
        assert ((2 <= n / d /\ n / d < i)%Z) by lia.
        specialize (Hbad H).
        contradiction. }
      assert (Hdiv0 : (d | n)) by (apply Z.mod_divide; lia).
      pose proof (Znumtheory.Zdivide_Zdiv_eq d n ltac:(lia) Hdiv0) as Hdiv_exact.
      apply Z.div_le_lower_bound; try lia.
      rewrite Hdiv_exact.
      nia.
Qed.
