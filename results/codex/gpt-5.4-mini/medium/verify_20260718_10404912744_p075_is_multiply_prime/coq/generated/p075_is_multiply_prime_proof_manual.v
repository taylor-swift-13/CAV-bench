Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
Require Import Coq.ZArith.Znumtheory.
Require Import Coq.ZArith.Zquot.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260718_10404912744_p075_is_multiply_prime Require Import p075_is_multiply_prime_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p075_is_multiply_prime.
Local Open Scope sac.

Lemma proof_of_is_multiply_prime_safety_wit_1 : is_multiply_prime_safety_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_is_multiply_prime_safety_wit_2 : is_multiply_prime_safety_wit_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_is_multiply_prime_safety_wit_4 : is_multiply_prime_safety_wit_4.
Proof.
  pre_process.
Qed.

Lemma proof_of_is_multiply_prime_safety_wit_5 : is_multiply_prime_safety_wit_5.
Proof.
  pre_process.
Qed.

Lemma proof_of_is_multiply_prime_safety_wit_6 : is_multiply_prime_safety_wit_6.
Proof.
  pre_process.
Qed.

Lemma proof_of_is_multiply_prime_safety_wit_8 : is_multiply_prime_safety_wit_8.
Proof.
  pre_process.
Qed.

Lemma proof_of_is_multiply_prime_safety_wit_11 : is_multiply_prime_safety_wit_11.
Proof.
  pre_process.
Qed.

Lemma proof_of_is_multiply_prime_safety_wit_12 : is_multiply_prime_safety_wit_12.
Proof.
  pre_process.
Qed.

Lemma proof_of_is_multiply_prime_safety_wit_13 : is_multiply_prime_safety_wit_13.
Proof.
  pre_process.
Qed.

Lemma proof_of_is_multiply_prime_entail_wit_2 : is_multiply_prime_entail_wit_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_is_multiply_prime_entail_wit_3 : is_multiply_prime_entail_wit_3.
Proof.
  pre_process.
Qed.

Lemma proof_of_is_multiply_prime_entail_wit_1 : is_multiply_prime_entail_wit_1.
Proof.
  left.
  pre_process.
  entailer!.
  unfold mp_outer_inv.
  split.
  - lia.
  - exists (@nil Z).
    split.
    + constructor.
    + split.
      * reflexivity.
      * split.
        { cbv [list_prod]. rewrite Z.mul_1_l. reflexivity. }
        { intros k Hk. lia. }
Qed.

Lemma proof_of_is_multiply_prime_entail_wit_4_1 : is_multiply_prime_entail_wit_4_1.
Proof.
  left.
  pre_process.
  entailer!.
  unfold mp_outer_inv in *.
  destruct PreH6 as [Ha [l [Hlprime [Hlen [Heq Hrest]]]]].
  split; [lia|].
  exists l.
  repeat split; try assumption.
  intros k Hk.
  destruct (Z_lt_ge_dec k i) as [Hki|Hki].
  - apply Hrest.
    lia.
  - assert (k = i) by lia.
    subst.
    left.
    exact PreH1.
Qed.

Lemma proof_of_is_multiply_prime_entail_wit_4_2 : is_multiply_prime_entail_wit_4_2.
Proof.
  left.
  pre_process.
  entailer!.
  unfold mp_outer_inv in *.
  destruct PreH7 as [Ha [l [Hlprime [Hlen [Heq Hrest]]]]].
  split; [lia|].
  exists l.
  repeat split; try assumption.
  intros k Hk.
  destruct (Z_lt_ge_dec k i) as [Hki|Hki].
  - apply Hrest.
    lia.
  - assert (k = i) by lia.
    subst.
    right.
    exact PreH1.
Qed.

Lemma proof_of_is_multiply_prime_entail_wit_5 : is_multiply_prime_entail_wit_5.
Proof.
  left.
  pre_process.
  entailer!.
  unfold mp_outer_inv in *.
  destruct PreH5 as [Ha [l [Hlprime [Hlen [Heq Hrest]]]]].
  assert (Hi0 : i <> 0) by lia.
  assert (Hqeq : a = i * (a ÷ i)).
  { apply (proj2 (Z.quot_exact a i Hi0)).
    exact PreH6.
  }
  assert (Hprime_i : prime i).
  { apply prime_alt.
    split.
    - lia.
    - intros n Hn Hdivi.
      assert (Hdiva : (n | a)).
      { assert (Hi_div_a : (i | a)).
        { exists (a ÷ i).
          rewrite Z.mul_comm.
          exact Hqeq.
        }
        eapply Z.divide_trans; [exact Hdivi | exact Hi_div_a].
      }
      assert (Hn2 : 2 <= n < i) by lia.
      specialize (Hrest n Hn2).
      destruct Hrest as [Hnz | Hle].
      + apply Hnz.
        destruct Hdiva as [t Ht].
        assert (Hn0 : n <> 0) by lia.
        assert (Haeq0 : a = n * t).
        { rewrite Z.mul_comm in Ht.
          exact Ht.
        }
        pose proof (Z.quot_unique_exact a n t Hn0 Haeq0) as Htq.
        assert (Haeq : a = n * (a ÷ n)).
        { rewrite Htq in Ht.
          rewrite Z.mul_comm in Ht.
          exact Ht.
        }
        assert (Ha_rem : Z.rem a n = 0).
        { apply (proj1 (Z.quot_exact a n Hn0)).
          exact Haeq.
        }
        exact Ha_rem.
      + lia.
  }
  split.
  - assert (Hqpos : 0 <= a ÷ i) by (apply Z.quot_pos; lia).
    assert (Hqgt1 : 1 < a ÷ i) by nia.
    lia.
  - exists (i :: l).
    split.
    + constructor; [exact Hprime_i|exact Hlprime].
    + split.
      * simpl. lia.
      * split.
        { simpl.
          set (q := a ÷ i).
          rewrite Heq.
          replace a with (i * q) by (unfold q; symmetry; exact Hqeq).
          rewrite Z.mul_assoc.
          rewrite (Z.mul_comm (list_prod l) i).
          reflexivity.
        }
        { intros k Hk.
          destruct (Z.eq_dec (Z.rem (a ÷ i) k) 0) as [Hqrem|Hqrem].
          - left.
            intro Hqrem_false.
            assert (Hqeqk : a ÷ i = k * ((a ÷ i) ÷ k)).
            { assert (Hk0 : k <> 0) by lia.
              apply (proj2 (Z.quot_exact (a ÷ i) k Hk0)).
              exact Hqrem_false.
            }
            assert (Ha_k : a = k * (i * ((a ÷ i) ÷ k))).
            { rewrite Hqeq, Hqeqk.
              rewrite Z.mul_assoc.
              rewrite (Z.mul_comm i k).
              rewrite <- Z.mul_assoc.
              reflexivity.
            }
            assert (Ha_rem : Z.rem a k = 0).
            { assert (Hk0 : k <> 0) by lia.
              apply (proj1 (Z.quot_exact a k Hk0)).
              exact Ha_k.
            }
            destruct (Hrest k Hk) as [Hnz | Hle].
            * exfalso. apply Hnz. exact Ha_rem.
            * lia.
          - left. exact Hqrem.
        }
Qed.

Lemma proof_of_is_multiply_prime_return_wit_1 : is_multiply_prime_return_wit_1.
Proof.
  pre_process.
  entailer!.
  unfold problem_75_spec_z.
  split.
  - intros Hfalse.
    contradiction.
  - intros [p1 [p2 [p3 [Hp1 [Hp2 [Hp3 Hp]]]]]].
    unfold mp_outer_inv in H7.
    destruct H7 as [Ha [l [Hlprime [Hlen [Heq Hrest]]]]].
    assert (Hprime_a : prime a).
    {
      apply prime_alt.
      split.
      - lia.
      - intros n Hn Hdivn.
        destruct Hdivn as [q Hq].
        destruct (Z_lt_ge_dec n i) as [Hni|Hni].
        + specialize (Hrest n).
          assert (Hrem : a mod n = 0).
          { apply (proj2 (Zmod_divides a n)); try lia.
            exists q.
            exact Hq.
          }
          destruct Hrest as [Hnz | Hle].
          * exfalso.
            apply Hnz.
            exact Hrem.
          * lia.
        + assert (q < i).
          {
            apply (Zmult_lt_reg_r _ _ n); try lia.
            rewrite Hq.
            assert (a < i * n) by lia.
            lia.
          }
          assert (q >= 2).
          { nia. }
          specialize (Hrest q).
          assert (Hrem : a mod q = 0).
          { apply (proj2 (Zmod_divides a q)); try lia.
            exists n.
            rewrite Hq.
            rewrite Z.mul_comm.
            reflexivity.
          }
          destruct Hrest as [Hnz | Hle].
          * exfalso.
            apply Hnz.
            exact Hrem.
          * lia.
    }
    assert (Hlen3 :
      forall l0 p q r,
        Forall prime l0 ->
        prime p -> prime q -> prime r ->
        list_prod l0 = p * q * r ->
        length l0 = 3).
    {
      induction l0 as [|x xs IHxs].
      - intros p q r HForall Hp Hq Hr Hprod.
        simpl in Hprod.
        pose proof (prime_ge_2 p Hp).
        pose proof (prime_ge_2 q Hq).
        pose proof (prime_ge_2 r Hr).
        nia.
      - intros p q r HForall Hp Hq Hr Hprod.
        inversion HForall as [|? ? Hx Hxs]; subst.
        simpl in Hprod.
        assert (Hxdiv : x | p * q * r).
        { exists (list_prod xs).
          exact Hprod.
        }
        assert (Hxdivp : x | p \/ x | (q * r)).
        { apply prime_mult in Hxdiv; auto. }
        destruct Hxdivp as [Hxdivp | Hxdivqr].
        + assert (Hx_eq_p : x = p).
          { apply prime_div_prime with (q := p); auto. }
          subst x.
          assert (Hxsprod : list_prod xs = q * r).
          { apply (mul_reg_l (list_prod xs) (q * r) p); try lia.
            exact Hprod.
          }
          specialize (IHxs q r q).
          assert (Hlenxs : length xs = 2).
          { apply IHxs; auto.
            - exact Hxs.
            - exact Hq.
            - exact Hr.
            - exact Hxsprod.
          }
          simpl.
          lia.
        + assert (Hxdivq : x | q \/ x | r).
          { apply prime_mult in Hxdivqr; auto. }
          destruct Hxdivq as [Hxdivq | Hxdivr].
          * assert (Hx_eq_q : x = q).
            { apply prime_div_prime with (q := q); auto. }
            subst x.
            assert (Hxsprod : list_prod xs = p * r).
            { apply (mul_reg_l (list_prod xs) (p * r) q); try lia.
              exact Hprod.
            }
            specialize (IHxs p r p).
            assert (Hlenxs : length xs = 2).
            { apply IHxs; auto.
              - exact Hxs.
              - exact Hp.
              - exact Hr.
              - exact Hxsprod.
            }
            simpl.
            lia.
          * assert (Hx_eq_r : x = r).
            { apply prime_div_prime with (q := r); auto. }
            subst x.
            assert (Hxsprod : list_prod xs = p * q).
            { apply (mul_reg_l (list_prod xs) (p * q) r); try lia.
              exact Hprod.
            }
            specialize (IHxs p q p).
            assert (Hlenxs : length xs = 2).
            { apply IHxs; auto.
              - exact Hxs.
              - exact Hp.
              - exact Hq.
              - exact Hxsprod.
            }
            simpl.
            lia.
    }
    assert (Hprod3 : list_prod (l ++ [a]) = p1 * p2 * p3).
    {
      rewrite Heq.
      clear Hp Hp1 Hp2 Hp3 p1 p2 p3 Hfalse.
      induction l as [|x xs IH].
      - simpl.
        rewrite Z.mul_1_l.
        exact Hp.
      - simpl.
        rewrite IH.
        rewrite <- Z.mul_assoc.
        reflexivity.
    }
    assert (Hforall_la : Forall prime (l ++ [a])).
    {
      apply Forall_app.
      split; [exact Hlprime|constructor; [exact Hprime_a|constructor]].
    }
    assert (Hlen_la : length (l ++ [a]) = 3).
    {
      apply Hlen3 with (p := p1) (q := p2) (r := p3); auto.
    }
    rewrite app_length in Hlen_la.
    simpl in Hlen_la.
    lia.
Qed.

Lemma proof_of_is_multiply_prime_return_wit_2 : is_multiply_prime_return_wit_2.
Proof.
  pre_process.
  entailer!.
  unfold problem_75_spec_z.
  split.
  - intros _. 
    unfold mp_outer_inv in H7.
    destruct H7 as [Ha [l [Hlprime [Hlen [Heq Hrest]]]]].
    assert (Hprime_a : prime a).
    {
      apply prime_alt.
      split.
      - lia.
      - intros n Hn Hdivn.
        destruct Hdivn as [q Hq].
        destruct (Z_lt_ge_dec n i) as [Hni|Hni].
        + specialize (Hrest n).
          assert (Hrem : a mod n = 0).
          { apply (proj2 (Zmod_divides a n)); try lia.
            exists q.
            exact Hq.
          }
          destruct Hrest as [Hnz | Hle].
          * exfalso.
            apply Hnz.
            exact Hrem.
          * lia.
        + assert (q < i).
          {
            apply (Zmult_lt_reg_r _ _ n); try lia.
            rewrite Hq.
            assert (a < i * n) by lia.
            lia.
          }
          assert (q >= 2).
          { nia. }
          specialize (Hrest q).
          assert (Hrem : a mod q = 0).
          { apply (proj2 (Zmod_divides a q)); try lia.
            exists n.
            rewrite Hq.
            rewrite Z.mul_comm.
            reflexivity.
          }
          destruct Hrest as [Hnz | Hle].
          * exfalso.
            apply Hnz.
            exact Hrem.
          * lia.
    }
    destruct l as [|x xs].
    + simpl in Hlen. lia.
    + destruct xs as [|y ys].
      * simpl in Hlen. lia.
      * simpl in Hlen.
        exists x, y, a.
        repeat split; try assumption.
        -- apply Hlprime.
        -- constructor; [apply Hlprime|constructor; [apply Hlprime|constructor; exact Hprime_a]].
        -- simpl.
           rewrite Heq.
           reflexivity.
  - intros _. lia.
Qed.
