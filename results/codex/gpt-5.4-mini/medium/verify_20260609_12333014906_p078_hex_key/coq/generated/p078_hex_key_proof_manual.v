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
From SimpleC.EE.CAV.verify_20260609_12333014906_p078_hex_key Require Import p078_hex_key_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p078_hex_key.
Local Open Scope sac.

Lemma proof_of_p078_hex_key_safety_wit_9 : p078_hex_key_safety_wit_9.
Proof.
  pre_process.
  split_pures.
  prop_apply (store_int_range (&("num_len")) len).
  prop_apply (store_int_range (&("out")) out).
  assert (Hcount_le : count_prime_hex_upto i l <= i).
  { unfold count_prime_hex_upto.
    assert (Hcount_le_len :
              forall xs, count_prime_hex_list xs <= Z.of_nat (Datatypes.length xs)).
    { intro xs.
      induction xs as [|x xs IH]; cbn [count_prime_hex_list].
      - lia.
      - destruct (is_prime_hex x) eqn:Hprime; cbn [count_prime_hex_list].
        + assert (Hlen : Z.of_nat (Datatypes.length (x :: xs)) =
                         Z.succ (Z.of_nat (Datatypes.length xs))).
          { cbn [Datatypes.length].
            rewrite Nat2Z.inj_succ.
            reflexivity.
          }
          rewrite Hlen.
          lia.
        + eapply Z.le_trans.
          * exact IH.
          * assert (Hlen : Z.of_nat (Datatypes.length (x :: xs)) =
                           Z.succ (Z.of_nat (Datatypes.length xs))).
            { cbn [Datatypes.length].
              rewrite Nat2Z.inj_succ.
              reflexivity.
            }
            rewrite Hlen.
            lia.
    }
    assert (HlenNat : (length (firstn (Z.to_nat i) l) <= Z.to_nat i)%nat).
    { rewrite length_firstn.
      lia.
    }
    assert (HlenZ0 : Z.of_nat (length (firstn (Z.to_nat i) l)) <= Z.of_nat (Z.to_nat i)).
    { apply Nat2Z.inj_le.
      exact HlenNat.
    }
    replace (Z.of_nat (Z.to_nat i)) with i in HlenZ0 by lia.
    assert (Hcount : count_prime_hex_list (firstn (Z.to_nat i) l) <=
                     Z.of_nat (length (firstn (Z.to_nat i) l)))
      by apply Hcount_le_len.
    eapply Z.le_trans; [exact Hcount | exact HlenZ0].
  }
  entailer!.
  - subst out.
    eapply Z.le_trans with (m := i + 1).
    + apply Z.add_le_mono_r.
      exact Hcount_le.
    + change (Int.max_signed) with 2147483647 in *.
      lia.
  - entailer!.
    subst out.
    unfold count_prime_hex_upto.
    assert (Hnonneg : 0 <= count_prime_hex_list (firstn (Z.to_nat i) l)).
    { induction (firstn (Z.to_nat i) l) as [|x xs IH]; cbn [count_prime_hex_list].
      - lia.
      - destruct (is_prime_hex x); lia.
    }
    lia.
Qed.

Lemma proof_of_p078_hex_key_safety_wit_11 : p078_hex_key_safety_wit_11.
Proof.
  pre_process.
  split_pures.
  prop_apply (store_int_range (&("num_len")) len).
  prop_apply (store_int_range (&("out")) out).
  assert (Hcount_le : count_prime_hex_upto i l <= i).
  { unfold count_prime_hex_upto.
    assert (Hcount_le_len :
              forall xs, count_prime_hex_list xs <= Z.of_nat (Datatypes.length xs)).
    { intro xs.
      induction xs as [|x xs IH]; cbn [count_prime_hex_list].
      - lia.
      - destruct (is_prime_hex x) eqn:Hprime; cbn [count_prime_hex_list].
        + assert (Hlen : Z.of_nat (Datatypes.length (x :: xs)) =
                         Z.succ (Z.of_nat (Datatypes.length xs))).
          { cbn [Datatypes.length].
            rewrite Nat2Z.inj_succ.
            reflexivity.
          }
          rewrite Hlen.
          lia.
        + eapply Z.le_trans.
          * exact IH.
          * assert (Hlen : Z.of_nat (Datatypes.length (x :: xs)) =
                           Z.succ (Z.of_nat (Datatypes.length xs))).
            { cbn [Datatypes.length].
              rewrite Nat2Z.inj_succ.
              reflexivity.
            }
            rewrite Hlen.
            lia.
    }
    assert (HlenNat : (length (firstn (Z.to_nat i) l) <= Z.to_nat i)%nat).
    { rewrite length_firstn.
      lia.
    }
    assert (HlenZ0 : Z.of_nat (length (firstn (Z.to_nat i) l)) <= Z.of_nat (Z.to_nat i)).
    { apply Nat2Z.inj_le.
      exact HlenNat.
    }
    replace (Z.of_nat (Z.to_nat i)) with i in HlenZ0 by lia.
    assert (Hcount : count_prime_hex_list (firstn (Z.to_nat i) l) <=
                     Z.of_nat (length (firstn (Z.to_nat i) l)))
      by apply Hcount_le_len.
    eapply Z.le_trans; [exact Hcount | exact HlenZ0].
  }
  entailer!.
  - subst out.
    eapply Z.le_trans with (m := i + 1).
    + apply Z.add_le_mono_r.
      exact Hcount_le.
    + change (Int.max_signed) with 2147483647 in *.
      lia.
  - entailer!.
    subst out.
    unfold count_prime_hex_upto.
    assert (Hnonneg : 0 <= count_prime_hex_list (firstn (Z.to_nat i) l)).
    { induction (firstn (Z.to_nat i) l) as [|x xs IH]; cbn [count_prime_hex_list].
      - lia.
      - destruct (is_prime_hex x); lia.
    }
    lia.
Qed.

Lemma proof_of_p078_hex_key_safety_wit_13 : p078_hex_key_safety_wit_13.
Proof.
  pre_process.
  split_pures.
  prop_apply (store_int_range (&("num_len")) len).
  prop_apply (store_int_range (&("out")) out).
  assert (Hcount_le : count_prime_hex_upto i l <= i).
  { unfold count_prime_hex_upto.
    assert (Hcount_le_len :
              forall xs, count_prime_hex_list xs <= Z.of_nat (Datatypes.length xs)).
    { intro xs.
      induction xs as [|x xs IH]; cbn [count_prime_hex_list].
      - lia.
      - destruct (is_prime_hex x) eqn:Hprime; cbn [count_prime_hex_list].
        + assert (Hlen : Z.of_nat (Datatypes.length (x :: xs)) =
                         Z.succ (Z.of_nat (Datatypes.length xs))).
          { cbn [Datatypes.length].
            rewrite Nat2Z.inj_succ.
            reflexivity.
          }
          rewrite Hlen.
          lia.
        + eapply Z.le_trans.
          * exact IH.
          * assert (Hlen : Z.of_nat (Datatypes.length (x :: xs)) =
                           Z.succ (Z.of_nat (Datatypes.length xs))).
            { cbn [Datatypes.length].
              rewrite Nat2Z.inj_succ.
              reflexivity.
            }
            rewrite Hlen.
            lia.
    }
    assert (HlenNat : (length (firstn (Z.to_nat i) l) <= Z.to_nat i)%nat).
    { rewrite length_firstn.
      lia.
    }
    assert (HlenZ0 : Z.of_nat (length (firstn (Z.to_nat i) l)) <= Z.of_nat (Z.to_nat i)).
    { apply Nat2Z.inj_le.
      exact HlenNat.
    }
    replace (Z.of_nat (Z.to_nat i)) with i in HlenZ0 by lia.
    assert (Hcount : count_prime_hex_list (firstn (Z.to_nat i) l) <=
                     Z.of_nat (length (firstn (Z.to_nat i) l)))
      by apply Hcount_le_len.
    eapply Z.le_trans; [exact Hcount | exact HlenZ0].
  }
  entailer!.
  - subst out.
    eapply Z.le_trans with (m := i + 1).
    + apply Z.add_le_mono_r.
      exact Hcount_le.
    + change (Int.max_signed) with 2147483647 in *.
      lia.
  - entailer!.
    subst out.
    unfold count_prime_hex_upto.
    assert (Hnonneg : 0 <= count_prime_hex_list (firstn (Z.to_nat i) l)).
    { induction (firstn (Z.to_nat i) l) as [|x xs IH]; cbn [count_prime_hex_list].
      - lia.
      - destruct (is_prime_hex x); lia.
    }
    lia.
Qed.

Lemma proof_of_p078_hex_key_safety_wit_15 : p078_hex_key_safety_wit_15.
Proof.
  pre_process.
  split_pures.
  prop_apply (store_int_range (&("num_len")) len).
  prop_apply (store_int_range (&("out")) out).
  assert (Hcount_le : count_prime_hex_upto i l <= i).
  { unfold count_prime_hex_upto.
    assert (Hcount_le_len :
              forall xs, count_prime_hex_list xs <= Z.of_nat (Datatypes.length xs)).
    { intro xs.
      induction xs as [|x xs IH]; cbn [count_prime_hex_list].
      - lia.
      - destruct (is_prime_hex x) eqn:Hprime; cbn [count_prime_hex_list].
        + assert (Hlen : Z.of_nat (Datatypes.length (x :: xs)) =
                         Z.succ (Z.of_nat (Datatypes.length xs))).
          { cbn [Datatypes.length].
            rewrite Nat2Z.inj_succ.
            reflexivity.
          }
          rewrite Hlen.
          lia.
        + eapply Z.le_trans.
          * exact IH.
          * assert (Hlen : Z.of_nat (Datatypes.length (x :: xs)) =
                           Z.succ (Z.of_nat (Datatypes.length xs))).
            { cbn [Datatypes.length].
              rewrite Nat2Z.inj_succ.
              reflexivity.
            }
            rewrite Hlen.
            lia.
    }
    assert (HlenNat : (length (firstn (Z.to_nat i) l) <= Z.to_nat i)%nat).
    { rewrite length_firstn.
      lia.
    }
    assert (HlenZ0 : Z.of_nat (length (firstn (Z.to_nat i) l)) <= Z.of_nat (Z.to_nat i)).
    { apply Nat2Z.inj_le.
      exact HlenNat.
    }
    replace (Z.of_nat (Z.to_nat i)) with i in HlenZ0 by lia.
    assert (Hcount : count_prime_hex_list (firstn (Z.to_nat i) l) <=
                     Z.of_nat (length (firstn (Z.to_nat i) l)))
      by apply Hcount_le_len.
    eapply Z.le_trans; [exact Hcount | exact HlenZ0].
  }
  entailer!.
  - subst out.
    eapply Z.le_trans with (m := i + 1).
    + apply Z.add_le_mono_r.
      exact Hcount_le.
    + change (Int.max_signed) with 2147483647 in *.
      lia.
  - entailer!.
    subst out.
    unfold count_prime_hex_upto.
    assert (Hnonneg : 0 <= count_prime_hex_list (firstn (Z.to_nat i) l)).
    { induction (firstn (Z.to_nat i) l) as [|x xs IH]; cbn [count_prime_hex_list].
      - lia.
      - destruct (is_prime_hex x); lia.
    }
    lia.
Qed.

Lemma proof_of_p078_hex_key_safety_wit_17 : p078_hex_key_safety_wit_17.
Proof.
  pre_process.
  split_pures.
  prop_apply (store_int_range (&("num_len")) len).
  prop_apply (store_int_range (&("out")) out).
  assert (Hcount_le : count_prime_hex_upto i l <= i).
  { unfold count_prime_hex_upto.
    assert (Hcount_le_len :
              forall xs, count_prime_hex_list xs <= Z.of_nat (Datatypes.length xs)).
    { intro xs.
      induction xs as [|x xs IH]; cbn [count_prime_hex_list].
      - lia.
      - destruct (is_prime_hex x) eqn:Hprime; cbn [count_prime_hex_list].
        + assert (Hlen : Z.of_nat (Datatypes.length (x :: xs)) =
                         Z.succ (Z.of_nat (Datatypes.length xs))).
          { cbn [Datatypes.length].
            rewrite Nat2Z.inj_succ.
            reflexivity.
          }
          rewrite Hlen.
          lia.
        + eapply Z.le_trans.
          * exact IH.
          * assert (Hlen : Z.of_nat (Datatypes.length (x :: xs)) =
                           Z.succ (Z.of_nat (Datatypes.length xs))).
            { cbn [Datatypes.length].
              rewrite Nat2Z.inj_succ.
              reflexivity.
            }
            rewrite Hlen.
            lia.
    }
    assert (HlenNat : (length (firstn (Z.to_nat i) l) <= Z.to_nat i)%nat).
    { rewrite length_firstn.
      lia.
    }
    assert (HlenZ0 : Z.of_nat (length (firstn (Z.to_nat i) l)) <= Z.of_nat (Z.to_nat i)).
    { apply Nat2Z.inj_le.
      exact HlenNat.
    }
    replace (Z.of_nat (Z.to_nat i)) with i in HlenZ0 by lia.
    assert (Hcount : count_prime_hex_list (firstn (Z.to_nat i) l) <=
                     Z.of_nat (length (firstn (Z.to_nat i) l)))
      by apply Hcount_le_len.
    eapply Z.le_trans; [exact Hcount | exact HlenZ0].
  }
  entailer!.
  - subst out.
    eapply Z.le_trans with (m := i + 1).
    + apply Z.add_le_mono_r.
      exact Hcount_le.
    + change (Int.max_signed) with 2147483647 in *.
      lia.
  - entailer!.
    subst out.
    unfold count_prime_hex_upto.
    assert (Hnonneg : 0 <= count_prime_hex_list (firstn (Z.to_nat i) l)).
    { induction (firstn (Z.to_nat i) l) as [|x xs IH]; cbn [count_prime_hex_list].
      - lia.
      - destruct (is_prime_hex x); lia.
    }
    lia.
Qed.

Lemma proof_of_p078_hex_key_safety_wit_19 : p078_hex_key_safety_wit_19.
Proof.
  pre_process.
  split_pures.
  prop_apply (store_int_range (&("num_len")) len).
  prop_apply (store_int_range (&("out")) out).
  assert (Hcount_le : count_prime_hex_upto i l <= i).
  { unfold count_prime_hex_upto.
    assert (Hcount_le_len :
              forall xs, count_prime_hex_list xs <= Z.of_nat (Datatypes.length xs)).
    { intro xs.
      induction xs as [|x xs IH]; cbn [count_prime_hex_list].
      - lia.
      - destruct (is_prime_hex x) eqn:Hprime; cbn [count_prime_hex_list].
        + assert (Hlen : Z.of_nat (Datatypes.length (x :: xs)) =
                         Z.succ (Z.of_nat (Datatypes.length xs))).
          { cbn [Datatypes.length].
            rewrite Nat2Z.inj_succ.
            reflexivity.
          }
          rewrite Hlen.
          lia.
        + eapply Z.le_trans.
          * exact IH.
          * assert (Hlen : Z.of_nat (Datatypes.length (x :: xs)) =
                           Z.succ (Z.of_nat (Datatypes.length xs))).
            { cbn [Datatypes.length].
              rewrite Nat2Z.inj_succ.
              reflexivity.
            }
            rewrite Hlen.
            lia.
    }
    assert (HlenNat : (length (firstn (Z.to_nat i) l) <= Z.to_nat i)%nat).
    { rewrite length_firstn.
      lia.
    }
    assert (HlenZ0 : Z.of_nat (length (firstn (Z.to_nat i) l)) <= Z.of_nat (Z.to_nat i)).
    { apply Nat2Z.inj_le.
      exact HlenNat.
    }
    replace (Z.of_nat (Z.to_nat i)) with i in HlenZ0 by lia.
    assert (Hcount : count_prime_hex_list (firstn (Z.to_nat i) l) <=
                     Z.of_nat (length (firstn (Z.to_nat i) l)))
      by apply Hcount_le_len.
    eapply Z.le_trans; [exact Hcount | exact HlenZ0].
  }
  entailer!.
  - subst out.
    eapply Z.le_trans with (m := i + 1).
    + apply Z.add_le_mono_r.
      exact Hcount_le.
    + change (Int.max_signed) with 2147483647 in *.
      lia.
  - entailer!.
    subst out.
    unfold count_prime_hex_upto.
    assert (Hnonneg : 0 <= count_prime_hex_list (firstn (Z.to_nat i) l)).
    { induction (firstn (Z.to_nat i) l) as [|x xs IH]; cbn [count_prime_hex_list].
      - lia.
      - destruct (is_prime_hex x); lia.
    }
    lia.
Qed.
