/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

@[expose] public section

notation g " ≪ " f => Asymptotics.IsBigO Filter.atTop (g : ℕ → ℝ) (f : ℕ → ℝ)

namespace Erdos884

/--
The sum $\sum_{1 \le i < j \le \tau(n)} \frac{1}{d_j - d_i}$ over all pairs of
divisors $d_i < d_j$ of $n$.
-/
noncomputable abbrev sumDivisorInvPairwiseDifference (n : ℕ) : ℝ :=
    ∑ j : Fin n.divisors.card, ∑ i : Fin  j,
    (1 : ℚ) / (Nat.nth (· ∣ n) j - Nat.nth (· ∣ n) i )

/--
The sum $\sum_{1 \le i < \tau(n)} \frac{1}{d_{i + 1} - d_i}$ over consecutive
divisors of $n$.
-/
noncomputable abbrev sumDivisorInvConsecutiveDifference (n : ℕ) : ℝ :=
    ∑ i : Fin (n.divisors.card - 1),
    (1 : ℚ) / (Nat.nth (· ∣ n) (i + 1) - Nat.nth (· ∣ n) i)

/--
For a natural number n, let $1 = d_1 < \dotsc < d_{\tau(n)} = n$ denote the divisors of $n$
in increasing order.
Does it hold that
$\sum_{1 \le i < j \le \tau(n)} \frac{1}{d_j - d_i} \ll 1 + \sum_{1 \le i < \tau(n)}
 \frac{1}{d_{i + 1} - d_i}$
for $n \to \infty$?
-/
def Erdos884Prop : Prop :=
    sumDivisorInvPairwiseDifference ≪ 1 + sumDivisorInvConsecutiveDifference

namespace TaoProof

open Finset

/-! ### 1. Admissibility of the factorial arithmetic progression -/

private lemma two_pow_le_factorial {k : ℕ} (hk : 4 ≤ k) : 2 ^ k ≤ k.factorial := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [pow_succ', Nat.factorial_succ]
    exact Nat.mul_le_mul (by omega) ih

/-- The `k`-tuple `H_k = { (j + 1) * k! | j : Fin k }` is admissible. -/
private lemma admissible_factorial_ap (k : ℕ) :
    ∀ p : ℕ, p.Prime →
      ∃ a : ℤ, ∀ h ∈ (univ : Finset (Fin k)).image (fun j => (((j.1 + 1) * k.factorial : ℕ) : ℤ)),
        ¬ (p : ℤ) ∣ a + h := by
  intro p hp
  by_cases hpk : p ≤ k
  · refine ⟨1, fun h hh => ?_⟩
    rw [mem_image] at hh
    rcases hh with ⟨j, _, rfl⟩
    have hpdvd : p ∣ (j.1 + 1) * k.factorial := dvd_mul_of_dvd_right (Nat.dvd_factorial hp.pos hpk) _
    have hpdvdZ : (p : ℤ) ∣ (((j.1 + 1) * k.factorial : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hpdvd
    intro hdvd
    have h1 : (p : ℤ) ∣ 1 := by
      have := dvd_sub hdvd hpdvdZ
      simpa using this
    have hp1 : p ∣ 1 := Int.natCast_dvd_natCast.mp h1
    exact hp.not_dvd_one hp1
  · push Not at hpk
    have : NeZero p := ⟨hp.ne_zero⟩
    let bad : Finset (ZMod p) :=
      (univ : Finset (Fin k)).image (fun j => -(((j.1 + 1) * k.factorial : ℕ) : ZMod p))
    have hcard_bad : bad.card < Fintype.card (ZMod p) := by
      rw [ZMod.card p]
      calc bad.card ≤ (univ : Finset (Fin k)).card := card_image_le
        _ = k := by simp
        _ < p := hpk
    have hne : (univ \ bad).Nonempty := by
      rw [← card_pos, card_sdiff_of_subset (subset_univ _), card_univ]
      omega
    rcases hne with ⟨r, hr⟩
    rw [mem_sdiff] at hr
    refine ⟨(r.val : ℤ), fun h hh => ?_⟩
    rw [mem_image] at hh
    rcases hh with ⟨j, _, rfl⟩
    intro hdvd
    have hzero : ((r.val : ℤ) + (((j.1 + 1) * k.factorial : ℕ) : ℤ) : ZMod p) = 0 := by
      rw [← Int.cast_add, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact hdvd
    have hrval : ((r.val : ℤ) : ZMod p) = r := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [hrval, Int.cast_natCast] at hzero
    have hreq : r = -(((j.1 + 1) * k.factorial : ℕ) : ZMod p) := eq_neg_of_add_eq_zero_left hzero
    exact hr.2 (mem_image.mpr ⟨j, mem_univ j, hreq.symm⟩)

/-! ### 2. Expansion and modular arithmetic for products `∏ (m + (j+1)D)` -/

/-- `∏ j ∈ I, (m + (j + 1) * D) ≡ m^|I| + (∑ j ∈ I, (j + 1)) * D * m^(|I| - 1) (mod D^2)`
whenever `|I| ≥ 1`. -/
private lemma prod_add_mul_mod_sq {k : ℕ} (I : Finset (Fin k)) (m D : ℕ) (hI : I.Nonempty) :
    ((∏ j ∈ I, (m + (j.1 + 1) * D) : ℕ) : ℤ) ≡
      ((m ^ I.card + (∑ j ∈ I, (j.1 + 1)) * D * m ^ (I.card - 1) : ℕ) : ℤ)
        [ZMOD ((D ^ 2 : ℕ) : ℤ)] := by
  induction I using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hI).elim
  | insert a s ha ih =>
    by_cases hs : s.Nonempty
    · have ihs := ih hs
      rw [prod_insert ha, card_insert_of_notMem ha, sum_insert ha]
      have hsc : 1 ≤ s.card := Finset.card_pos.mpr hs
      have hmul := ihs.mul_left (((m + (a.1 + 1) * D : ℕ) : ℤ))
      refine hmul.trans ?_
      rw [Int.modEq_iff_dvd]
      have hsub :
          ((m ^ (s.card + 1) + (a.1 + 1 + ∑ x ∈ s, (x.1 + 1)) * D * m ^ (s.card + 1 - 1) : ℕ) : ℤ) -
          ((m + (a.1 + 1) * D : ℕ) : ℤ) *
            ((m ^ s.card + (∑ x ∈ s, (x.1 + 1)) * D * m ^ (s.card - 1) : ℕ) : ℤ) =
          -((D ^ 2 : ℕ) : ℤ) * (((a.1 + 1) * (∑ x ∈ s, (x.1 + 1)) * m ^ (s.card - 1) : ℕ) : ℤ) := by
        have hpow : m ^ s.card = m * m ^ (s.card - 1) := by
          conv_lhs => rw [show s.card = (s.card - 1) + 1 by omega, pow_succ']
        have hsub1 : s.card + 1 - 1 = s.card := by omega
        rw [hsub1, pow_succ', hpow]
        push_cast
        ring
      rw [hsub]
      exact dvd_mul_of_dvd_left (dvd_neg.mpr dvd_rfl) _
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      simp

/-- Cleaner bound with `3 ^ s`: `(m + c)^s ≤ m^s + 3^s * c^s * m^(s - 1)` for `s ≥ 1, m ≥ 1, c ≥ 1`. -/
private lemma add_pow_le_main_plus_err3 {m c s : ℕ} (hm : 1 ≤ m) (hc : 1 ≤ c) (hs : 1 ≤ s) :
    (m + c) ^ s ≤ m ^ s + 3 ^ s * c ^ s * m ^ (s - 1) := by
  induction s, hs using Nat.le_induction with
  | base =>
    simp only [pow_one, Nat.sub_self, pow_zero, mul_one]
    omega
  | succ t ht ih =>
    have hsub : t + 1 - 1 = t := by omega
    rw [hsub, pow_succ, pow_succ (a := m)]
    have h1 : (m + c) ^ t * (m + c) ≤ (m ^ t + 3 ^ t * c ^ t * m ^ (t - 1)) * (m + c) :=
      Nat.mul_le_mul_right (m + c) ih
    have hmt : m ^ (t - 1) * m = m ^ t := by
      conv_rhs => rw [show t = (t - 1) + 1 by omega, pow_succ]
    have hct : c ^ t ≤ c ^ (t + 1) := Nat.pow_le_pow_right hc (by omega)
    have hmt2 : m ^ (t - 1) ≤ m ^ t := Nat.pow_le_pow_right hm (by omega)
    have h2 : (m ^ t + 3 ^ t * c ^ t * m ^ (t - 1)) * (m + c) =
        m ^ t * m + m ^ t * c + 3 ^ t * c ^ t * (m ^ (t - 1) * m) +
          3 ^ t * (c ^ t * c) * m ^ (t - 1) := by ring
    rw [h2, hmt, ← pow_succ c t] at h1
    have h3 : m ^ t * c ≤ c ^ (t + 1) * m ^ t := by
      have : c ≤ c ^ (t + 1) := by
        calc c = c ^ 1 := (pow_one c).symm
          _ ≤ c ^ (t + 1) := Nat.pow_le_pow_right hc (by omega)
      rw [mul_comm]
      exact Nat.mul_le_mul_right _ this
    have h4 : 3 ^ t * c ^ t * m ^ t ≤ 3 ^ t * c ^ (t + 1) * m ^ t :=
      Nat.mul_le_mul_right (m ^ t) (Nat.mul_le_mul_left (3 ^ t) hct)
    have h5 : 3 ^ t * c ^ (t + 1) * m ^ (t - 1) ≤ 3 ^ t * c ^ (t + 1) * m ^ t :=
      Nat.mul_le_mul_left _ hmt2
    have h3t1 : c ^ (t + 1) * m ^ t ≤ 3 ^ t * c ^ (t + 1) * m ^ t := by
      have := Nat.one_le_pow t 3 (by omega)
      calc c ^ (t + 1) * m ^ t = 1 * (c ^ (t + 1) * m ^ t) := (one_mul _).symm
        _ ≤ 3 ^ t * (c ^ (t + 1) * m ^ t) := Nat.mul_le_mul_right _ this
        _ = 3 ^ t * c ^ (t + 1) * m ^ t := by ring
    have hpow3 : 3 ^ (t + 1) * c ^ (t + 1) * m ^ t =
        3 ^ t * c ^ (t + 1) * m ^ t + 3 ^ t * c ^ (t + 1) * m ^ t + 3 ^ t * c ^ (t + 1) * m ^ t := by
      rw [pow_succ]; ring
    rw [hpow3]
    omega

/-- Two-term expansion bounds for `∏ j ∈ I, (m + (j + 1) * D)` when `|I| ≥ 2`. -/
private lemma prod_two_term_bounds {k : ℕ} (I : Finset (Fin k)) (m D : ℕ)
    (hm : 1 ≤ m) (hD : 1 ≤ D) (hk : 1 ≤ k) (hI : 2 ≤ I.card) :
    m ^ I.card + (∑ j ∈ I, (j.1 + 1)) * D * m ^ (I.card - 1) ≤
      ∏ j ∈ I, (m + (j.1 + 1) * D) ∧
    ∏ j ∈ I, (m + (j.1 + 1) * D) ≤
      m ^ I.card + (∑ j ∈ I, (j.1 + 1)) * D * m ^ (I.card - 1) +
        3 ^ I.card * (k * D) ^ I.card * m ^ (I.card - 2) := by
  induction I using Finset.induction_on with
  | empty => simp at hI
  | insert a s ha ih =>
    rw [prod_insert ha, card_insert_of_notMem ha, sum_insert ha]
    have ha_le : (a.1 + 1) * D ≤ k * D := Nat.mul_le_mul_right D a.2
    have hc : 1 ≤ k * D := Nat.mul_pos hk hD
    by_cases hs2 : 2 ≤ s.card
    · rcases ih hs2 with ⟨hlo, hhi⟩
      have hsc1 : s.card + 1 - 1 = s.card := by omega
      have hsc2 : s.card + 1 - 2 = s.card - 1 := by omega
      have hm1 : m ^ (s.card - 1) * m = m ^ s.card := by
        conv_rhs => rw [show s.card = (s.card - 1) + 1 by omega, pow_succ]
      have hm2 : m ^ (s.card - 2) * m = m ^ (s.card - 1) := by
        conv_rhs => rw [show s.card - 1 = (s.card - 2) + 1 by omega, pow_succ]
      have hm2le : m ^ (s.card - 2) ≤ m ^ (s.card - 1) := Nat.pow_le_pow_right hm (by omega)
      have hsum_le : ∑ j ∈ s, (j.1 + 1) ≤ s.card * k := by
        calc ∑ j ∈ s, (j.1 + 1) ≤ ∑ _j ∈ s, k := sum_le_sum fun j _ => j.2
          _ = s.card * k := by rw [sum_const, smul_eq_mul]
      have hs_le_pow : s.card ≤ 3 ^ s.card := by
        have := Nat.lt_two_pow_self (n := s.card)
        have h23 : 2 ^ s.card ≤ 3 ^ s.card := Nat.pow_le_pow_left (by omega) s.card
        omega
      constructor
      · have hmul := Nat.mul_le_mul_left (m + (a.1 + 1) * D) hlo
        rw [hsc1, pow_succ']
        have hexp : (m + (a.1 + 1) * D) * (m ^ s.card + (∑ j ∈ s, (j.1 + 1)) * D * m ^ (s.card - 1)) =
            m * m ^ s.card + ((a.1 + 1) + ∑ j ∈ s, (j.1 + 1)) * D * m ^ s.card +
              (a.1 + 1) * (∑ j ∈ s, (j.1 + 1)) * D ^ 2 * m ^ (s.card - 1) := by
          calc (m + (a.1 + 1) * D) * (m ^ s.card + (∑ j ∈ s, (j.1 + 1)) * D * m ^ (s.card - 1))
              = m * m ^ s.card + (a.1 + 1) * D * m ^ s.card +
                  (∑ j ∈ s, (j.1 + 1)) * D * (m ^ (s.card - 1) * m) +
                  (a.1 + 1) * (∑ j ∈ s, (j.1 + 1)) * D ^ 2 * m ^ (s.card - 1) := by ring
            _ = _ := by rw [hm1]; ring
        rw [hexp] at hmul
        omega
      · have hmul := Nat.mul_le_mul_left (m + (a.1 + 1) * D) hhi
        rw [hsc1, hsc2, pow_succ']
        have hexp : (m + (a.1 + 1) * D) *
            (m ^ s.card + (∑ j ∈ s, (j.1 + 1)) * D * m ^ (s.card - 1) +
              3 ^ s.card * (k * D) ^ s.card * m ^ (s.card - 2)) =
            m * m ^ s.card + ((a.1 + 1) + ∑ j ∈ s, (j.1 + 1)) * D * m ^ s.card +
              ((a.1 + 1) * D * ((∑ j ∈ s, (j.1 + 1)) * D) * m ^ (s.card - 1) +
                3 ^ s.card * (k * D) ^ s.card * (m ^ (s.card - 2) * m) +
                (a.1 + 1) * D * (3 ^ s.card * (k * D) ^ s.card) * m ^ (s.card - 2)) := by
          have h1 : m * ((∑ j ∈ s, (j.1 + 1)) * D * m ^ (s.card - 1)) =
              (∑ j ∈ s, (j.1 + 1)) * D * (m ^ (s.card - 1) * m) := by ring
          calc (m + (a.1 + 1) * D) *
                (m ^ s.card + (∑ j ∈ s, (j.1 + 1)) * D * m ^ (s.card - 1) +
                  3 ^ s.card * (k * D) ^ s.card * m ^ (s.card - 2))
              = m * m ^ s.card + m * ((∑ j ∈ s, (j.1 + 1)) * D * m ^ (s.card - 1)) +
                3 ^ s.card * (k * D) ^ s.card * (m ^ (s.card - 2) * m) +
                (a.1 + 1) * D * m ^ s.card +
                (a.1 + 1) * D * ((∑ j ∈ s, (j.1 + 1)) * D) * m ^ (s.card - 1) +
                (a.1 + 1) * D * (3 ^ s.card * (k * D) ^ s.card) * m ^ (s.card - 2) := by ring
            _ = _ := by rw [h1, hm1]; ring
        rw [hexp, hm2] at hmul
        have hterm1 : (a.1 + 1) * D * ((∑ j ∈ s, (j.1 + 1)) * D) * m ^ (s.card - 1) ≤
            3 ^ s.card * (k * D) ^ (s.card + 1) * m ^ (s.card - 1) := by
          have hkd2 : (k * D) ^ 2 ≤ (k * D) ^ (s.card + 1) := Nat.pow_le_pow_right hc (by omega)
          have h1 : (a.1 + 1) * D * ((∑ j ∈ s, (j.1 + 1)) * D) ≤
              (k * D) * (s.card * (k * D)) := by
            have hsumD : (∑ j ∈ s, (j.1 + 1)) * D ≤ s.card * (k * D) := by
              calc (∑ j ∈ s, (j.1 + 1)) * D ≤ (s.card * k) * D := Nat.mul_le_mul_right D hsum_le
                _ = s.card * (k * D) := by ring
            exact Nat.mul_le_mul ha_le hsumD
          have h2 : (k * D) * (s.card * (k * D)) = s.card * (k * D) ^ 2 := by ring
          have h3 : s.card * (k * D) ^ 2 ≤ 3 ^ s.card * (k * D) ^ (s.card + 1) :=
            Nat.mul_le_mul hs_le_pow hkd2
          exact Nat.mul_le_mul_right _ (h1.trans (h2 ▸ h3))
        have hterm2 : 3 ^ s.card * (k * D) ^ s.card * m ^ (s.card - 1) ≤
            3 ^ s.card * (k * D) ^ (s.card + 1) * m ^ (s.card - 1) := by
          have hkd : (k * D) ^ s.card ≤ (k * D) ^ (s.card + 1) := Nat.pow_le_pow_right hc (by omega)
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hkd)
        have hterm3 : (a.1 + 1) * D * (3 ^ s.card * (k * D) ^ s.card) * m ^ (s.card - 2) ≤
            3 ^ s.card * (k * D) ^ (s.card + 1) * m ^ (s.card - 1) := by
          have h1 : (a.1 + 1) * D * (3 ^ s.card * (k * D) ^ s.card) ≤
              (k * D) * (3 ^ s.card * (k * D) ^ s.card) := Nat.mul_le_mul_right _ ha_le
          have h2 : (k * D) * (3 ^ s.card * (k * D) ^ s.card) =
              3 ^ s.card * (k * D) ^ (s.card + 1) := by rw [pow_succ']; ring
          exact Nat.mul_le_mul (h1.trans (le_of_eq h2)) hm2le
        have hpow3 : 3 ^ (s.card + 1) = 3 * 3 ^ s.card := by rw [pow_succ]; ring
        rw [hpow3]
        linarith
    · have hs1 : s.card = 1 := by
        rw [card_insert_of_notMem ha] at hI
        omega
      rcases Finset.card_eq_one.mp hs1 with ⟨b, rfl⟩
      simp only [prod_singleton, card_singleton, sum_singleton]
      have hb_le : (b.1 + 1) * D ≤ k * D := Nat.mul_le_mul_right D b.2
      have hprod_eq : (m + (a.1 + 1) * D) * (m + (b.1 + 1) * D) =
          m ^ 2 + (a.1 + 1 + (b.1 + 1)) * D * m + ((a.1 + 1) * D) * ((b.1 + 1) * D) := by ring
      have h11 : 1 + 1 = 2 := rfl
      rw [h11, hprod_eq]
      constructor
      · simp only [Nat.reduceSub, pow_one]
        omega
      · simp only [Nat.reduceSub, pow_one, pow_zero, mul_one]
        have hab : ((a.1 + 1) * D) * ((b.1 + 1) * D) ≤ (k * D) ^ 2 := by
          rw [sq]; exact Nat.mul_le_mul ha_le hb_le
        have : (k * D) ^ 2 ≤ 3 ^ 2 * (k * D) ^ 2 := by nlinarith
        omega

/-! ### 3. Bridge between `Nat.nth (· ∣ n)` and `n.divisors` -/

private lemma divSet_eq_divisors {n : ℕ} (hn : 0 < n) :
    Set.ofPred (· ∣ n) = (n.divisors : Set ℕ) := by
  ext d
  simp [Nat.mem_divisors, hn.ne']

private lemma divSet_finite {n : ℕ} (hn : 0 < n) : (Set.ofPred (· ∣ n)).Finite := by
  rw [divSet_eq_divisors hn]
  exact n.divisors.finite_toSet

private lemma divSet_toFinset_card {n : ℕ} (hn : 0 < n) :
    (divSet_finite hn).toFinset.card = n.divisors.card := by
  congr 1
  ext d
  simp [Set.Finite.mem_toFinset, Nat.mem_divisors, hn.ne']

private lemma nth_dvd_mem_divisors {n i : ℕ} (hn : 0 < n) (hi : i < n.divisors.card) :
    Nat.nth (· ∣ n) i ∈ n.divisors := by
  have hdvd : Nat.nth (· ∣ n) i ∣ n :=
    Nat.nth_mem_of_lt_card (divSet_finite hn) (by rwa [divSet_toFinset_card hn])
  exact Nat.mem_divisors.mpr ⟨hdvd, hn.ne'⟩

private lemma nth_dvd_strictMono {n i j : ℕ} (hn : 0 < n)
    (hij : i < j) (hj : j < n.divisors.card) :
    Nat.nth (· ∣ n) i < Nat.nth (· ∣ n) j := by
  exact Nat.nth_strictMonoOn (divSet_finite hn)
    (by rw [Set.mem_Iio, divSet_toFinset_card hn]; omega)
    (by rw [Set.mem_Iio, divSet_toFinset_card hn]; exact hj) hij

private lemma exists_nth_eq_of_mem_divisors {n d : ℕ} (hn : 0 < n) (hd : d ∈ n.divisors) :
    ∃ i : Fin n.divisors.card, Nat.nth (· ∣ n) i = d := by
  have hdvd : d ∣ n := (Nat.mem_divisors.mp hd).1
  have hlt : Nat.count (· ∣ n) d < n.divisors.card := by
    rw [Nat.count_eq_card_filter_range]
    refine card_lt_card ?_
    rw [ssubset_iff_subset_ne]
    refine ⟨fun x hx => ?_, fun heq => ?_⟩
    · rw [mem_filter] at hx
      exact Nat.mem_divisors.mpr ⟨hx.2, hn.ne'⟩
    · have : d ∈ (range d).filter (· ∣ n) := heq.symm ▸ hd
      rw [mem_filter, mem_range] at this
      exact (lt_irrefl d) this.1
  exact ⟨⟨Nat.count (· ∣ n) d, hlt⟩, Nat.nth_count hdvd⟩

private lemma rat_inv_sub_cast {a b : ℕ} (h : b < a) :
    ((1 : ℚ) : ℝ) / ((a : ℝ) - (b : ℝ)) = (1 : ℝ) / ((a - b : ℕ) : ℝ) := by
  rw [Rat.cast_one, Nat.cast_sub (le_of_lt h)]

/-! ### 4. Multi-scale prime tower construction -/

/-- Scale invariant for `r` scales of `k`-prime APs with common difference `D = k!`. -/
private structure ScaleTower (k B : ℕ) (r : ℕ) where
  ms : Fin r → ℕ
  hm_ge : ∀ t : Fin r, B ≤ ms t
  hprime : ∀ t : Fin r, ∀ j : Fin k, (ms t + (j.1 + 1) * k.factorial).Prime
  hsep : ∀ t₁ t₂ : Fin r, t₁ < t₂ → ms t₁ + k * k.factorial < ms t₂
  hgap : ∀ d d' : ℕ, d < d' →
    d ∣ (∏ t : Fin r, ∏ j : Fin k, (ms t + (j.1 + 1) * k.factorial)) →
    d' ∣ (∏ t : Fin r, ∏ j : Fin k, (ms t + (j.1 + 1) * k.factorial)) →
    B ≤ d' - d ∨
      ∃ (t : Fin r) (I J : Finset (Fin k)),
        I ≠ J ∧ I.card = J.card ∧ 1 ≤ I.card ∧
        d = ∏ j ∈ I, (ms t + (j.1 + 1) * k.factorial) ∧
        d' = ∏ j ∈ J, (ms t + (j.1 + 1) * k.factorial) ∧
        (I.card = 1 → k.factorial ≤ d' - d) ∧
        (2 ≤ I.card → k.factorial ^ 2 ≤ d' - d)

/-- Product of all primes in a `ScaleTower`. -/
private def ScaleTower.prod {k B r : ℕ} (T : ScaleTower k B r) : ℕ :=
  ∏ t : Fin r, ∏ j : Fin k, (T.ms t + (j.1 + 1) * k.factorial)

private lemma ScaleTower.prod_pos {k B r : ℕ} (T : ScaleTower k B r) : 0 < T.prod := by
  unfold ScaleTower.prod
  exact Finset.prod_pos fun t _ => Finset.prod_pos fun j _ => (T.hprime t j).pos

private lemma nat_prime_dvd_finset_prod {α : Type*} [DecidableEq α] {p : ℕ} (hp : p.Prime)
    {s : Finset α} {f : α → ℕ} (h : p ∣ ∏ a ∈ s, f a) : ∃ a ∈ s, p ∣ f a := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty, Nat.dvd_one] at h
    exact (hp.ne_one h).elim
  | insert a s ha ih =>
    rw [prod_insert ha] at h
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact ⟨a, mem_insert_self a s, h1⟩
    · rcases ih h2 with ⟨b, hb, hpb⟩
      exact ⟨b, mem_insert_of_mem hb, hpb⟩

/-- Every prime factor of `T.prod` is at least `B`. -/
private lemma ScaleTower.dvd_ge_B {k B r : ℕ} (T : ScaleTower k B r) {u : ℕ}
    (hu : u ∣ T.prod) (hu1 : 1 < u) : B ≤ u := by
  rcases Nat.exists_prime_and_dvd (ne_of_gt hu1) with ⟨p, hp, hpu⟩
  have hpT : p ∣ T.prod := hpu.trans hu
  rw [ScaleTower.prod] at hpT
  rcases nat_prime_dvd_finset_prod hp hpT with ⟨t, _, hpt⟩
  rcases nat_prime_dvd_finset_prod hp hpt with ⟨j, _, hpj⟩
  have hpeq : p = T.ms t + (j.1 + 1) * k.factorial :=
    (Nat.prime_dvd_prime_iff_eq hp (T.hprime t j)).mp hpj
  have hle : p ≤ u := Nat.le_of_dvd (by omega) hpu
  have := T.hm_ge t
  omega

/-- Divisors of a product of distinct primes are subproducts. -/
private lemma dvd_prod_distinct_primes {α : Type*} [DecidableEq α] {s : Finset α}
    (f : α → ℕ) (hprime : ∀ a ∈ s, (f a).Prime) (hinj : Set.InjOn f s)
    {q : ℕ} (hq : q ∣ ∏ a ∈ s, f a) :
    ∃ I : Finset α, I ⊆ s ∧ q = ∏ a ∈ I, f a := by
  induction s using Finset.induction_on generalizing q with
  | empty =>
    simp only [prod_empty, Nat.dvd_one] at hq
    exact ⟨∅, subset_refl _, by simp [hq]⟩
  | insert a s ha ih =>
    rw [prod_insert ha] at hq
    have hpa : (f a).Prime := hprime a (mem_insert_self a s)
    have hcop : Nat.Coprime (f a) (∏ b ∈ s, f b) := by
      refine Nat.Coprime.prod_right fun b hb => ?_
      have hpb : (f b).Prime := hprime b (mem_insert_of_mem hb)
      have hne : f a ≠ f b := fun heq =>
        ha (hinj (mem_insert_self a s) (mem_insert_of_mem hb) heq ▸ hb)
      exact (Nat.coprime_primes hpa hpb).mpr hne
    rcases (Nat.dvd_mul.mp hq) with ⟨q₁, q₂, hq₁, hq₂, rfl⟩
    have hsub_ih := ih (fun b hb => hprime b (mem_insert_of_mem hb))
      (hinj.mono (subset_insert a s)) hq₂
    rcases hsub_ih with ⟨I, hIs, rfl⟩
    rcases (Nat.dvd_prime hpa).mp hq₁ with rfl | rfl
    · exact ⟨I, hIs.trans (subset_insert a s), by simp⟩
    · refine ⟨insert a I, insert_subset_insert a hIs, ?_⟩
      rw [prod_insert (fun haI => ha (hIs haI))]

/-- Extending a `ScaleTower` by one new scale using `hHL`. -/
private lemma extend_scaleTower
    (hHL : ∀ H : Finset ℤ, (∀ p : ℕ, p.Prime → ∃ a : ℤ, ∀ h ∈ H, ¬ (p : ℤ) ∣ a + h) →
      {n : ℕ | ∀ h ∈ H, Prime ((n : ℤ) + h)}.Infinite)
    {k B r : ℕ} (hk : 4 ≤ k) (hB : 1 ≤ B) (T : ScaleTower k B r) :
    Nonempty (ScaleTower k B (r + 1)) := by
  set D : ℕ := k.factorial with hD_def
  have hD_pos : 1 ≤ D := Nat.factorial_pos k
  set M : ℕ := T.prod with hM_def
  have hM_pos : 1 ≤ M := T.prod_pos
  let H : Finset ℤ := (univ : Finset (Fin k)).image (fun j => (((j.1 + 1) * D : ℕ) : ℤ))
  have hinf := hHL H (admissible_factorial_ap k)
  let Mbound : ℕ := max B (max (M + 1) (M * 3 ^ k * (k * D) ^ k + B + k * D + 1))
  rcases hinf.exists_gt Mbound with ⟨m, hm_primeZ, hm_gt⟩
  have hm_ge_B : B ≤ m := le_trans (le_max_left _ _) (le_of_lt hm_gt)
  have hm_gt_M : M < m := by
    have h := lt_of_le_of_lt (le_trans (le_max_left (M + 1) _) (le_max_right B _)) hm_gt
    omega
  have hm_big : M * 3 ^ k * (k * D) ^ k + B + k * D + 1 < m :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hm_gt
  have hm_pos : 1 ≤ m := by omega
  have hm_prime : ∀ j : Fin k, (m + (j.1 + 1) * D).Prime := by
    intro j
    have hmem : (((j.1 + 1) * D : ℕ) : ℤ) ∈ H := mem_image.mpr ⟨j, mem_univ j, rfl⟩
    have hpZ : Prime ((m : ℤ) + (((j.1 + 1) * D : ℕ) : ℤ)) := hm_primeZ _ hmem
    rw [← Int.natCast_add] at hpZ
    exact Nat.prime_iff_prime_int.mpr hpZ
  let p : Fin k → ℕ := fun j => m + (j.1 + 1) * D
  have hp_inj : Set.InjOn p (univ : Finset (Fin k)) := by
    intro a _ b _ hab
    simp only [p] at hab
    have : a.1 + 1 = b.1 + 1 := Nat.eq_of_mul_eq_mul_right hD_pos (by omega)
    exact Fin.ext (by omega)
  let Q : ℕ := ∏ j : Fin k, p j
  have hcop : Nat.Coprime M Q := by
    refine Nat.Coprime.prod_right fun j _ => ?_
    refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd (hm_prime j)).mpr ?_)
    intro hdvd
    have hle : p j ≤ M := Nat.le_of_dvd hM_pos hdvd
    simp only [p] at hle
    omega
  -- Define the extended shift function `ms' : Fin (r + 1) → ℕ`.
  let ms' : Fin (r + 1) → ℕ := Fin.snoc T.ms m
  have hprod_eq : (∏ t : Fin (r + 1), ∏ j : Fin k, (ms' t + (j.1 + 1) * D)) = M * Q := by
    rw [Fin.prod_univ_castSucc]
    simp only [ms', Fin.snoc_castSucc, Fin.snoc_last]
    rfl
  refine ⟨⟨ms', ?_, ?_, ?_, ?_⟩⟩
  · intro t
    refine Fin.lastCases ?_ (fun t' => ?_) t
    · simp only [ms', Fin.snoc_last]; exact hm_ge_B
    · simp only [ms', Fin.snoc_castSucc]; exact T.hm_ge t'
  · intro t j
    refine Fin.lastCases ?_ (fun t' => ?_) t
    · simp only [ms', Fin.snoc_last]; exact hm_prime j
    · simp only [ms', Fin.snoc_castSucc]; exact T.hprime t' j
  · intro t₁ t₂
    refine Fin.lastCases ?_ (fun t₁' => ?_) t₁ <;> refine Fin.lastCases ?_ (fun t₂' => ?_) t₂
    · intro hlt; exact (lt_irrefl _ hlt).elim
    · intro hlt; exfalso; exact not_lt_of_ge (Fin.le_last _) hlt
    · intro _
      simp only [ms', Fin.snoc_castSucc, Fin.snoc_last]
      have hdvd : T.ms t₁' + (0 + 1) * D ∣ M := by
        rw [hM_def, ScaleTower.prod]
        have h1 : T.ms t₁' + (0 + 1) * D ∣ ∏ j : Fin k, (T.ms t₁' + (j.1 + 1) * D) :=
          Finset.dvd_prod_of_mem _ (mem_univ (⟨0, by omega⟩ : Fin k))
        exact h1.trans (Finset.dvd_prod_of_mem _ (mem_univ t₁'))
      have hleM : T.ms t₁' + D ≤ M := by
        have := Nat.le_of_dvd hM_pos hdvd
        simpa using this
      have hM_le : M ≤ M * 3 ^ k * (k * D) ^ k := by
        have hpos : 1 ≤ 3 ^ k * (k * D) ^ k :=
          Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (Nat.mul_pos (by omega) hD_pos))
        calc M = M * 1 := (mul_one M).symm
          _ ≤ M * (3 ^ k * (k * D) ^ k) := Nat.mul_le_mul_left M hpos
          _ = M * 3 ^ k * (k * D) ^ k := by ring
      rw [← hD_def]
      omega
    · intro hlt
      simp only [ms', Fin.snoc_castSucc]
      exact T.hsep t₁' t₂' (Fin.castSucc_lt_castSucc_iff.mp hlt)
  · intro d d' hlt hd hd'
    rw [hprod_eq] at hd hd'
    rcases Nat.dvd_mul.mp hd with ⟨u, q, huM, hqQ, rfl⟩
    rcases Nat.dvd_mul.mp hd' with ⟨u', q', hu'M, hq'Q, rfl⟩
    have hu_le : u ≤ M := Nat.le_of_dvd hM_pos huM
    have hu'_le : u' ≤ M := Nat.le_of_dvd hM_pos hu'M
    have hu_pos : 1 ≤ u := Nat.pos_of_dvd_of_pos huM hM_pos
    have hu'_pos : 1 ≤ u' := Nat.pos_of_dvd_of_pos hu'M hM_pos
    rcases dvd_prod_distinct_primes p (fun j _ => hm_prime j) hp_inj hqQ with ⟨I, _, rfl⟩
    rcases dvd_prod_distinct_primes p (fun j _ => hm_prime j) hp_inj hq'Q with ⟨J, _, rfl⟩
    have hI_le_k : I.card ≤ k := (card_le_univ I).trans (by simp)
    have hJ_le_k : J.card ≤ k := (card_le_univ J).trans (by simp)
    have hprod_lo : ∀ S : Finset (Fin k), m ^ S.card ≤ ∏ j ∈ S, p j := fun S => by
      calc m ^ S.card = ∏ _j ∈ S, m := by rw [prod_const]
        _ ≤ ∏ j ∈ S, p j := Finset.prod_le_prod fun j _ => Nat.le_add_right m _
    have hprod_hi : ∀ S : Finset (Fin k), ∏ j ∈ S, p j ≤ (m + k * D) ^ S.card := fun S => by
      calc ∏ j ∈ S, p j ≤ ∏ _j ∈ S, (m + k * D) :=
            Finset.prod_le_prod fun j _ =>
              Nat.add_le_add_left (Nat.mul_le_mul_right D j.2) m
        _ = (m + k * D) ^ S.card := by rw [prod_const]
    by_cases hIJ : I = J
    · subst hIJ
      by_cases hI0 : I = ∅
      · subst hI0
        simp only [prod_empty, mul_one] at hlt ⊢
        rcases T.hgap u u' hlt huM hu'M with hB_le | ⟨t, A, C, hAC, hcard, h1, hu_eq, hu'_eq, h1g, h2g⟩
        · exact Or.inl hB_le
        · refine Or.inr ⟨t.castSucc, A, C, hAC, hcard, h1, ?_, ?_, h1g, h2g⟩
          · simp only [ms', Fin.snoc_castSucc]; exact hu_eq
          · simp only [ms', Fin.snoc_castSucc]; exact hu'_eq
      · left
        have hIpos : 1 ≤ I.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hI0)
        have hq_ge : m ≤ ∏ j ∈ I, p j := by
          calc m = m ^ 1 := (pow_one m).symm
            _ ≤ m ^ I.card := Nat.pow_le_pow_right hm_pos hIpos
            _ ≤ ∏ j ∈ I, p j := hprod_lo I
        have huu' : u < u' := by
          by_contra hge
          push Not at hge
          exact not_le_of_gt hlt (Nat.mul_le_mul_right _ hge)
        have hdiff : u' * (∏ j ∈ I, p j) - u * (∏ j ∈ I, p j) = (u' - u) * (∏ j ∈ I, p j) :=
          (Nat.sub_mul u' u _).symm
        rw [hdiff]
        have : 1 ≤ u' - u := by omega
        calc B ≤ m := hm_ge_B
          _ ≤ ∏ j ∈ I, p j := hq_ge
          _ = 1 * (∏ j ∈ I, p j) := (one_mul _).symm
          _ ≤ (u' - u) * (∏ j ∈ I, p j) := Nat.mul_le_mul_right _ this
    · -- I ≠ J
      have h2m_le : ∀ s ≤ k, (m + k * D) ^ s ≤ 2 ^ s * m ^ s := fun s _ => by
        have hmkd : m + k * D ≤ 2 * m := by omega
        calc (m + k * D) ^ s ≤ (2 * m) ^ s := Nat.pow_le_pow_left hmkd s
          _ = 2 ^ s * m ^ s := mul_pow 2 m s
      have h23 : ∀ s ≤ k, M * 2 ^ s ≤ M * 3 ^ k * (k * D) ^ k := fun s hs => by
        have h1 : 2 ^ s ≤ 3 ^ k := (Nat.pow_le_pow_left (by omega) s).trans
          (Nat.pow_le_pow_right (by omega) hs)
        have h2 : 1 ≤ (k * D) ^ k := Nat.one_le_pow k _ (Nat.mul_pos (by omega) hD_pos)
        calc M * 2 ^ s ≤ M * 3 ^ k := Nat.mul_le_mul_left M h1
          _ = M * 3 ^ k * 1 := (mul_one _).symm
          _ ≤ M * 3 ^ k * (k * D) ^ k := Nat.mul_le_mul_left _ h2
      by_cases hcard_eq : I.card = J.card
      · have hs_pos : 1 ≤ I.card := by
          by_contra h0
          have hI0 : I = ∅ := card_eq_zero.mp (by omega)
          have hJ0 : J = ∅ := card_eq_zero.mp (by omega)
          exact hIJ (hI0.trans hJ0.symm)
        by_cases hu_eq : u = u'
        · subst hu_eq
          by_cases hu1 : u = 1
          · subst hu1
            simp only [one_mul] at hlt ⊢
            by_cases hs1 : I.card = 1
            · right
              refine ⟨Fin.last r, I, J, hIJ, hcard_eq, hs_pos, ?_, ?_, ?_, ?_⟩
              · simp only [ms', Fin.snoc_last]; rfl
              · simp only [ms', Fin.snoc_last]; rfl
              · intro _
                rcases Finset.card_eq_one.mp hs1 with ⟨i, rfl⟩
                rcases Finset.card_eq_one.mp (hcard_eq.symm.trans hs1) with ⟨j, rfl⟩
                simp only [prod_singleton, p] at hlt ⊢
                have hij : i.1 < j.1 := by
                  have : (i.1 + 1) * D < (j.1 + 1) * D := by omega
                  have := Nat.lt_of_mul_lt_mul_right this
                  omega
                have hdiff : (m + (j.1 + 1) * D) - (m + (i.1 + 1) * D) = (j.1 - i.1) * D := by
                  have : (i.1 + 1) * D ≤ (j.1 + 1) * D := Nat.mul_le_mul_right D (by omega)
                  rw [Nat.add_sub_add_left, ← Nat.sub_mul]
                  congr 1; omega
                rw [hdiff]
                exact Nat.le_mul_of_pos_left D (by omega)
              · intro h2; omega
            · -- I.card = J.card ≥ 2, u = u' = 1
              have hs2 : 2 ≤ I.card := by omega
              have hs2J : 2 ≤ J.card := hcard_eq ▸ hs2
              by_cases hsum_eq : ∑ j ∈ I, (j.1 + 1) = ∑ j ∈ J, (j.1 + 1)
              · right
                refine ⟨Fin.last r, I, J, hIJ, hcard_eq, hs_pos, ?_, ?_, ?_, ?_⟩
                · simp only [ms', Fin.snoc_last]; rfl
                · simp only [ms', Fin.snoc_last]; rfl
                · intro h1; omega
                · intro _
                  have hIne : I.Nonempty := Finset.card_pos.mp hs_pos
                  have hJne : J.Nonempty := Finset.card_pos.mp (hcard_eq ▸ hs_pos)
                  have hmodI := prod_add_mul_mod_sq I m D hIne
                  have hmodJ := prod_add_mul_mod_sq J m D hJne
                  rw [hcard_eq, hsum_eq] at hmodI
                  have hmod := hmodI.trans hmodJ.symm
                  rw [Int.modEq_iff_dvd] at hmod
                  have hsubZ : ((∏ j ∈ J, p j : ℕ) : ℤ) - ((∏ j ∈ I, p j : ℕ) : ℤ) =
                      (((∏ j ∈ J, p j) - (∏ j ∈ I, p j) : ℕ) : ℤ) :=
                    (Int.ofNat_sub (le_of_lt hlt)).symm
                  rw [hsubZ] at hmod
                  have hdvdN : D ^ 2 ∣ (∏ j ∈ J, p j) - (∏ j ∈ I, p j) :=
                    Int.natCast_dvd_natCast.mp hmod
                  exact Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hdvdN
              · left
                rcases prod_two_term_bounds I m D hm_pos hD_pos (by omega) hs2 with ⟨hIlo, hIhi⟩
                rcases prod_two_term_bounds J m D hm_pos hD_pos (by omega) hs2J with ⟨hJlo, hJhi⟩
                rw [← hcard_eq] at hJlo hJhi
                have herr : 3 ^ I.card * (k * D) ^ I.card ≤ 3 ^ k * (k * D) ^ k :=
                  Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hI_le_k)
                    (Nat.pow_le_pow_right (Nat.mul_pos (by omega) hD_pos) hI_le_k)
                have herr_lt : 3 ^ I.card * (k * D) ^ I.card + B < m := by
                  have : 3 ^ k * (k * D) ^ k ≤ M * 3 ^ k * (k * D) ^ k := by
                    calc 3 ^ k * (k * D) ^ k = 1 * (3 ^ k * (k * D) ^ k) := (one_mul _).symm
                      _ ≤ M * (3 ^ k * (k * D) ^ k) := Nat.mul_le_mul_right _ hM_pos
                      _ = M * 3 ^ k * (k * D) ^ k := by ring
                  omega
                have hm_step : m ^ (I.card - 1) = m * m ^ (I.card - 2) := by
                  conv_lhs => rw [show I.card - 1 = (I.card - 2) + 1 by omega, pow_succ']
                have hm2_pos : 1 ≤ m ^ (I.card - 2) := Nat.one_le_pow _ m hm_pos
                have hsum_lt : ∑ j ∈ I, (j.1 + 1) < ∑ j ∈ J, (j.1 + 1) := by
                  by_contra hge
                  push Not at hge
                  have hgt : ∑ j ∈ J, (j.1 + 1) < ∑ j ∈ I, (j.1 + 1) :=
                    lt_of_le_of_ne hge (Ne.symm hsum_eq)
                  have h1 : (∑ j ∈ J, (j.1 + 1) + 1) * D * m ^ (I.card - 1) ≤
                      (∑ j ∈ I, (j.1 + 1)) * D * m ^ (I.card - 1) :=
                    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right D hgt)
                  have h2 : 3 ^ I.card * (k * D) ^ I.card * m ^ (I.card - 2) <
                      D * m ^ (I.card - 1) := by
                    rw [hm_step]
                    have hlt1 : 3 ^ I.card * (k * D) ^ I.card < D * m := by
                      calc 3 ^ I.card * (k * D) ^ I.card < m := by omega
                        _ = 1 * m := (one_mul m).symm
                        _ ≤ D * m := Nat.mul_le_mul_right m hD_pos
                    have hlt2 := Nat.mul_lt_mul_of_pos_right hlt1 hm2_pos
                    simpa only [mul_assoc] using hlt2
                  have : (∏ j ∈ J, p j) < (∏ j ∈ I, p j) := by
                    calc ∏ j ∈ J, p j
                        ≤ m ^ I.card + (∑ j ∈ J, (j.1 + 1)) * D * m ^ (I.card - 1) +
                            3 ^ I.card * (k * D) ^ I.card * m ^ (I.card - 2) := hJhi
                      _ < m ^ I.card + (∑ j ∈ J, (j.1 + 1)) * D * m ^ (I.card - 1) +
                            D * m ^ (I.card - 1) := by omega
                      _ = m ^ I.card + (∑ j ∈ J, (j.1 + 1) + 1) * D * m ^ (I.card - 1) := by ring
                      _ ≤ m ^ I.card + (∑ j ∈ I, (j.1 + 1)) * D * m ^ (I.card - 1) := by omega
                      _ ≤ ∏ j ∈ I, p j := hIlo
                  omega
                have h1 : (∑ j ∈ I, (j.1 + 1) + 1) * D * m ^ (I.card - 1) ≤
                    (∑ j ∈ J, (j.1 + 1)) * D * m ^ (I.card - 1) :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_right D hsum_lt)
                have h2 : 3 ^ I.card * (k * D) ^ I.card * m ^ (I.card - 2) + B ≤
                    D * m ^ (I.card - 1) := by
                  rw [hm_step]
                  have hle1 : 3 ^ I.card * (k * D) ^ I.card + B ≤ D * m := by
                    calc 3 ^ I.card * (k * D) ^ I.card + B ≤ m := by omega
                      _ = 1 * m := (one_mul m).symm
                      _ ≤ D * m := Nat.mul_le_mul_right m hD_pos
                  have hle2 : (3 ^ I.card * (k * D) ^ I.card + B) * m ^ (I.card - 2) ≤
                      D * m * m ^ (I.card - 2) := Nat.mul_le_mul_right _ hle1
                  have hB_le : B ≤ B * m ^ (I.card - 2) := by
                    calc B = B * 1 := (mul_one B).symm
                      _ ≤ B * m ^ (I.card - 2) := Nat.mul_le_mul_left B hm2_pos
                  calc 3 ^ I.card * (k * D) ^ I.card * m ^ (I.card - 2) + B
                      ≤ 3 ^ I.card * (k * D) ^ I.card * m ^ (I.card - 2) + B * m ^ (I.card - 2) :=
                        Nat.add_le_add_left hB_le _
                    _ = (3 ^ I.card * (k * D) ^ I.card + B) * m ^ (I.card - 2) := (Nat.add_mul _ _ _).symm
                    _ ≤ D * m * m ^ (I.card - 2) := hle2
                    _ = D * (m * m ^ (I.card - 2)) := mul_assoc _ _ _
                have h3 : (∏ j ∈ I, p j) + B ≤ ∏ j ∈ J, p j := by
                  calc (∏ j ∈ I, p j) + B
                      ≤ m ^ I.card + (∑ j ∈ I, (j.1 + 1)) * D * m ^ (I.card - 1) +
                          3 ^ I.card * (k * D) ^ I.card * m ^ (I.card - 2) + B :=
                        Nat.add_le_add_right hIhi B
                    _ ≤ m ^ I.card + (∑ j ∈ I, (j.1 + 1)) * D * m ^ (I.card - 1) +
                          D * m ^ (I.card - 1) := by omega
                    _ = m ^ I.card + (∑ j ∈ I, (j.1 + 1) + 1) * D * m ^ (I.card - 1) := by ring
                    _ ≤ m ^ I.card + (∑ j ∈ J, (j.1 + 1)) * D * m ^ (I.card - 1) := by omega
                    _ ≤ ∏ j ∈ J, p j := hJlo
                omega
          · -- u = u' > 1
            left
            have hu_ge_B : B ≤ u := T.dvd_ge_B huM (by omega)
            have hqlt : ∏ j ∈ I, p j < ∏ j ∈ J, p j := Nat.lt_of_mul_lt_mul_left hlt
            rw [← Nat.mul_sub_left_distrib]
            calc B ≤ u := hu_ge_B
              _ = u * 1 := (mul_one u).symm
              _ ≤ u * ((∏ j ∈ J, p j) - (∏ j ∈ I, p j)) := Nat.mul_le_mul_left u (by omega)
        · -- I.card = J.card ≥ 1, u ≠ u'
          left
          have hI_err := add_pow_le_main_plus_err3 hm_pos (Nat.mul_pos (by omega : 0 < k) hD_pos) hs_pos
          have hJ_err := add_pow_le_main_plus_err3 hm_pos (Nat.mul_pos (by omega : 0 < k) hD_pos) (hcard_eq ▸ hs_pos)
          rw [← hcard_eq] at hJ_err
          have herr_le : M * (3 ^ I.card * (k * D) ^ I.card) ≤ M * 3 ^ k * (k * D) ^ k := by
            have h1 : 3 ^ I.card * (k * D) ^ I.card ≤ 3 ^ k * (k * D) ^ k :=
              Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hI_le_k)
                (Nat.pow_le_pow_right (Nat.mul_pos (by omega) hD_pos) hI_le_k)
            calc M * (3 ^ I.card * (k * D) ^ I.card)
                ≤ M * (3 ^ k * (k * D) ^ k) := Nat.mul_le_mul_left M h1
              _ = M * 3 ^ k * (k * D) ^ k := by ring
          have hm_step : m ^ I.card = m * m ^ (I.card - 1) := by
            conv_lhs => rw [show I.card = (I.card - 1) + 1 by omega, pow_succ']
          have hm1_pos : 1 ≤ m ^ (I.card - 1) := Nat.one_le_pow _ m hm_pos
          have hu_lt : u < u' := by
            by_contra hge
            push Not at hge
            have hu'lt : u' < u := lt_of_le_of_ne hge (Ne.symm hu_eq)
            have h1 : u' * (∏ j ∈ J, p j) ≤ u' * (m ^ I.card + 3 ^ I.card * (k * D) ^ I.card * m ^ (I.card - 1)) :=
              Nat.mul_le_mul_left u' ((hprod_hi J).trans (hcard_eq ▸ hJ_err))
            have h2 : u' * (3 ^ I.card * (k * D) ^ I.card * m ^ (I.card - 1)) < m ^ I.card := by
              rw [hm_step]
              have : u' * (3 ^ I.card * (k * D) ^ I.card) ≤ M * (3 ^ I.card * (k * D) ^ I.card) :=
                Nat.mul_le_mul_right _ hu'_le
              have : u' * (3 ^ I.card * (k * D) ^ I.card) < m := by omega
              calc u' * (3 ^ I.card * (k * D) ^ I.card * m ^ (I.card - 1))
                  = (u' * (3 ^ I.card * (k * D) ^ I.card)) * m ^ (I.card - 1) := by ring
                _ < m * m ^ (I.card - 1) := Nat.mul_lt_mul_of_pos_right this hm1_pos
            have h3 : u' * (∏ j ∈ J, p j) < (u' + 1) * m ^ I.card := by
              rw [mul_add] at h1
              linarith
            have h4 : (u' + 1) * m ^ I.card ≤ u * (∏ j ∈ I, p j) :=
              Nat.mul_le_mul hu'lt (hprod_lo I)
            omega
          have h1 : u * (∏ j ∈ I, p j) ≤ u * (m ^ I.card + 3 ^ I.card * (k * D) ^ I.card * m ^ (I.card - 1)) :=
            Nat.mul_le_mul_left u ((hprod_hi I).trans hI_err)
          have h2 : u * (3 ^ I.card * (k * D) ^ I.card * m ^ (I.card - 1)) + B ≤ m ^ I.card := by
            rw [hm_step]
            have : u * (3 ^ I.card * (k * D) ^ I.card) + B ≤ m := by
              have : u * (3 ^ I.card * (k * D) ^ I.card) ≤ M * (3 ^ I.card * (k * D) ^ I.card) :=
                Nat.mul_le_mul_right _ hu_le
              omega
            have hmul := Nat.mul_le_mul_right (m ^ (I.card - 1)) this
            rw [add_mul] at hmul
            have hB_le : B ≤ B * m ^ (I.card - 1) := Nat.le_mul_of_pos_right B hm1_pos
            linarith
          have h3 : (u + 1) * m ^ I.card ≤ u' * (∏ j ∈ J, p j) :=
            Nat.mul_le_mul hu_lt (hcard_eq ▸ hprod_lo J)
          rw [mul_add] at h1
          rw [add_mul, one_mul] at h3
          omega
      · -- I.card ≠ J.card
        left
        by_cases hlt_card : I.card < J.card
        · have hJ_lo : m * m ^ I.card ≤ u' * (∏ j ∈ J, p j) := by
            have h1 : m * m ^ I.card ≤ m ^ J.card := by
              rw [← pow_succ']
              exact Nat.pow_le_pow_right hm_pos hlt_card
            calc m * m ^ I.card ≤ m ^ J.card := h1
              _ ≤ ∏ j ∈ J, p j := hprod_lo J
              _ = 1 * (∏ j ∈ J, p j) := (one_mul _).symm
              _ ≤ u' * (∏ j ∈ J, p j) := Nat.mul_le_mul_right _ hu'_pos
          have hI_hi : u * (∏ j ∈ I, p j) ≤ (M * 2 ^ I.card) * m ^ I.card := by
            calc u * (∏ j ∈ I, p j) ≤ M * (m + k * D) ^ I.card :=
                  Nat.mul_le_mul hu_le (hprod_hi I)
              _ ≤ M * (2 ^ I.card * m ^ I.card) := Nat.mul_le_mul_left M (h2m_le I.card hI_le_k)
              _ = (M * 2 ^ I.card) * m ^ I.card := by ring
          have hmI_pos : 1 ≤ m ^ I.card := Nat.one_le_pow _ m hm_pos
          have hM2B : M * 2 ^ I.card + B ≤ m := by
            have := h23 I.card hI_le_k
            omega
          have hmul := Nat.mul_le_mul_right (m ^ I.card) hM2B
          rw [add_mul] at hmul
          have hB_le : B ≤ B * m ^ I.card := Nat.le_mul_of_pos_right B hmI_pos
          omega
        · exfalso
          have hJlt : J.card < I.card := lt_of_le_of_ne (Nat.le_of_not_lt hlt_card) (Ne.symm hcard_eq)
          have hI_lo : m * m ^ J.card ≤ u * (∏ j ∈ I, p j) := by
            have h1 : m * m ^ J.card ≤ m ^ I.card := by
              rw [← pow_succ']
              exact Nat.pow_le_pow_right hm_pos hJlt
            calc m * m ^ J.card ≤ m ^ I.card := h1
              _ ≤ ∏ j ∈ I, p j := hprod_lo I
              _ = 1 * (∏ j ∈ I, p j) := (one_mul _).symm
              _ ≤ u * (∏ j ∈ I, p j) := Nat.mul_le_mul_right _ hu_pos
          have hJ_hi : u' * (∏ j ∈ J, p j) ≤ (M * 2 ^ J.card) * m ^ J.card := by
            calc u' * (∏ j ∈ J, p j) ≤ M * (m + k * D) ^ J.card :=
                  Nat.mul_le_mul hu'_le (hprod_hi J)
              _ ≤ M * (2 ^ J.card * m ^ J.card) := Nat.mul_le_mul_left M (h2m_le J.card hJ_le_k)
              _ = (M * 2 ^ J.card) * m ^ J.card := by ring
          have hmJ_pos : 0 < m ^ J.card := Nat.pow_pos hm_pos
          have hM2_lt : M * 2 ^ J.card < m := by
            have := h23 J.card hJ_le_k
            omega
          have hstrict := Nat.mul_lt_mul_of_pos_right hM2_lt hmJ_pos
          omega

/-- Existence of a `ScaleTower k B r` for every `r : ℕ`. -/
private lemma exists_scaleTower
    (hHL : ∀ H : Finset ℤ, (∀ p : ℕ, p.Prime → ∃ a : ℤ, ∀ h ∈ H, ¬ (p : ℤ) ∣ a + h) →
      {n : ℕ | ∀ h ∈ H, Prime ((n : ℤ) + h)}.Infinite)
    {k B : ℕ} (hk : 4 ≤ k) (hB : 1 ≤ B) (r : ℕ) :
    Nonempty (ScaleTower k B r) := by
  induction r with
  | zero =>
    exact ⟨⟨fun t => t.elim0, fun t => t.elim0, fun t => t.elim0, fun t => t.elim0,
      fun d d' hlt hd hd' => by
        simp only [Fin.prod_univ_zero, Nat.dvd_one] at hd hd'
        omega⟩⟩
  | succ r ih =>
    rcases ih with ⟨T⟩
    exact extend_scaleTower hHL hk hB T

/-! ### 5. Bounds on `S(N)` and `T(N)` for `N = T.prod` -/

/-- Number of divisors of `T.prod` is at most `2 ^ (k * r)`. -/
private lemma ScaleTower.card_divisors_le {k B r : ℕ} (T : ScaleTower k B r) :
    T.prod.divisors.card ≤ 2 ^ (k * r) := by
  let S : Finset (Fin r × Fin k) := univ
  let f : Fin r × Fin k → ℕ := fun x => T.ms x.1 + (x.2.1 + 1) * k.factorial
  have hprod : T.prod = ∏ x ∈ S, f x := by
    unfold ScaleTower.prod
    rw [← Finset.prod_product']
    rfl
  have hprime : ∀ x ∈ S, (f x).Prime := fun x _ => T.hprime x.1 x.2
  have hinj : Set.InjOn f S := by
    intro a _ b _ hab
    simp only [f] at hab
    by_cases h1 : a.1 = b.1
    · rw [h1] at hab
      have hD : 0 < k.factorial := Nat.factorial_pos k
      have h2 : a.2.1 + 1 = b.2.1 + 1 := Nat.eq_of_mul_eq_mul_right hD (by omega)
      exact Prod.ext h1 (Fin.ext (by omega))
    · rcases lt_or_gt_of_ne h1 with hlt | hgt
      · have hsep := T.hsep a.1 b.1 hlt
        have ha : (a.2.1 + 1) * k.factorial ≤ k * k.factorial :=
          Nat.mul_le_mul_right _ a.2.2
        omega
      · have hsep := T.hsep b.1 a.1 hgt
        have hb : (b.2.1 + 1) * k.factorial ≤ k * k.factorial :=
          Nat.mul_le_mul_right _ b.2.2
        omega
  have hsub : T.prod.divisors ⊆ S.powerset.image (fun I => ∏ x ∈ I, f x) := by
    intro d hd
    have hdvd : d ∣ ∏ x ∈ S, f x := hprod ▸ (Nat.mem_divisors.mp hd).1
    rcases dvd_prod_distinct_primes f hprime hinj hdvd with ⟨I, hIS, rfl⟩
    exact mem_image.mpr ⟨I, mem_powerset.mpr hIS, rfl⟩
  calc T.prod.divisors.card ≤ (S.powerset.image (fun I => ∏ x ∈ I, f x)).card :=
        card_le_card hsub
    _ ≤ S.powerset.card := card_image_le
    _ = 2 ^ S.card := card_powerset S
    _ = 2 ^ (k * r) := by
        simp only [S, card_univ, Fintype.card_prod, Fintype.card_fin]
        rw [mul_comm]

/-- Upper bound on consecutive divisor gaps sum `S(T.prod)` when `r = k!` and `2^(k*r) ≤ B`. -/
private lemma ScaleTower.consec_le {k B : ℕ} (hk : 4 ≤ k) (hB : 2 ^ (k * k.factorial) ≤ B)
    (T : ScaleTower k B k.factorial) :
    sumDivisorInvConsecutiveDifference T.prod ≤ (k : ℝ) + 2 := by
  let N : ℕ := T.prod
  let D : ℕ := k.factorial
  have hN_pos : 0 < N := T.prod_pos
  have hD_pos : 0 < D := Nat.factorial_pos k
  have hB_pos : 0 < B := lt_of_lt_of_le (Nat.pow_pos (by omega)) hB
  let f : Fin (N.divisors.card - 1) → ℝ := fun i =>
    ((1 : ℚ) : ℝ) / ((Nat.nth (· ∣ N) (i.1 + 1) : ℝ) - (Nat.nth (· ∣ N) i.1 : ℝ))
  have hf_eq : ∀ i : Fin (N.divisors.card - 1),
      f i = (1 : ℝ) / ((Nat.nth (· ∣ N) (i.1 + 1) - Nat.nth (· ∣ N) i.1 : ℕ) : ℝ) := by
    intro i
    have hlt : Nat.nth (· ∣ N) i.1 < Nat.nth (· ∣ N) (i.1 + 1) :=
      nth_dvd_strictMono hN_pos (Nat.lt_succ_self i.1) (by omega)
    exact rat_inv_sub_cast hlt
  -- Partition `univ : Finset (Fin (N.divisors.card - 1))` into 3 buckets.
  let P1 : Finset ℕ := (univ : Finset (Fin D × Fin k)).image
    (fun x => T.ms x.1 + (x.2.1 + 1) * D)
  let P2 : Finset ℕ := (univ : Finset (Fin D)).biUnion fun t =>
    (univ : Finset (Fin k)).powerset.image (fun I => ∏ j ∈ I, (T.ms t + (j.1 + 1) * D))
  let A₁ : Finset (Fin (N.divisors.card - 1)) :=
    univ.filter (fun i => Nat.nth (· ∣ N) i.1 ∈ P1 ∧ D ≤ Nat.nth (· ∣ N) (i.1 + 1) - Nat.nth (· ∣ N) i.1)
  let A₂ : Finset (Fin (N.divisors.card - 1)) :=
    univ.filter (fun i => Nat.nth (· ∣ N) i.1 ∈ P2 ∧ D ^ 2 ≤ Nat.nth (· ∣ N) (i.1 + 1) - Nat.nth (· ∣ N) i.1)
  let A₃ : Finset (Fin (N.divisors.card - 1)) :=
    univ.filter (fun i => B ≤ Nat.nth (· ∣ N) (i.1 + 1) - Nat.nth (· ∣ N) i.1)
  have hcover : (univ : Finset (Fin (N.divisors.card - 1))) ⊆ A₁ ∪ A₂ ∪ A₃ := by
    intro i _
    have hi_lt : i.1 < N.divisors.card := by omega
    have hi1_lt : i.1 + 1 < N.divisors.card := by omega
    have hd : Nat.nth (· ∣ N) i.1 ∣ N := (Nat.mem_divisors.mp (nth_dvd_mem_divisors hN_pos hi_lt)).1
    have hd' : Nat.nth (· ∣ N) (i.1 + 1) ∣ N := (Nat.mem_divisors.mp (nth_dvd_mem_divisors hN_pos hi1_lt)).1
    have hlt : Nat.nth (· ∣ N) i.1 < Nat.nth (· ∣ N) (i.1 + 1) :=
      nth_dvd_strictMono hN_pos (Nat.lt_succ_self i.1) hi1_lt
    rcases T.hgap _ _ hlt hd hd' with hB_le | ⟨t, I, J, _, _, h1, hd_eq, _, h1g, h2g⟩
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ i, hB_le⟩)
    · by_cases hs1 : I.card = 1
      · rcases Finset.card_eq_one.mp hs1 with ⟨j, rfl⟩
        simp only [prod_singleton] at hd_eq
        refine mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ i, ?_, h1g hs1⟩))
        exact mem_image.mpr ⟨(t, j), mem_univ _, hd_eq.symm⟩
      · have hs2 : 2 ≤ I.card := by omega
        refine mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ i, ?_, h2g hs2⟩))
        exact mem_biUnion.mpr ⟨t, mem_univ t, mem_image.mpr ⟨I, mem_powerset.mpr (subset_univ _), hd_eq.symm⟩⟩
  have hf_nn : ∀ i : Fin (N.divisors.card - 1), 0 ≤ f i := fun i => by
    rw [hf_eq i]; positivity
  have hsum_union_le : ∀ s₁ s₂ : Finset (Fin (N.divisors.card - 1)),
      ∑ i ∈ s₁ ∪ s₂, f i ≤ (∑ i ∈ s₁, f i) + ∑ i ∈ s₂, f i := fun s₁ s₂ => by
    have h1 := sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f)
    have h2 : 0 ≤ ∑ i ∈ s₁ ∩ s₂, f i := sum_nonneg fun i _ => hf_nn i
    linarith
  have hsum_le : sumDivisorInvConsecutiveDifference N ≤
      (∑ i ∈ A₁, f i) + (∑ i ∈ A₂, f i) + (∑ i ∈ A₃, f i) := by
    change ∑ i : Fin (N.divisors.card - 1), f i ≤ _
    calc ∑ i ∈ univ, f i ≤ ∑ i ∈ A₁ ∪ A₂ ∪ A₃, f i := sum_le_sum_of_subset_of_nonneg hcover fun i _ _ => hf_nn i
      _ ≤ (∑ i ∈ A₁ ∪ A₂, f i) + ∑ i ∈ A₃, f i := hsum_union_le (A₁ ∪ A₂) A₃
      _ ≤ (∑ i ∈ A₁, f i) + (∑ i ∈ A₂, f i) + ∑ i ∈ A₃, f i := by
          linarith [hsum_union_le A₁ A₂]
  have hnth_inj : Function.Injective (fun i : Fin (N.divisors.card - 1) => Nat.nth (· ∣ N) i.1) := by
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact ne_of_lt (nth_dvd_strictMono hN_pos hlt (by omega)) hab
    · exact ne_of_gt (nth_dvd_strictMono hN_pos hgt (by omega)) hab
  -- Bound ∑_{A₁} f i ≤ k
  have hA₁_card : A₁.card ≤ D * k := by
    have hsub : A₁.image (fun i => Nat.nth (· ∣ N) i.1) ⊆ P1 := by
      intro x hx
      rw [mem_image] at hx
      rcases hx with ⟨i, hi, rfl⟩
      exact (mem_filter.mp hi).2.1
    calc A₁.card = (A₁.image (fun i => Nat.nth (· ∣ N) i.1)).card :=
          (card_image_of_injective A₁ hnth_inj).symm
      _ ≤ P1.card := card_le_card hsub
      _ ≤ (univ : Finset (Fin D × Fin k)).card := card_image_le
      _ = D * k := by simp
  have hA₁_sum : ∑ i ∈ A₁, f i ≤ (k : ℝ) := by
    have hterm : ∀ i ∈ A₁, f i ≤ (1 : ℝ) / (D : ℝ) := by
      intro i hi
      rw [hf_eq i]
      exact one_div_le_one_div_of_le (Nat.cast_pos.mpr hD_pos) (by exact_mod_cast (mem_filter.mp hi).2.2)
    calc ∑ i ∈ A₁, f i ≤ ∑ _i ∈ A₁, ((1 : ℝ) / (D : ℝ)) := sum_le_sum hterm
      _ = (A₁.card : ℝ) * ((1 : ℝ) / (D : ℝ)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ((D * k : ℕ) : ℝ) * ((1 : ℝ) / (D : ℝ)) := by
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hA₁_card) (by positivity)
      _ = (k : ℝ) := by
          have hDne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
          push_cast; field_simp
  -- Bound ∑_{A₂} f i ≤ 1
  have hA₂_card : A₂.card ≤ D * 2 ^ k := by
    have hsub : A₂.image (fun i => Nat.nth (· ∣ N) i.1) ⊆ P2 := by
      intro x hx
      rw [mem_image] at hx
      rcases hx with ⟨i, hi, rfl⟩
      exact (mem_filter.mp hi).2.1
    calc A₂.card = (A₂.image (fun i => Nat.nth (· ∣ N) i.1)).card :=
          (card_image_of_injective A₂ hnth_inj).symm
      _ ≤ P2.card := card_le_card hsub
      _ ≤ ∑ t : Fin D, ((univ : Finset (Fin k)).powerset.image
            (fun I => ∏ j ∈ I, (T.ms t + (j.1 + 1) * D))).card := card_biUnion_le
      _ ≤ ∑ _t : Fin D, 2 ^ k := by
          refine sum_le_sum fun t _ => ?_
          calc ((univ : Finset (Fin k)).powerset.image _).card
              ≤ (univ : Finset (Fin k)).powerset.card := card_image_le
            _ = 2 ^ k := by simp
      _ = D * 2 ^ k := by simp
  have hA₂_sum : ∑ i ∈ A₂, f i ≤ 1 := by
    have hterm : ∀ i ∈ A₂, f i ≤ (1 : ℝ) / ((D ^ 2 : ℕ) : ℝ) := by
      intro i hi
      rw [hf_eq i]
      exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (pow_pos hD_pos 2))
        (by exact_mod_cast (mem_filter.mp hi).2.2)
    have h2k_le : D * 2 ^ k ≤ D ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul_left D (two_pow_le_factorial hk)
    calc ∑ i ∈ A₂, f i ≤ ∑ _i ∈ A₂, ((1 : ℝ) / ((D ^ 2 : ℕ) : ℝ)) := sum_le_sum hterm
      _ = (A₂.card : ℝ) * ((1 : ℝ) / ((D ^ 2 : ℕ) : ℝ)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ((D ^ 2 : ℕ) : ℝ) * ((1 : ℝ) / ((D ^ 2 : ℕ) : ℝ)) := by
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hA₂_card.trans h2k_le) (by positivity)
      _ = 1 := by
          have hD2ne : ((D ^ 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_pos hD_pos 2).ne'
          field_simp
  -- Bound ∑_{A₃} f i ≤ 1
  have hA₃_card : A₃.card ≤ B := by
    calc A₃.card ≤ (univ : Finset (Fin (N.divisors.card - 1))).card := card_le_univ _
      _ = N.divisors.card - 1 := by simp
      _ ≤ N.divisors.card := Nat.sub_le _ 1
      _ ≤ 2 ^ (k * D) := T.card_divisors_le
      _ ≤ B := hB
  have hA₃_sum : ∑ i ∈ A₃, f i ≤ 1 := by
    have hterm : ∀ i ∈ A₃, f i ≤ (1 : ℝ) / (B : ℝ) := by
      intro i hi
      rw [hf_eq i]
      exact one_div_le_one_div_of_le (Nat.cast_pos.mpr hB_pos) (by exact_mod_cast (mem_filter.mp hi).2)
    calc ∑ i ∈ A₃, f i ≤ ∑ _i ∈ A₃, ((1 : ℝ) / (B : ℝ)) := sum_le_sum hterm
      _ = (A₃.card : ℝ) * ((1 : ℝ) / (B : ℝ)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (B : ℝ) * ((1 : ℝ) / (B : ℝ)) := by
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hA₃_card) (by positivity)
      _ = 1 := by
          have hBne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB_pos.ne'
          field_simp
  linarith

/-- Lower bound on all-pairs divisor gaps sum `T(T.prod)` when `r = k!`. -/
private lemma ScaleTower.pairwise_ge {k B : ℕ} (hk : 4 ≤ k)
    (T : ScaleTower k B k.factorial) :
    (k : ℝ) * (∑ d ∈ range (k - 1), (1 : ℝ) / ((d + 1 : ℕ) : ℝ)) - (k : ℝ) ≤
      sumDivisorInvPairwiseDifference T.prod := by
  let N : ℕ := T.prod
  let D : ℕ := k.factorial
  have hN_pos : 0 < N := T.prod_pos
  have hD_pos : 0 < D := Nat.factorial_pos k
  -- Rewrite the double sum over all pairs `(i, j)` with `i < j < N.divisors.card`.
  let Pairs : Finset (Fin N.divisors.card × Fin N.divisors.card) :=
    (univ ×ˢ univ).filter (fun p => p.1 < p.2)
  let g : Fin N.divisors.card × Fin N.divisors.card → ℝ := fun p =>
    ((1 : ℚ) : ℝ) / ((Nat.nth (· ∣ N) p.2.1 : ℝ) - (Nat.nth (· ∣ N) p.1.1 : ℝ))
  have hsum_eq : sumDivisorInvPairwiseDifference N = ∑ p ∈ Pairs, g p := by
    unfold sumDivisorInvPairwiseDifference
    have hbij : (∑ j : Fin N.divisors.card, ∑ i : Fin j.1,
        ((1 : ℚ) : ℝ) / ((Nat.nth (· ∣ N) j.1 : ℝ) - (Nat.nth (· ∣ N) i.1 : ℝ))) =
        ∑ j : Fin N.divisors.card, ∑ i ∈ univ.filter (fun i : Fin N.divisors.card => i < j),
          g (i, j) := by
      refine sum_congr rfl fun j _ => ?_
      refine sum_bij (fun i _ => (⟨i.1, lt_trans i.2 j.2⟩ : Fin N.divisors.card)) ?_ ?_ ?_ ?_
      · intro i _; exact mem_filter.mpr ⟨mem_univ _, i.2⟩
      · intro a _ b _ hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
      · intro i hi
        have hij : i.1 < j.1 := (mem_filter.mp hi).2
        exact ⟨⟨i.1, hij⟩, mem_univ _, Fin.ext rfl⟩
      · intro i _; rfl
    rw [hbij]
    calc ∑ j : Fin N.divisors.card, ∑ i ∈ univ.filter (fun i : Fin N.divisors.card => i < j), g (i, j)
        = ∑ j : Fin N.divisors.card, ∑ i : Fin N.divisors.card, if i < j then g (i, j) else 0 := by
          refine sum_congr rfl fun j _ => ?_
          rw [← sum_filter]
      _ = ∑ i : Fin N.divisors.card, ∑ j : Fin N.divisors.card, if i < j then g (i, j) else 0 :=
          sum_comm
      _ = ∑ p ∈ (univ : Finset (Fin N.divisors.card)) ×ˢ univ, if p.1 < p.2 then g p else 0 :=
          (sum_product univ univ (fun p => if p.1 < p.2 then g p else 0)).symm
      _ = ∑ p ∈ Pairs, g p := by rw [← sum_filter]
  -- Embed `(t, (i, j))` with `t : Fin D`, `i < j < k` into `Pairs`.
  have hp_mem : ∀ (t : Fin D) (j : Fin k), T.ms t + (j.1 + 1) * D ∈ N.divisors := fun t j => by
    rw [Nat.mem_divisors]
    refine ⟨?_, hN_pos.ne'⟩
    show T.ms t + (j.1 + 1) * D ∣ ∏ t' : Fin D, ∏ j' : Fin k, (T.ms t' + (j'.1 + 1) * D)
    exact (Finset.dvd_prod_of_mem (fun j' : Fin k => T.ms t + (j'.1 + 1) * D) (mem_univ j)).trans
      (Finset.dvd_prod_of_mem (fun t' : Fin D => ∏ j' : Fin k, (T.ms t' + (j'.1 + 1) * D)) (mem_univ t))
  let idxOf : Fin D → Fin k → Fin N.divisors.card := fun t j =>
    (exists_nth_eq_of_mem_divisors hN_pos (hp_mem t j)).choose
  have hidx_spec : ∀ t j, Nat.nth (· ∣ N) (idxOf t j).1 = T.ms t + (j.1 + 1) * D := fun t j =>
    (exists_nth_eq_of_mem_divisors hN_pos (hp_mem t j)).choose_spec
  let Kpairs : Finset (Fin k × Fin k) := (univ ×ˢ univ).filter (fun q => q.1 < q.2)
  let emb : Fin D × (Fin k × Fin k) → Fin N.divisors.card × Fin N.divisors.card :=
    fun x => (idxOf x.1 x.2.1, idxOf x.1 x.2.2)
  have hemb_mem : ∀ x ∈ (univ : Finset (Fin D)) ×ˢ Kpairs, emb x ∈ Pairs := by
    intro ⟨t, i, j⟩ hx
    have hij : i < j := (mem_filter.mp (mem_product.mp hx).2).2
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, ?_⟩
    by_contra hge
    push Not at hge
    dsimp only [emb] at hge
    have h1 : Nat.nth (· ∣ N) (idxOf t j).1 ≤ Nat.nth (· ∣ N) (idxOf t i).1 := by
      rcases eq_or_lt_of_le hge with heq | hlt
      · rw [heq]
      · exact le_of_lt (nth_dvd_strictMono hN_pos hlt (idxOf t i).2)
    rw [hidx_spec t j, hidx_spec t i] at h1
    have : (i.1 + 1) * D < (j.1 + 1) * D := Nat.mul_lt_mul_of_pos_right (by omega) hD_pos
    omega
  have hemb_inj : Set.InjOn emb ↑((univ : Finset (Fin D)) ×ˢ Kpairs) := by
    intro ⟨t₁, i₁, j₁⟩ _ ⟨t₂, i₂, j₂⟩ _ hab
    simp only [emb, Prod.mk.injEq] at hab
    have h1 : T.ms t₁ + (i₁.1 + 1) * D = T.ms t₂ + (i₂.1 + 1) * D := by
      rw [← hidx_spec t₁ i₁, ← hidx_spec t₂ i₂, hab.1]
    have h2 : T.ms t₁ + (j₁.1 + 1) * D = T.ms t₂ + (j₂.1 + 1) * D := by
      rw [← hidx_spec t₁ j₁, ← hidx_spec t₂ j₂, hab.2]
    have ht : t₁ = t₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hsep := T.hsep t₁ t₂ hlt
        have hle : (i₁.1 + 1) * k.factorial ≤ k * k.factorial := Nat.mul_le_mul_right _ i₁.2
        dsimp only [D] at h1
        omega
      · have hsep := T.hsep t₂ t₁ hgt
        have hle : (i₂.1 + 1) * k.factorial ≤ k * k.factorial := Nat.mul_le_mul_right _ i₂.2
        dsimp only [D] at h1
        omega
    subst ht
    have hi : i₁ = i₂ := Fin.ext (by
      have := Nat.eq_of_mul_eq_mul_right hD_pos (show (i₁.1 + 1) * D = (i₂.1 + 1) * D by omega)
      omega)
    have hj : j₁ = j₂ := Fin.ext (by
      have := Nat.eq_of_mul_eq_mul_right hD_pos (show (j₁.1 + 1) * D = (j₂.1 + 1) * D by omega)
      omega)
    exact Prod.ext rfl (Prod.ext hi hj)
  have hg_nn : ∀ p ∈ Pairs, 0 ≤ g p := fun p hp => by
    have hlt : Nat.nth (· ∣ N) p.1.1 < Nat.nth (· ∣ N) p.2.1 :=
      nth_dvd_strictMono hN_pos (mem_filter.mp hp).2 p.2.2
    rw [show g p = (1 : ℝ) / ((Nat.nth (· ∣ N) p.2.1 - Nat.nth (· ∣ N) p.1.1 : ℕ) : ℝ) from
      rat_inv_sub_cast hlt]
    positivity
  have hlow1 : ∑ x ∈ (univ : Finset (Fin D)) ×ˢ Kpairs, g (emb x) ≤ ∑ p ∈ Pairs, g p := by
    rw [← sum_image hemb_inj]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun p hp _ => hg_nn p hp)
    intro p hp
    rw [mem_image] at hp
    rcases hp with ⟨x, hx, rfl⟩
    exact hemb_mem x hx
  have hlow2 : ∑ x ∈ (univ : Finset (Fin D)) ×ˢ Kpairs, g (emb x) =
      ∑ q ∈ Kpairs, (1 : ℝ) / ((q.2.1 - q.1.1 : ℕ) : ℝ) := by
    rw [sum_product]
    have hinner : ∀ t : Fin D, ∑ q ∈ Kpairs, g (emb (t, q)) =
        ((1 : ℝ) / (D : ℝ)) * ∑ q ∈ Kpairs, (1 : ℝ) / ((q.2.1 - q.1.1 : ℕ) : ℝ) := by
      intro t
      rw [mul_sum]
      refine sum_congr rfl fun q hq => ?_
      have hqlt : q.1.1 < q.2.1 := (mem_filter.mp hq).2
      have hlt : Nat.nth (· ∣ N) (idxOf t q.1).1 < Nat.nth (· ∣ N) (idxOf t q.2).1 := by
        rw [hidx_spec, hidx_spec]
        have := Nat.mul_lt_mul_of_pos_right (show q.1.1 + 1 < q.2.1 + 1 by omega) hD_pos
        omega
      change ((1 : ℚ) : ℝ) / ((Nat.nth (· ∣ N) (idxOf t q.2).1 : ℝ) - (Nat.nth (· ∣ N) (idxOf t q.1).1 : ℝ)) = _
      rw [rat_inv_sub_cast hlt, hidx_spec, hidx_spec]
      have hsub : T.ms t + (q.2.1 + 1) * D - (T.ms t + (q.1.1 + 1) * D) = (q.2.1 - q.1.1) * D := by
        rw [Nat.add_sub_add_left, ← Nat.sub_mul]
        congr 1; omega
      rw [hsub]
      push_cast
      ring
    simp_rw [hinner]
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hDne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
    field_simp
  -- Evaluate `∑ q ∈ Kpairs, 1 / (q.2 - q.1) = ∑ d ∈ range (k - 1), (k - (d + 1)) / (d + 1)`.
  have hKpairs_eval : ∑ q ∈ Kpairs, (1 : ℝ) / ((q.2.1 - q.1.1 : ℕ) : ℝ) =
      (k : ℝ) * (∑ d ∈ range (k - 1), (1 : ℝ) / ((d + 1 : ℕ) : ℝ)) - ((k - 1 : ℕ) : ℝ) := by
    have hfiber : ∑ q ∈ Kpairs, (1 : ℝ) / ((q.2.1 - q.1.1 : ℕ) : ℝ) =
        ∑ d ∈ range (k - 1), ∑ q ∈ Kpairs.filter (fun q => q.2.1 - q.1.1 = d + 1),
          (1 : ℝ) / ((q.2.1 - q.1.1 : ℕ) : ℝ) := by
      rw [← sum_fiberwise_of_maps_to (g := fun q : Fin k × Fin k => q.2.1 - q.1.1 - 1)
          (t := range (k - 1))]
      · refine sum_congr rfl fun d _ => ?_
        congr 1
        ext q
        simp only [mem_filter, Kpairs]
        constructor
        · rintro ⟨⟨hq1, hq2⟩, heq⟩
          exact ⟨⟨hq1, hq2⟩, by omega⟩
        · rintro ⟨⟨hq1, hq2⟩, heq⟩
          exact ⟨⟨hq1, hq2⟩, by omega⟩
      · intro q hq
        rw [mem_range]
        have hqlt : q.1.1 < q.2.1 := (mem_filter.mp hq).2
        have hq2 : q.2.1 < k := q.2.2
        omega
    rw [hfiber]
    have hcard_fiber : ∀ d ∈ range (k - 1),
        (Kpairs.filter (fun q => q.2.1 - q.1.1 = d + 1)).card = k - (d + 1) := by
      intro d hd
      rw [mem_range] at hd
      rw [← card_range (k - (d + 1))]
      refine card_bij (fun q _ => q.1.1) ?_ ?_ ?_
      · intro q hq
        rw [mem_filter] at hq
        rw [mem_range]
        have hq2 : q.2.1 < k := q.2.2
        omega
      · intro a ha b hb heq
        rw [mem_filter] at ha hb
        have ha1 : a.1.1 < a.2.1 := (mem_filter.mp ha.1).2
        have hb1 : b.1.1 < b.2.1 := (mem_filter.mp hb.1).2
        exact Prod.ext (Fin.ext heq) (Fin.ext (by omega))
      · intro i hi
        rw [mem_range] at hi
        refine ⟨(⟨i, by omega⟩, ⟨i + (d + 1), by omega⟩), ?_, rfl⟩
        rw [mem_filter]
        refine ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, by show i < i + (d + 1); omega⟩, ?_⟩
        show i + (d + 1) - i = d + 1
        omega
    have hsum_d : ∑ d ∈ range (k - 1), ∑ q ∈ Kpairs.filter (fun q => q.2.1 - q.1.1 = d + 1),
          (1 : ℝ) / ((q.2.1 - q.1.1 : ℕ) : ℝ) =
        ∑ d ∈ range (k - 1), (((k : ℝ) / ((d + 1 : ℕ) : ℝ)) - 1) := by
      refine sum_congr rfl fun d hd => ?_
      have hcongr : ∑ q ∈ Kpairs.filter (fun q => q.2.1 - q.1.1 = d + 1),
            (1 : ℝ) / ((q.2.1 - q.1.1 : ℕ) : ℝ) =
          ∑ _q ∈ Kpairs.filter (fun q => q.2.1 - q.1.1 = d + 1),
            (1 : ℝ) / ((d + 1 : ℕ) : ℝ) := by
        refine sum_congr rfl fun q hq => ?_
        rw [(mem_filter.mp hq).2]
      rw [hcongr, sum_const, nsmul_eq_mul, hcard_fiber d hd]
      have hd_lt : d + 1 ≤ k := by rw [mem_range] at hd; omega
      rw [Nat.cast_sub hd_lt]
      have hd_ne : ((d + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
      field_simp
    rw [hsum_d, sum_sub_distrib, mul_sum]
    simp only [sum_const, card_range, nsmul_eq_mul, mul_one, mul_one_div]
  have hk1_le : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
  rw [hsum_eq]
  linarith [hlow1, hlow2, hKpairs_eval]

end TaoProof

/--
In September 2025, Terence Tao gave a conditional _negative_ answer to Erdős problem 884,
disproving it under the assumption of the *qualitative Hardy–Littlewood prime tuples
conjecture*, see Conjecture 1.1 and Theorem 1.1 of
[Tao25](https://terrytao.wordpress.com/wp-content/uploads/2025/09/erdos-884.pdf).
-/
theorem erdos_884_false_of_hardy_littlewood
    (hHL : ∀ H : Finset ℤ, (∀ p : ℕ, p.Prime → ∃ a : ℤ, ∀ h ∈ H, ¬ (p : ℤ) ∣ a + h) →
      {n : ℕ | ∀ h ∈ H, Prime ((n : ℤ) + h)}.Infinite) :
    ¬Erdos884Prop := by
  intro hO
  rw [Erdos884Prop, Asymptotics.isBigO_iff] at hO
  rcases hO with ⟨C, hEv⟩
  rw [Filter.eventually_atTop] at hEv
  rcases hEv with ⟨N₀, hN₀⟩
  set C' : ℝ := max C 1
  have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hC_le : C ≤ C' := le_max_left C 1
  -- Pick `k ≥ 4` such that `∑ d ∈ range (k - 1), 1 / (d + 1) > 2 * C' + 1`.
  have htend := Real.tendsto_sum_range_one_div_nat_succ_atTop
  rw [Filter.tendsto_atTop_atTop] at htend
  rcases htend (2 * C' + 2) with ⟨K, hK⟩
  let k : ℕ := max 4 (K + 1)
  have hk4 : 4 ≤ k := le_max_left 4 (K + 1)
  have hkK : K ≤ k - 1 := by omega
  have hharm : 2 * C' + 2 ≤ ∑ d ∈ Finset.range (k - 1), (1 : ℝ) / ((d + 1 : ℕ) : ℝ) := by
    have := hK (k - 1) hkK
    simpa only [Nat.cast_add, Nat.cast_one] using this
  let B : ℕ := max (max N₀ 1) (2 ^ (k * k.factorial))
  have hB1 : 1 ≤ B := le_trans (le_max_right N₀ 1) (le_max_left _ _)
  have hBN₀ : N₀ ≤ B := le_trans (le_max_left N₀ 1) (le_max_left _ _)
  have hBpow : 2 ^ (k * k.factorial) ≤ B := le_max_right _ _
  rcases TaoProof.exists_scaleTower hHL hk4 hB1 k.factorial with ⟨T⟩
  set N : ℕ := T.prod
  have hN_ge : N₀ ≤ N := by
    have hDpos : 0 < k.factorial := Nat.factorial_pos k
    have h1 : T.ms ⟨0, hDpos⟩ + (0 + 1) * k.factorial ∣ N := by
      show _ ∣ ∏ t : Fin k.factorial, ∏ j : Fin k, (T.ms t + (j.1 + 1) * k.factorial)
      exact (Finset.dvd_prod_of_mem (fun j : Fin k => T.ms ⟨0, hDpos⟩ + (j.1 + 1) * k.factorial)
        (Finset.mem_univ (⟨0, by omega⟩ : Fin k))).trans
        (Finset.dvd_prod_of_mem (fun t : Fin k.factorial => ∏ j : Fin k, (T.ms t + (j.1 + 1) * k.factorial))
          (Finset.mem_univ (⟨0, hDpos⟩ : Fin k.factorial)))
    have hle : T.ms ⟨0, hDpos⟩ + (0 + 1) * k.factorial ≤ N := Nat.le_of_dvd T.prod_pos h1
    have := T.hm_ge ⟨0, hDpos⟩
    omega
  have hbound := hN₀ N hN_ge
  have hT_ge := TaoProof.ScaleTower.pairwise_ge hk4 T
  have hS_le := TaoProof.ScaleTower.consec_le hk4 hBpow T
  have hT_nn : 0 ≤ sumDivisorInvPairwiseDifference N := by
    unfold sumDivisorInvPairwiseDifference
    refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => ?_
    have hlt : Nat.nth (· ∣ N) i.1 < Nat.nth (· ∣ N) j.1 :=
      TaoProof.nth_dvd_strictMono T.prod_pos i.2 j.2
    rw [TaoProof.rat_inv_sub_cast hlt]
    positivity
  have hS_nn : 0 ≤ sumDivisorInvConsecutiveDifference N := by
    unfold sumDivisorInvConsecutiveDifference
    refine Finset.sum_nonneg fun i _ => ?_
    have hlt : Nat.nth (· ∣ N) i.1 < Nat.nth (· ∣ N) (i.1 + 1) :=
      TaoProof.nth_dvd_strictMono T.prod_pos (Nat.lt_succ_self i.1) (by omega)
    rw [TaoProof.rat_inv_sub_cast hlt]
    positivity
  have hnorm_lhs : ‖sumDivisorInvPairwiseDifference N‖ = sumDivisorInvPairwiseDifference N :=
    Real.norm_of_nonneg hT_nn
  have hnorm_rhs : ‖(1 + sumDivisorInvConsecutiveDifference) N‖ =
      1 + sumDivisorInvConsecutiveDifference N := by
    change ‖(1 : ℝ) + sumDivisorInvConsecutiveDifference N‖ = _
    exact Real.norm_of_nonneg (by linarith)
  rw [hnorm_lhs, hnorm_rhs] at hbound
  have hk_r : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
  have h1S_le : 1 + sumDivisorInvConsecutiveDifference N ≤ 2 * (k : ℝ) := by linarith
  have hCbound : C * (1 + sumDivisorInvConsecutiveDifference N) ≤ C' * (2 * (k : ℝ)) := by
    calc C * (1 + sumDivisorInvConsecutiveDifference N)
        ≤ C' * (1 + sumDivisorInvConsecutiveDifference N) :=
          mul_le_mul_of_nonneg_right hC_le (by linarith)
      _ ≤ C' * (2 * (k : ℝ)) := mul_le_mul_of_nonneg_left h1S_le (le_of_lt hC'_pos)
  have hT_gt : C' * (2 * (k : ℝ)) < sumDivisorInvPairwiseDifference N := by
    nlinarith
  linarith

end Erdos884
