import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H1_R1

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R2.H1.R1.H1.R1

Class z = 5, odd e >= 41, a % 4 = 2, with 3, 7, 13, 19 | n.
Forces two further primes: 31 | n and 37 | n.

Method: the Graham-weight chain engine of the parent file, run on P minus {3}, with
sharper leaf tails for the leaves q + 1 = 2^k * 5^j:
- j = 1: k <= 7 gives only 19 and 79, tail from k >= 8 is at most 640/638;
- j = 2: k <= 8 gives only 199, tail from k >= 9 is at most 6400/6398;
- j = 3: k <= 5 gives only 499 and 1999, tail from k >= 6 is at most 4000/3998;
- j >= 4: box bound 625/622.
With these tails, deleting the Mersenne leaf 31 drops the total weight to about 1.94988 < 2,
and deleting 37 (so that the chain weight of 19 falls to (20/19)(152/150)) drops it to
about 1.99668 < 2. Both contradict the weight inequality for a >= 20.
Then the class is split on the leaf 79 (the one prime the weights cannot force: 2.00284):
- H1: 31, 37 | n and 79 | n;
- H2: 31, 37 | n and 79 does not divide n. In this branch the weight is so close to 2 that
  deleting the Mersenne leaf 127 (about 1.98198) or the leaf 199 (about 1.98281) is fatal,
  so 127 | n and 199 | n are forced as well.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H1_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H1_R1 hiding H1 H2 main
open scoped BigOperators

-- H1: z = 5, odd e >= 41, a % 4 = 2, forced primes 3, 7, 13, 19, 31, 37 | n, branch 79 | n.
-- H2: same class, branch 79 not dividing n, where 127 | n and 199 | n are forced too.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) →
    Odd (n.factorization 5) →
    41 ≤ n.factorization 5 →
    (∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
      n.factorization 5 % (2 * d) ≠ d) →
    padicValNat 2 n % 4 = 2 →
    3 ∣ n → 7 ∣ n → 13 ∣ n → 19 ∣ n → 31 ∣ n → 37 ∣ n → 79 ∣ n →
    (∀ d w : ℕ, 0 < d → Odd w → n.factorization 5 = d * w →
      Nat.Coprime w (1 + 5 ^ d) ∧ ∀ b : ℕ, b ∣ 2 ^ (n.factorization 2) + 1 → ∀ F : Finset ℕ,
      (∀ p ∈ F, (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 5 ∧ r ∣ (b * (1 + 5 ^ d)) ∧
        Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ 5 ∧ y ∣ x + 1) r p)) →
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → ¬ q * q ∣ b * (1 + 5 ^ d) * ∏ p ∈ F, (p + 1)) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) →
    Odd (n.factorization 5) →
    41 ≤ n.factorization 5 →
    (∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
      n.factorization 5 % (2 * d) ≠ d) →
    padicValNat 2 n % 4 = 2 →
    3 ∣ n → 7 ∣ n → 13 ∣ n → 19 ∣ n → 31 ∣ n → 37 ∣ n → ¬ 79 ∣ n → 127 ∣ n → 199 ∣ n →
    (∀ d w : ℕ, 0 < d → Odd w → n.factorization 5 = d * w →
      Nat.Coprime w (1 + 5 ^ d) ∧ ∀ b : ℕ, b ∣ 2 ^ (n.factorization 2) + 1 → ∀ F : Finset ℕ,
      (∀ p ∈ F, (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 5 ∧ r ∣ (b * (1 + 5 ^ d)) ∧
        Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ 5 ∧ y ∣ x + 1) r p)) →
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → ¬ q * q ∣ b * (1 + 5 ^ d) * ∏ p ∈ F, (p + 1)) →
    padicValNat 2 n ≤ A

-- Weight kill for z = 5; a flag exN says that the prime N is absent from P.
set_option maxHeartbeats 1600000 in
theorem z5_kill2 {m e : ℕ} {P : Finset ℕ}
    (hm20 : 20 ≤ m) (heo : Odd e) (he41 : 41 ≤ e) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5P : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p)
    (ex31 ex37 ex79 ex127 ex199 : Bool)
    (h31x : ex31 = true → 31 ∉ P \ {3}) (h37x : ex37 = true → 37 ∉ P \ {3})
    (h79x : ex79 = true → 79 ∉ P \ {3}) (h127x : ex127 = true → 127 ∉ P \ {3})
    (h199x : ex199 = true → 199 ∉ P \ {3})
    (hnum : (1 + 1 / (2 : ℚ) ^ 20) * (((1 + 5 ^ 41 : ℕ) : ℚ) / ((5 ^ 41 : ℕ) : ℚ) * (4 / 3)) *
      ((((832 / 663) * (if ex31 then (1 : ℚ) else 15616 / 14823) *
          (if ex127 then (1 : ℚ) else 12192 / 12065)) * (2048 / 2047)) *
       (((if ex37 then (20 / 19) * (152 / 150) else (20 / 19) * ((38 / 37) * ((74 / 73) * (1460 / 1458)))) *
          (if ex79 then (1 : ℚ) else 80 / 78) * (640 / 638)) * (((if ex199 then (1 : ℚ) else 200 / 198) * (6400 / 6398)) *
        (((500 / 498) * (2000 / 1998) * (4000 / 3998)) * (625 / 622))))) < 2) : False := by
  have hz : Nat.Prime 5 := Nat.prime_five
  have : Fact (Nat.Prime 5) := ⟨hz⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨S1, S2, -, -, -, -, S7, S8⟩ := facts hP (prime_dvd_prime_pow hz) E
  have h3z : 3 ∣ 1 + 5 ^ e := (by norm_num : 3 ∣ 1 + 5).trans (one_add_dvd_odd_pow heo)
  have h3P : 3 ∈ P := S7 3 Nat.prime_three (by norm_num) (by decide) h3z
  have hno3 : ∀ q ∈ P, ¬ 3 ∣ q + 1 := fun q hq => S8 3 Nat.prime_three (by norm_num) (by decide) h3z q hq
  have hFP : ({3} : Finset ℕ) ⊆ P := Finset.singleton_subset_iff.mpr h3P
  have hE' := strip_subset_z hFP E
  have hP' : ∀ p ∈ P \ {3}, p.Prime ∧ p ≠ 2 := fun p hp => hP p (Finset.mem_sdiff.mp hp).1
  have hK0 : 0 < 5 ^ e * ∏ p ∈ ({3} : Finset ℕ), p := by rw [Finset.prod_singleton]; positivity
  have hbase : (((1 + 5 ^ e) * ∏ p ∈ ({3} : Finset ℕ), (p + 1) : ℕ) : ℚ) /
      ((5 ^ e * ∏ p ∈ ({3} : Finset ℕ), p : ℕ) : ℚ) ≤ ((1 + 5 ^ 41 : ℕ) : ℚ) / ((5 ^ 41 : ℕ) : ℚ) * (4 / 3) := by
    simp only [Finset.prod_singleton]
    have h1 := one_add_pow_ratio_le (z := 5) (by norm_num) he41
    have hL : (((1 + 5 ^ e) * 4 : ℕ) : ℚ) / ((5 ^ e * 3 : ℕ) : ℚ) =
        (((1 + 5 ^ e : ℕ) : ℚ) / ((5 ^ e : ℕ) : ℚ)) * (4 / 3) := by push_cast; ring
    rw [hL]; exact mul_le_mul_of_nonneg_right h1 (by norm_num)
  let b73 : ℚ := (74 / 73) * (1460 / 1458)
  let b37 : ℚ := (38 / 37) * b73
  let b19 : ℚ := (20 / 19) * b37
  let b13 : ℚ := (14 / 13) * (104 / 102)
  let b7v : ℚ := (8 / 7) * b13
  let b19v : ℚ := if ex37 then (20 / 19) * (152 / 150) else b19
  let b61 : ℚ := (62 / 61) * (488 / 486)
  let b31 : ℚ := (32 / 31) * b61
  let b127 : ℚ := (128 / 127) * (762 / 760)
  let β : ℕ → ℚ := fun x =>
    if x = 7 then b7v else if x = 13 then b13 else if x = 31 then b31
    else if x = 61 then b61 else if x = 127 then b127
    else if x = 19 then b19v else if x = 37 then b37 else if x = 73 then b73
    else ((x : ℚ) + 1) / ((x : ℚ) - 1)
  have hBd : ∀ p ∈ P \ {3}, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e1 : p = 7; · subst e1; simp only [β]; norm_num [b7v, b13]
    by_cases e2 : p = 13; · subst e2; simp only [β]; norm_num [b13]
    by_cases e3 : p = 31; · subst e3; simp only [β]; norm_num [b31, b61]
    by_cases e4 : p = 61; · subst e4; simp only [β]; norm_num [b61]
    by_cases e5 : p = 127; · subst e5; simp only [β]; norm_num [b127]
    by_cases e6 : p = 19; · subst e6; simp only [β]; cases ex37 <;> norm_num [b19v, b19, b37, b73]
    by_cases e7 : p = 37; · subst e7; simp only [β]; norm_num [b37, b73]
    by_cases e8 : p = 73; · subst e8; simp only [β]; norm_num [b73]
    simp only [β, if_neg e1, if_neg e2, if_neg e3, if_neg e4, if_neg e5, if_neg e6, if_neg e7, if_neg e8]
    exact ⟨one_add_le_B (hP' p hp).1.two_le, le_refl _⟩
  have h4β : ∀ p ∈ P \ {3}, ∀ c ∈ P \ {3}, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ insert 5 ({3} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hmin hne
    have hpp := (hP' p hp).1; have hwp := (hBd p hp).2
    have h3p := hno3 p (Finset.mem_sdiff.mp hp).1
    have hspec : c = 7 ∨ c = 13 ∨ c = 31 ∨ c = 61 ∨ c = 127 ∨ c = 19 ∨ c = 37 ∨ c = 73 := by
      by_contra hnot; push Not at hnot
      obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := hnot
      exact hne (by simp only [β, if_neg c1, if_neg c2, if_neg c3, if_neg c4, if_neg c5, if_neg c6, if_neg c7, if_neg c8])
    rcases hspec with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show β 7 = b7v by simp [β]]
      have h7next : p = 13 ∨ 97 ≤ p := by
        by_contra h; push Not at h; obtain ⟨h13, hlt⟩ := h
        have hev : 2 ∣ p + 1 := even_iff_two_dvd.mp (hpp.odd_of_ne_two (hP' p hp).2).add_one
        obtain ⟨k, hk⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) hev hd
        have hk0 : 1 ≤ k := by omega
        have hk6 : k ≤ 6 := by omega
        have hpv : p = 14 * k - 1 := by omega
        rw [hpv] at hpp h13; rw [hk] at h3p
        interval_cases k <;> first | (exact h13 rfl) | (exact h3p (by decide)) | (norm_num at hpp; done)
      rcases h7next with rfl | hfar
      · rw [show β 13 = b13 by simp [β]]; norm_num [b7v, b13]
      · exact far_step (c := 7) (N := 97) (by norm_num) hfar hwp (by norm_num [b7v, b13])
    · rw [show β 13 = b13 by simp [β]]
      have h13next : 103 ≤ p := by
        by_contra h; push Not at h
        have hev : 2 ∣ p + 1 := even_iff_two_dvd.mp (hpp.odd_of_ne_two (hP' p hp).2).add_one
        obtain ⟨k, hk⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) hev hd
        have hk0 : 1 ≤ k := by omega
        have hk3 : k ≤ 3 := by omega
        have hpv : p = 26 * k - 1 := by omega
        rw [hpv] at hpp; rw [hk] at h3p
        interval_cases k <;> first | (exact h3p (by decide)) | (norm_num at hpp; done)
      exact far_step (c := 13) (N := 103) (by norm_num) h13next hwp (by norm_num [b13])
    · rw [show β 31 = b31 by simp [β]]
      have h31next : p = 61 ∨ 433 ≤ p := by
        by_contra h; push Not at h; obtain ⟨h61, hlt⟩ := h
        have hev : 2 ∣ p + 1 := even_iff_two_dvd.mp (hpp.odd_of_ne_two (hP' p hp).2).add_one
        obtain ⟨k, hk⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) hev hd
        have hk0 : 1 ≤ k := by omega
        have hk6 : k ≤ 6 := by omega
        have hpv : p = 62 * k - 1 := by omega
        rw [hpv] at hpp h61; rw [hk] at h3p
        interval_cases k <;> first | (exact h61 rfl) | (exact h3p (by decide)) | (norm_num at hpp; done)
      rcases h31next with rfl | hfar
      · rw [show β 61 = b61 by simp [β]]; norm_num [b31, b61]
      · exact far_step (c := 31) (N := 433) (by norm_num) hfar hwp (by norm_num [b31, b61])
    · rw [show β 61 = b61 by simp [β]]
      have h61next : 487 ≤ p := by
        by_contra h; push Not at h
        have hev : 2 ∣ p + 1 := even_iff_two_dvd.mp (hpp.odd_of_ne_two (hP' p hp).2).add_one
        obtain ⟨k, hk⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) hev hd
        have hk0 : 1 ≤ k := by omega
        have hk3 : k ≤ 3 := by omega
        have hpv : p = 122 * k - 1 := by omega
        rw [hpv] at hpp; rw [hk] at h3p
        interval_cases k <;> first | (exact h3p (by decide)) | (norm_num at hpp; done)
      exact far_step (c := 61) (N := 487) (by norm_num) h61next hwp (by norm_num [b61])
    · rw [show β 127 = b127 by simp [β]]
      exact far_step (c := 127) (N := 761) (by norm_num) (nx127_no35 hpp hd) hwp (by norm_num [b127])
    · rw [show β 19 = b19v by simp [β]]
      rcases nx19_no3 hpp hd h3p with rfl | hfar
      · cases hex37 : ex37
        · rw [show β 37 = b37 by simp [β]]; simp [b19v, hex37]; norm_num [b19, b37, b73]
        · exact absurd hp (h37x hex37)
      · cases ex37 <;> exact far_step (c := 19) (N := 151) (by norm_num) hfar hwp (by norm_num [b19v, b19, b37, b73])
    · rw [show β 37 = b37 by simp [β]]
      rcases nx37_no3 hpp hd h3p with rfl | hfar
      · rw [show β 73 = b73 by simp [β]]; norm_num [b37, b73]
      · exact far_step (c := 37) (N := 369) (by norm_num) hfar hwp (by norm_num [b37, b73])
    · rw [show β 73 = b73 by simp [β]]
      have h73next : 1459 ≤ p := by
        by_contra h; push Not at h
        have hev : 2 ∣ p + 1 := even_iff_two_dvd.mp (hpp.odd_of_ne_two (hP' p hp).2).add_one
        obtain ⟨k, hk⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) hev hd
        have hk0 : 1 ≤ k := by omega
        have hk9 : k ≤ 9 := by omega
        have hpv : p = 146 * k - 1 := by omega
        have hno7 : ¬ 7 ∣ p + 1 := fun hd7 => by
          have := hmin 7 (by norm_num) (by norm_num) (by decide) hd7; omega
        rw [hpv] at hpp; rw [hk] at h3p hno7
        interval_cases k <;> first | (exact h3p (by decide)) | (exact hno7 (by decide)) | (norm_num at hpp; done)
      exact far_step (c := 73) (N := 1459) (by norm_num) h73next hwp (by norm_num [b73])
  obtain ⟨L, hLP', hLleaf, hmain⟩ := master_gen hP' (hK_strip_z hz (by simp; norm_num)) hK0 hE' β hBd h4β
  have hleaf5 : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 5 := by
    intro q hq c hc h2 hd
    rcases Finset.mem_insert.mp (hLleaf q hq c hc h2 hd) with rfl | hc3
    · rfl
    · rw [Finset.mem_singleton.mp hc3] at hd; exact absurd hd (hno3 q (Finset.mem_sdiff.mp (hLP' hq)).1)
  have hpos : ∀ x ∈ L, 0 < β x := fun x hx => lt_of_lt_of_le (by positivity) (hBd x (hLP' hx)).1
  let w31 : ℚ := if ex31 then 1 else 15616 / 14823
  have hw31 : 1 ≤ w31 ∧ w31 ≤ 32 / 30 := by cases ex31 <;> norm_num [w31]
  let w127 : ℚ := if ex127 then 1 else 12192 / 12065
  have hw127 : 1 ≤ w127 ∧ w127 ≤ 128 / 126 := by cases ex127 <;> norm_num [w127]
  let β' : ℕ → ℚ := fun x => if x = 3 then 1 else if x = 31 then w31 else if x = 127 then w127 else β x
  have hM : ∏ x ∈ L.filter (fun x => ¬ 5 ∣ x + 1), β x ≤ ((832 / 663) * w31 * w127) * (2048 / 2047) := by
    have hEq : ∏ x ∈ L.filter (fun x => ¬ 5 ∣ x + 1), β x =
        ∏ x ∈ L.filter (fun x => ¬ 5 ∣ x + 1), β' x := by
      refine Finset.prod_congr rfl fun x hx => ?_
      have hxPF := hLP' (Finset.mem_filter.mp hx).1
      have hne3 : x ≠ 3 := fun hx3 => (Finset.mem_sdiff.mp (hx3 ▸ hxPF)).2 (by simp)
      by_cases hx31 : x = 31
      · subst hx31
        have hn31 : ex31 = false := by cases h : ex31; rfl; exact absurd hxPF (h31x h)
        have hw : w31 = 15616 / 14823 := by simp [w31, hn31]
        rw [show β' 31 = w31 by simp [β'], show β 31 = b31 by simp [β], hw]; norm_num [b31, b61]
      · by_cases hx127 : x = 127
        · subst hx127
          have hn127 : ex127 = false := by cases h : ex127; rfl; exact absurd hxPF (h127x h)
          have hw : w127 = 12192 / 12065 := by simp [w127, hn127]
          rw [show β' 127 = w127 by simp [β'], show β 127 = b127 by simp [β], hw]; norm_num [b127]
        · simp [β', hne3, hx31, hx127]
    rw [hEq]
    have h := mersenne_bound β' (L.filter (fun x => ¬ 5 ∣ x + 1))
      (fun x hx => (hP' x (hLP' (Finset.mem_filter.mp hx).1)).1)
      (fun x hx => by
        obtain ⟨hxL, hn5⟩ := Finset.mem_filter.mp hx
        exact two_pow_of_no_odd_prime (fun c hc h2 hd => hn5 (hleaf5 x hxL c hc h2 hd ▸ hd)))
      (fun x hx => by
        have hxL := (Finset.mem_filter.mp hx).1; have hxPF := hLP' hxL
        have hne3 : x ≠ 3 := fun hx3 => (Finset.mem_sdiff.mp (hx3 ▸ hxPF)).2 (by simp)
        by_cases hx31 : x = 31
        · subst hx31; rw [show β' 31 = w31 by simp [β']]
          exact ⟨by linarith [hw31.1], by first | linarith [hw31.2] | (norm_num; linarith [hw31.2])⟩
        · by_cases hx127 : x = 127
          · subst hx127; rw [show β' 127 = w127 by simp [β']]
            exact ⟨by linarith [hw127.1], by first | linarith [hw127.2] | (norm_num; linarith [hw127.2])⟩
          · simp only [β', if_neg hne3, if_neg hx31, if_neg hx127]; exact ⟨hpos x hxL, (hBd x hxPF).2⟩)
      (by rw [show β' 3 = 1 by simp [β'], show β' 7 = b7v by simp [β', β],
            show β' 31 = w31 by simp [β'], show β' 127 = w127 by simp [β']]
          exact ⟨le_refl _, by norm_num [b7v, b13], hw31.1, hw127.1⟩)
    rw [show β' 3 = 1 by simp [β'], show β' 7 = b7v by simp [β', β],
      show β' 31 = w31 by simp [β'], show β' 127 = w127 by simp [β']] at h
    have hb7_eq : b7v = 832 / 663 := by norm_num [b7v, b13]
    exact h.trans (le_of_eq (by rw [hb7_eq]; ring))
  set S := L.filter (fun x => 5 ∣ x + 1)
  have hSform : ∀ q ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * 5 ^ j := by
    intro q hq; obtain ⟨hqL, hq5⟩ := Finset.mem_filter.mp hq
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := q + 1) (z := 5) (by omega) (hleaf5 q hqL)
    have hk1 : 1 ≤ k := by
      by_contra h0; have hk0 : k = 0 := by omega
      have hodd : Odd q := (hP' q (hLP' hqL)).1.odd_of_ne_two (hP' q (hLP' hqL)).2
      have h5o : Odd (5 ^ j) := Odd.pow (by decide)
      rw [hk0, pow_zero, one_mul] at hkj; rw [← hkj] at h5o
      rcases hodd with ⟨u, hu⟩; rcases h5o with ⟨v, hv⟩; omega
    have hj1 : 1 ≤ j := by
      by_contra h0; have hj0 : j = 0 := by omega
      rw [hj0, pow_zero, mul_one] at hkj
      have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow (hkj ▸ hq5)); omega
    exact ⟨k, j, hk1, hj1, hkj⟩
  let w19 : ℚ := b19v
  have hw19 : 1 ≤ w19 := by cases ex37 <;> norm_num [w19, b19v, b19, b37, b73]
  let w79 : ℚ := if ex79 then 1 else 80 / 78
  have hw79 : 1 ≤ w79 := by cases ex79 <;> norm_num [w79]
  let w199 : ℚ := if ex199 then 1 else 200 / 198
  have hw199 : 1 ≤ w199 := by cases ex199 <;> norm_num [w199]
  have hβS : ∀ q ∈ S, 0 ≤ β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    ⟨(hpos q (Finset.mem_filter.mp hq).1).le, (hBd q (hLP' (Finset.mem_filter.mp hq).1)).2⟩
  set S1 := S.filter (fun q => padicValNat 5 (q + 1) = 1)
  set R1 := S.filter (fun q => ¬ padicValNat 5 (q + 1) = 1)
  set S2 := R1.filter (fun q => padicValNat 5 (q + 1) = 2)
  set S3 := R1.filter (fun q => ¬ padicValNat 5 (q + 1) = 2)
  have hv_pair : ∀ q ∈ S, 1 ≤ padicValNat 2 (q + 1) ∧ 1 ≤ padicValNat 5 (q + 1) ∧
      q + 1 = 2 ^ padicValNat 2 (q + 1) * 5 ^ padicValNat 5 (q + 1) := by
    intro q hq; obtain ⟨k, j, hk1, hj1, hkj⟩ := hSform q hq
    have hv2 : padicValNat 2 (q + 1) = k := by
      rw [hkj, padicValNat.mul (by positivity) (by positivity), padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd (fun hd => by
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hz).mp (Nat.prime_two.dvd_of_dvd_pow hd); omega), add_zero]
    have hv5 : padicValNat 5 (q + 1) = j := by
      rw [hkj, padicValNat.mul (by positivity) (by positivity),
        padicValNat.eq_zero_of_not_dvd (fun hd => by
          have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow hd); omega),
        zero_add, padicValNat.prime_pow]
    exact ⟨hv2 ▸ hk1, hv5 ▸ hj1, by rw [hv2, hv5]; exact hkj⟩
  have hS1 : ∏ q ∈ S1, β q ≤ w19 * w79 * (640 / 638) := by
    set lo := S1.filter (fun q => padicValNat 2 (q + 1) ≤ 7)
    set hi := S1.filter (fun q => ¬ padicValNat 2 (q + 1) ≤ 7)
    have hsub : lo ⊆ {19, 79} := by
      intro q hq; have h1 := Finset.mem_filter.mp hq; have h2 := Finset.mem_filter.mp h1.1
      obtain ⟨hk1, _, hkj⟩ := hv_pair q h2.1; rw [h2.2] at hkj
      set k := padicValNat 2 (q + 1); have hk6 : k ≤ 7 := h1.2
      have hqp := (hP' q (hLP' (Finset.mem_filter.mp h2.1).1)).1
      have hqv : q = 2 ^ k * 5 - 1 := by omega
      simp only [Finset.mem_insert, Finset.mem_singleton]; rw [hqv] at hqp ⊢
      interval_cases k <;> first | (left; rfl) | (right; rfl) | (norm_num at hqp; done)
    let g1 : ℕ → ℚ := fun x => if x = 19 then w19 else if x = 79 then w79 else ((x : ℚ) + 1) / ((x : ℚ) - 1)
    have hlo : ∏ q ∈ lo, β q ≤ w19 * w79 := by
      have hle1 : ∏ q ∈ lo, β q ≤ ∏ q ∈ lo, g1 q := by
        refine Finset.prod_le_prod (fun q hq => (hpos q (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1).le) fun q hq => ?_
        have hqPF := hLP' (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1
        rcases Finset.mem_insert.mp (hsub hq) with rfl | hq79
        · simp [g1, β, w19]
        · have rfl79 := Finset.mem_singleton.mp hq79; subst rfl79
          have hn79 : ex79 = false := by cases h : ex79; rfl; exact absurd hqPF (h79x h)
          have hw : w79 = 80 / 78 := by simp [w79, hn79]
          rw [show g1 79 = w79 by simp [g1], hw]
          exact (hBd 79 hqPF).2.trans (by norm_num)
      have hle2 := prod_subset_one_le (f := g1) hsub
        (fun q hq => by
          rcases Finset.mem_insert.mp (hsub hq) with rfl | hq79
          · simp [g1]; linarith
          · rw [Finset.mem_singleton.mp hq79, show g1 79 = w79 by simp [g1]]; linarith)
        (fun q hq => by
          rcases Finset.mem_insert.mp hq with rfl | hq79
          · simp [g1]; linarith
          · rw [Finset.mem_singleton.mp hq79, show g1 79 = w79 by simp [g1]]; linarith)
      have h3 : ∏ q ∈ ({19, 79} : Finset ℕ), g1 q = w19 * w79 := by
        rw [Finset.prod_pair (by norm_num), show g1 19 = w19 by simp [g1], show g1 79 = w79 by simp [g1]]
      exact hle1.trans (hle2.trans (le_of_eq h3))
    have hhi : ∏ q ∈ hi, β q ≤ 640 / 638 := by
      have h := leafz_fixed_j_bound hz (by norm_num) (k0 := 8) (j := 1) (by norm_num) (by norm_num) hi β
        (fun q hq => ⟨(hpos q (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1).le,
          (hBd q (hLP' (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1)).2⟩)
        (fun q hq => by
          have h1 := Finset.mem_filter.mp hq; have h2 := Finset.mem_filter.mp h1.1
          obtain ⟨_, _, hkj⟩ := hv_pair q h2.1
          exact ⟨padicValNat 2 (q + 1), by omega, by rw [h2.2] at hkj; exact hkj⟩)
      exact h.trans (by norm_num)
    rw [← Finset.prod_filter_mul_prod_filter_not S1 (fun q => padicValNat 2 (q + 1) ≤ 7) β]
    exact mul_le_mul hlo hhi
      (Finset.prod_nonneg fun q hq => (hpos q (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1).le)
      (mul_nonneg (by linarith) (by linarith))
  have hS2 : ∏ q ∈ S2, β q ≤ w199 * (6400 / 6398) := by
    set lo := S2.filter (fun q => padicValNat 2 (q + 1) ≤ 8)
    set hi := S2.filter (fun q => ¬ padicValNat 2 (q + 1) ≤ 8)
    have hsub : lo ⊆ {199} := by
      intro q hq; have h1 := Finset.mem_filter.mp hq; have h2 := Finset.mem_filter.mp h1.1; have h3 := Finset.mem_filter.mp h2.1
      obtain ⟨hk1, _, hkj⟩ := hv_pair q h3.1; rw [h2.2] at hkj
      set k := padicValNat 2 (q + 1); have hk3 : k ≤ 8 := h1.2
      have hqp := (hP' q (hLP' (Finset.mem_filter.mp h3.1).1)).1
      have hqv : q = 2 ^ k * 25 - 1 := by omega
      simp only [Finset.mem_singleton]; rw [hqv] at hqp ⊢
      interval_cases k <;> first | rfl | (norm_num at hqp; done)
    have hlo : ∏ q ∈ lo, β q ≤ w199 := by
      let g2 : ℕ → ℚ := fun x => if x = 199 then w199 else ((x : ℚ) + 1) / ((x : ℚ) - 1)
      have hle1 : ∏ q ∈ lo, β q ≤ ∏ q ∈ lo, g2 q := by
        refine Finset.prod_le_prod (fun q hq => (hβS q (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1).1) fun q hq => ?_
        have hqPF := hLP' (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1).1
        have h199 := Finset.mem_singleton.mp (hsub hq); subst h199
        have hn199 : ex199 = false := by cases h : ex199; rfl; exact absurd hqPF (h199x h)
        have hw : w199 = 200 / 198 := by simp [w199, hn199]
        rw [show g2 199 = w199 by simp [g2], hw]
        exact (hBd 199 hqPF).2.trans (by norm_num)
      have hle2 := prod_subset_one_le (f := g2) hsub
        (fun q hq => by rw [Finset.mem_singleton.mp (hsub hq), show g2 199 = w199 by simp [g2]]; linarith)
        (fun q hq => by rw [Finset.mem_singleton.mp hq, show g2 199 = w199 by simp [g2]]; linarith)
      rw [Finset.prod_singleton, show g2 199 = w199 by simp [g2]] at hle2
      exact hle1.trans hle2
    have hhi : ∏ q ∈ hi, β q ≤ 6400 / 6398 := by
      have h := leafz_fixed_j_bound hz (by norm_num) (k0 := 9) (j := 2) (by norm_num) (by norm_num) hi β
        (fun q hq => ⟨(hpos q (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1).1).le,
          (hBd q (hLP' (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1).1)).2⟩)
        (fun q hq => by
          have h1 := Finset.mem_filter.mp hq; have h2 := Finset.mem_filter.mp h1.1; have h3 := Finset.mem_filter.mp h2.1
          obtain ⟨_, _, hkj⟩ := hv_pair q h3.1
          exact ⟨padicValNat 2 (q + 1), by omega, by rw [h2.2] at hkj; exact hkj⟩)
      exact h.trans (by norm_num)
    rw [← Finset.prod_filter_mul_prod_filter_not S2 (fun q => padicValNat 2 (q + 1) ≤ 8) β]
    exact mul_le_mul hlo hhi
      (Finset.prod_nonneg fun q hq => (hpos q (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1).1).le)
      (by linarith)
  have hS3S : ∀ q ∈ S3, q ∈ S := fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hS3 : ∏ q ∈ S3, β q ≤ ((500 / 498) * (2000 / 1998) * (4000 / 3998)) * (625 / 622) := by
    set T3 := S3.filter (fun q => padicValNat 5 (q + 1) = 3)
    set T4 := S3.filter (fun q => ¬ padicValNat 5 (q + 1) = 3)
    have hT3S : ∀ q ∈ T3, q ∈ S := fun q hq => hS3S q (Finset.mem_filter.mp hq).1
    have hT3 : ∏ q ∈ T3, β q ≤ (500 / 498) * (2000 / 1998) * (4000 / 3998) := by
      set lo := T3.filter (fun q => padicValNat 2 (q + 1) ≤ 5)
      set hi := T3.filter (fun q => ¬ padicValNat 2 (q + 1) ≤ 5)
      have hsub : lo ⊆ {499, 1999} := by
        intro q hq; have h1 := Finset.mem_filter.mp hq; have h2 := Finset.mem_filter.mp h1.1
        have hqS := hS3S q h2.1
        obtain ⟨hk1, _, hkj⟩ := hv_pair q hqS; rw [h2.2] at hkj
        set k := padicValNat 2 (q + 1); have hk5 : k ≤ 5 := h1.2
        have hqp := (hP' q (hLP' (Finset.mem_filter.mp hqS).1)).1
        have hqv : q = 2 ^ k * 125 - 1 := by omega
        simp only [Finset.mem_insert, Finset.mem_singleton]; rw [hqv] at hqp ⊢
        interval_cases k <;> first | (left; rfl) | (right; rfl) | (norm_num at hqp; done)
      have hlo : ∏ q ∈ lo, β q ≤ (500 / 498) * (2000 / 1998) := by
        have hle1 : ∏ q ∈ lo, β q ≤ ∏ q ∈ lo, (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
          Finset.prod_le_prod (fun q hq => (hβS q (hT3S q (Finset.mem_filter.mp hq).1)).1)
            (fun q hq => (hβS q (hT3S q (Finset.mem_filter.mp hq).1)).2)
        have hle2 := prod_subset_one_le (f := fun (q : ℕ) => ((q : ℚ) + 1) / ((q : ℚ) - 1)) hsub
          (fun q hq => by
            rcases Finset.mem_insert.mp (hsub hq) with rfl | h499
            · norm_num
            · rw [Finset.mem_singleton.mp h499]; norm_num)
          (fun q hq => by
            rcases Finset.mem_insert.mp hq with rfl | h499
            · norm_num
            · rw [Finset.mem_singleton.mp h499]; norm_num)
        rw [Finset.prod_pair (by norm_num)] at hle2; exact hle1.trans (hle2.trans (by norm_num))
      have hhi : ∏ q ∈ hi, β q ≤ 4000 / 3998 := by
        have h := leafz_fixed_j_bound hz (by norm_num) (k0 := 6) (j := 3) (by norm_num) (by norm_num) hi β
          (fun q hq => hβS q (hT3S q (Finset.mem_filter.mp hq).1))
          (fun q hq => by
            have h1 := Finset.mem_filter.mp hq; have h2 := Finset.mem_filter.mp h1.1
            obtain ⟨_, _, hkj⟩ := hv_pair q (hS3S q h2.1)
            exact ⟨padicValNat 2 (q + 1), by omega, by rw [h2.2] at hkj; exact hkj⟩)
        exact h.trans (by norm_num)
      rw [← Finset.prod_filter_mul_prod_filter_not T3 (fun q => padicValNat 2 (q + 1) ≤ 5) β]
      exact mul_le_mul hlo hhi
        (Finset.prod_nonneg fun q hq => (hβS q (hT3S q (Finset.mem_filter.mp hq).1)).1)
        (by norm_num)
    have hT4 : ∏ q ∈ T4, β q ≤ 625 / 622 := by
      have h := leafz_box_bound hz (by norm_num) (j0 := 4) (by norm_num) T4 β
        (fun q hq => hβS q (hS3S q (Finset.mem_filter.mp hq).1))
        (fun q hq => by
          have h1 := Finset.mem_filter.mp hq; have h2 := Finset.mem_filter.mp h1.1; have h3 := Finset.mem_filter.mp h2.1
          obtain ⟨hk1, hj1, hkj⟩ := hv_pair q h3.1
          exact ⟨padicValNat 2 (q + 1), padicValNat 5 (q + 1), hk1, by omega, hkj⟩)
      exact h.trans (by norm_num)
    rw [← Finset.prod_filter_mul_prod_filter_not S3 (fun q => padicValNat 5 (q + 1) = 3) β]
    exact mul_le_mul hT3 hT4
      (Finset.prod_nonneg fun q hq => (hβS q (hS3S q (Finset.mem_filter.mp hq).1)).1)
      (by norm_num)
  have hR1 : ∏ q ∈ R1, β q ≤ (w199 * (6400 / 6398)) *
      (((500 / 498) * (2000 / 1998) * (4000 / 3998)) * (625 / 622)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not R1 (fun q => padicValNat 5 (q + 1) = 2) β]
    exact mul_le_mul hS2 hS3
      (Finset.prod_nonneg fun q hq => (hβS q (hS3S q hq)).1)
      (mul_nonneg (by linarith) (by norm_num))
  have hZ : ∏ q ∈ S, β q ≤ (w19 * w79 * (640 / 638)) * ((w199 * (6400 / 6398)) *
      (((500 / 498) * (2000 / 1998) * (4000 / 3998)) * (625 / 622))) := by
    rw [← Finset.prod_filter_mul_prod_filter_not S (fun q => padicValNat 5 (q + 1) = 1) β]
    exact mul_le_mul hS1 hR1
      (Finset.prod_nonneg fun q hq => (hβS q (Finset.mem_filter.mp hq).1).1)
      (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num))
  have hM_nn : 0 ≤ ((832 / 663) * w31 * w127) * (2048 / 2047) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith [hw31.1])) (by linarith [hw127.1])) (by norm_num)
  have hX : ∏ x ∈ L, β x ≤ (((832 / 663) * w31 * w127) * (2048 / 2047)) *
      ((w19 * w79 * (640 / 638)) * ((w199 * (6400 / 6398)) *
        (((500 / 498) * (2000 / 1998) * (4000 / 3998)) * (625 / 622)))) := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 5 ∣ x + 1) β, mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun q hq => (hpos q (Finset.mem_filter.mp hq).1).le) hM_nn
  have hprod_nn : 0 ≤ ∏ x ∈ L, β x := Finset.prod_nonneg fun x hx => (hpos x hx).le
  have hmain1 := hmain.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbase (by positivity)) hprod_nn)
  have hZnn : 0 ≤ (w19 * w79 * (640 / 638)) * ((w199 * (6400 / 6398)) *
      (((500 / 498) * (2000 / 1998) * (4000 / 3998)) * (625 / 622))) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num))
      (mul_nonneg (mul_nonneg (by linarith) (by norm_num)) (by norm_num))
  have hnum' : (1 + 1 / (2 : ℚ) ^ 20) * (((1 + 5 ^ 41 : ℕ) : ℚ) / ((5 ^ 41 : ℕ) : ℚ) * (4 / 3)) *
      ((((832 / 663) * w31 * w127) * (2048 / 2047)) *
       ((w19 * w79 * (640 / 638)) * ((w199 * (6400 / 6398)) *
        (((500 / 498) * (2000 / 1998) * (4000 / 3998)) * (625 / 622))))) < 2 := by
    first
      | exact hnum
      | simpa only [w31, w127, w19, w79, w199, b19v, b19, b37, b73, mul_assoc] using hnum
  exact close_20 hm20 (hmain1.trans (mul_le_mul_of_nonneg_left hX (by positivity))) (by positivity)
    (mul_nonneg hM_nn hZnn) hnum'

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H1_R1.H1 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩
  refine ⟨max 19 (max A1 A2), fun n hn hs heo he41 hf2 hm4 h3 h7 h13 h19 hclean => ?_⟩
  by_cases ha19 : padicValNat 2 n ≤ 19
  · exact ha19.trans (le_max_left _ _)
  have ha20 : 20 ≤ padicValNat 2 n := by omega
  set P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ))
  obtain ⟨hP, hzP, he3, E⟩ := setup_z hn Nat.prime_five (le_refl 5) hs heo
  have hPn : ∀ p ∈ P, p ∣ n := fun p hp =>
    Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)
  have h31P : 31 ∈ P := by
    by_contra h31n
    exact z5_kill2 ha20 heo he41 hP hzP E true false false false false
      (fun _ h => h31n (Finset.mem_sdiff.mp h).1) (by simp) (by simp) (by simp) (by simp) (by norm_num)
  have h37P : 37 ∈ P := by
    by_contra h37n
    exact z5_kill2 ha20 heo he41 hP hzP E false true false false false
      (by simp) (fun _ h => h37n (Finset.mem_sdiff.mp h).1) (by simp) (by simp) (by simp) (by norm_num)
  by_cases h79 : 79 ∣ n
  · exact (hA1 n hn hs heo he41 hf2 hm4 h3 h7 h13 h19 (hPn 31 h31P) (hPn 37 h37P) h79 hclean).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · have h79P : 79 ∉ P := fun h => h79 (hPn 79 h)
    have h127P : 127 ∈ P := by
      by_contra h127n
      exact z5_kill2 ha20 heo he41 hP hzP E false false true true false
        (by simp) (by simp) (fun _ h => h79P (Finset.mem_sdiff.mp h).1)
        (fun _ h => h127n (Finset.mem_sdiff.mp h).1) (by simp) (by norm_num)
    have h199P : 199 ∈ P := by
      by_contra h199n
      exact z5_kill2 ha20 heo he41 hP hzP E false false true false true
        (by simp) (by simp) (fun _ h => h79P (Finset.mem_sdiff.mp h).1) (by simp)
        (fun _ h => h199n (Finset.mem_sdiff.mp h).1) (by norm_num)
    exact (hA2 n hn hs heo he41 hf2 hm4 h3 h7 h13 h19 (hPn 31 h31P) (hPn 37 h37P) h79
      (hPn 127 h127P) (hPn 199 h199P) hclean).trans ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H1_R1_H1_R1
