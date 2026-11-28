import OMAReductions.R_oeis_a228456_R1


namespace Part1

def b (m : ℕ) : ℤ := ∑ k ∈ Finset.range (m + 1), ((m.choose k) ^ 2 * catalan k : ℕ)

def c (j : ℕ) : ℤ := ∑ k ∈ Finset.range (j + 1), ((j.choose k * k.choose (j - k) * catalan k : ℕ) : ℤ)

def e (j : ℕ) : ℤ := ∑ t ∈ Finset.Icc 1 (j / 2), ((j.choose (2 * t) * (2 * t - 1).choose (t - 1) * catalan (j - t) : ℕ) : ℤ)

lemma choose_sq_eq_sum (m k : ℕ) (hk : k ≤ m) :
    (m.choose k) ^ 2 = ∑ j ∈ Finset.range (m + 1), m.choose j * j.choose k * k.choose (j - k) := by
  rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le k) (by omega)]
  have hzero : ∑ j ∈ Finset.Ico 0 k, m.choose j * j.choose k * k.choose (j - k) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_Ico] at hj
    rw [Nat.choose_eq_zero_of_lt hj.2]
    simp
  rw [hzero, zero_add, Finset.sum_Ico_eq_sum_range]
  have hsub : m + 1 - k = m - k + 1 := by omega
  rw [hsub]
  have hterm : ∑ t ∈ Finset.range (m - k + 1),
      m.choose (k + t) * (k + t).choose k * k.choose (k + t - k) =
      ∑ t ∈ Finset.range (m - k + 1), m.choose k * ((m - k).choose t * k.choose t) := by
    apply Finset.sum_congr rfl
    intro t ht
    rw [Finset.mem_range] at ht
    have hmul : m.choose (k + t) * (k + t).choose k = m.choose k * (m - k).choose (k + t - k) := by
      exact @Nat.choose_mul m (k + t) k (Nat.le_add_right k t)
    have hsub1 : k + t - k = t := by omega
    rw [hmul, hsub1, mul_assoc]
  rw [hterm, ← Finset.mul_sum, sq]
  congr 1
  have hs1 : ∑ t ∈ Finset.range (m - k + 1), (m - k).choose t * k.choose t =
      ∑ t ∈ Finset.range (m + 1), (m - k).choose t * k.choose t := by
    apply Finset.sum_subset
    · intro t ht
      rw [Finset.mem_range] at ht ⊢
      omega
    · intro t _ htn
      rw [Finset.mem_range] at htn
      rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]
  have hs2 : ∑ t ∈ Finset.range (k + 1), (m - k).choose t * k.choose t =
      ∑ t ∈ Finset.range (m + 1), (m - k).choose t * k.choose t := by
    apply Finset.sum_subset
    · intro t ht
      rw [Finset.mem_range] at ht ⊢
      omega
    · intro t _ htn
      rw [Finset.mem_range] at htn
      rw [Nat.choose_eq_zero_of_lt (show k < t by omega), mul_zero]
  rw [hs1, ← hs2]
  have hvand : m.choose k = ∑ t ∈ Finset.range (k + 1), (m - k).choose t * k.choose (k - t) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk]
    rw [Nat.add_choose_eq]
    exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => (m - k).choose x * k.choose y) k
  rw [hvand]
  apply Finset.sum_congr rfl
  intro t ht
  rw [Finset.mem_range] at ht
  rw [Nat.choose_symm (by omega)]

lemma b_eq_binom_c (m : ℕ) : b m = ∑ j ∈ Finset.range (m + 1), (m.choose j : ℤ) * c j := by
  unfold b c
  have h1 : ∑ k ∈ Finset.range (m + 1), ((m.choose k) ^ 2 * catalan k : ℤ) =
      ∑ k ∈ Finset.range (m + 1),
        (∑ j ∈ Finset.range (m + 1), (m.choose j * j.choose k * k.choose (j - k) : ℤ)) *
          (catalan k : ℤ) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    have hsq := choose_sq_eq_sum m k (by omega)
    have hsqZ : ((m.choose k : ℤ) ^ 2) =
        ∑ j ∈ Finset.range (m + 1), (m.choose j * j.choose k * k.choose (j - k) : ℤ) := by
      exact_mod_cast hsq
    rw [← hsqZ]
  simp only [Nat.cast_mul, Nat.cast_pow] at h1 ⊢
  rw [h1]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  rw [Finset.mul_sum]
  simp_rw [mul_assoc]
  have hsub : ∑ k ∈ Finset.range (j + 1),
      (m.choose j : ℤ) * ((j.choose k : ℤ) * ((k.choose (j - k) : ℤ) * (catalan k : ℤ))) =
      ∑ k ∈ Finset.range (m + 1),
        (m.choose j : ℤ) * ((j.choose k : ℤ) * ((k.choose (j - k) : ℤ) * (catalan k : ℤ))) := by
    apply Finset.sum_subset
    · intro k hk
      rw [Finset.mem_range] at hk ⊢
      omega
    · intro k _ hkn
      rw [Finset.mem_range] at hkn
      have h0 : j.choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [h0]
  rw [← hsub, ← Finset.mul_sum]

lemma c_eq_catalan_add_two_e (j : ℕ) : c j = (catalan j : ℤ) + 2 * e j := by
  unfold c e
  rw [Finset.sum_range_succ]
  have hlast : ((j.choose j * j.choose (j - j) * catalan j : ℕ) : ℤ) = (catalan j : ℤ) := by
    simp
  rw [hlast, add_comm]
  congr 1
  have hbij : ∑ k ∈ Finset.range j, ((j.choose k * k.choose (j - k) * catalan k : ℕ) : ℤ) =
      ∑ t ∈ Finset.Icc 1 j, ((j.choose (j - t) * (j - t).choose t * catalan (j - t) : ℕ) : ℤ) := by
    symm
    apply Finset.sum_bij (fun t _ => j - t)
    · intro t ht
      rw [Finset.mem_Icc] at ht
      rw [Finset.mem_range]
      omega
    · intro t₁ ht₁ t₂ ht₂ heq
      rw [Finset.mem_Icc] at ht₁ ht₂
      omega
    · intro k hk
      rw [Finset.mem_range] at hk
      refine ⟨j - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro t ht
      rw [Finset.mem_Icc] at ht
      have hsub : j - (j - t) = t := by omega
      rw [hsub]
  rw [hbij]
  have hsub : ∑ t ∈ Finset.Icc 1 (j / 2),
      ((j.choose (j - t) * (j - t).choose t * catalan (j - t) : ℕ) : ℤ) =
      ∑ t ∈ Finset.Icc 1 j,
        ((j.choose (j - t) * (j - t).choose t * catalan (j - t) : ℕ) : ℤ) := by
    apply Finset.sum_subset
    · intro t ht
      rw [Finset.mem_Icc] at ht ⊢
      omega
    · intro t ht htn
      rw [Finset.mem_Icc] at ht htn
      have hlt : j - t < t := by omega
      rw [Nat.choose_eq_zero_of_lt hlt]
      simp
  rw [← hsub, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  rw [Finset.mem_Icc] at ht
  have h1 : j.choose (j - t) = j.choose t := Nat.choose_symm (by omega)
  have h2 : j.choose (2 * t) * (2 * t).choose t = j.choose t * (j - t).choose t := by
    have hm := @Nat.choose_mul j (2 * t) t (by omega)
    have hsub2 : 2 * t - t = t := by omega
    rwa [hsub2] at hm
  have h3 : (2 * t).choose t = 2 * (2 * t - 1).choose (t - 1) := by
    have hm := @Nat.choose_mul (2 * t) t 1 (by omega)
    simp only [Nat.choose_one_right] at hm
    have hmul : t * (2 * t).choose t = t * (2 * (2 * t - 1).choose (t - 1)) := by
      linarith
    exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
  have hnat : j.choose (j - t) * (j - t).choose t * catalan (j - t) =
      2 * (j.choose (2 * t) * (2 * t - 1).choose (t - 1) * catalan (j - t)) := by
    rw [h1, ← h2, h3]
    ring
  rw [hnat]
  push_cast
  ring

private lemma even_catalan_two_mul (m : ℕ) (hm : 1 ≤ m) : Even (catalan (2 * m)) := by
  have hpos : 2 * m = (2 * m - 1) + 1 := by omega
  rw [hpos, catalan_succ',
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => catalan x * catalan y)]
  have h2m : (2 * m - 1).succ = m + m := by omega
  rw [h2m, Finset.sum_range_add]
  have href : ∑ r ∈ Finset.range m, catalan (m + r) * catalan (2 * m - 1 - (m + r)) =
      ∑ r ∈ Finset.range m, catalan r * catalan (2 * m - 1 - r) := by
    rw [← Finset.sum_range_reflect (fun r => catalan (m + r) * catalan (2 * m - 1 - (m + r))) m]
    apply Finset.sum_congr rfl
    intro r hr
    rw [Finset.mem_range] at hr
    have ha1 : m + (m - 1 - r) = 2 * m - 1 - r := by omega
    have ha2 : 2 * m - 1 - (m + (m - 1 - r)) = r := by omega
    rw [ha2, ha1, mul_comm]
  rw [href, ← two_mul]
  exact even_two_mul _

private lemma catalan_two_mul_add_one_mod_two (k : ℕ) : catalan (2 * k + 1) % 2 = catalan k % 2 := by
  rw [catalan_succ',
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => catalan x * catalan y)]
  have hsplit : (2 * k).succ = k + (k + 1) := by omega
  rw [hsplit, Finset.sum_range_add, Finset.sum_range_succ']
  have href : ∑ r ∈ Finset.range k, catalan (k + (r + 1)) * catalan (2 * k - (k + (r + 1))) =
      ∑ r ∈ Finset.range k, catalan r * catalan (2 * k - r) := by
    rw [← Finset.sum_range_reflect
      (fun r => catalan (k + (r + 1)) * catalan (2 * k - (k + (r + 1)))) k]
    apply Finset.sum_congr rfl
    intro r hr
    rw [Finset.mem_range] at hr
    have ha1 : k + (k - 1 - r + 1) = 2 * k - r := by omega
    have ha2 : 2 * k - (k + (k - 1 - r + 1)) = r := by omega
    rw [ha2, ha1, mul_comm]
  have ha0 : k + 0 = k := by omega
  have ha3 : 2 * k - k = k := by omega
  rw [href, ha0, ha3]
  have heq : ∑ r ∈ Finset.range k, catalan r * catalan (2 * k - r) +
      (∑ r ∈ Finset.range k, catalan r * catalan (2 * k - r) + catalan k * catalan k) =
      2 * (∑ r ∈ Finset.range k, catalan r * catalan (2 * k - r)) + catalan k * catalan k := by
    ring
  rw [heq, Nat.mul_add_mod]
  rcases Nat.mod_two_eq_zero_or_one (catalan k) with h0 | h1
  · rw [Nat.mul_mod, h0]
  · rw [Nat.mul_mod, h1]

private lemma two_dvd_choose_four_mul_add_one (s : ℕ) (hs : 1 ≤ s) :
    2 ∣ (4 * s + 1).choose (2 * s) := by
  have h1 : (4 * s + 1).choose (2 * s + 1) * (2 * s + 1) =
      (4 * s + 1) * (4 * s).choose (2 * s) := by
    have hm := @Nat.choose_mul (4 * s + 1) (2 * s + 1) 1 (by omega)
    simp only [Nat.choose_one_right] at hm
    have ha1 : 4 * s + 1 - 1 = 4 * s := by omega
    have ha2 : 2 * s + 1 - 1 = 2 * s := by omega
    rwa [ha1, ha2] at hm
  have h2 : (4 * s + 1).choose (2 * s + 1) = (4 * s + 1).choose (2 * s) := by
    rw [show 2 * s + 1 = 4 * s + 1 - 2 * s by omega, Nat.choose_symm (by omega)]
  have h3 : (4 * s).choose (2 * s) = 2 * (4 * s - 1).choose (2 * s - 1) := by
    have hm := @Nat.choose_mul (4 * s) (2 * s) 1 (by omega)
    simp only [Nat.choose_one_right] at hm
    have hmul : (2 * s) * (4 * s).choose (2 * s) =
        (2 * s) * (2 * (4 * s - 1).choose (2 * s - 1)) := by
      linarith
    exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
  rw [h2, h3] at h1
  have hdvd : 2 ∣ (2 * s + 1) * (4 * s + 1).choose (2 * s) := by
    refine ⟨(4 * s + 1) * (4 * s - 1).choose (2 * s - 1), ?_⟩
    linarith
  exact (Nat.Prime.dvd_mul Nat.prime_two).mp hdvd |>.resolve_left (by intro h; omega)

lemma e_two_mul_mod_two (i : ℕ) : e (2 * i) % 2 = if i = 1 then 1 else 0 := by
  rcases Nat.lt_trichotomy i 1 with hi0 | hi1 | hi2
  · have hi : i = 0 := by omega
    subst hi
    simp [e]
  · subst hi1
    simp [e]
  · have hnot : i ≠ 1 := by omega
    rw [if_neg hnot]
    unfold e
    have hdiv : 2 * i / 2 = i := by omega
    rw [hdiv]
    suffices hterm : ∀ t ∈ Finset.Icc 1 i,
        2 ∣ (2 * i).choose (2 * t) * (2 * t - 1).choose (t - 1) * catalan (2 * i - t) by
      have hsum : (2 : ℤ) ∣ ∑ t ∈ Finset.Icc 1 i,
          (((2 * i).choose (2 * t) * (2 * t - 1).choose (t - 1) * catalan (2 * i - t) : ℕ) : ℤ) := by
        apply Finset.dvd_sum
        intro t ht
        exact_mod_cast hterm t ht
      exact Int.emod_eq_zero_of_dvd hsum
    intro t ht
    rw [Finset.mem_Icc] at ht
    rcases Nat.even_or_odd t with ⟨s, hs⟩ | ⟨s, hs⟩
    · have hs1 : 1 ≤ s := by omega
      have hsub : 2 * i - t = 2 * (i - s) := by omega
      rw [hsub]
      have hev : Even (catalan (2 * (i - s))) := even_catalan_two_mul (i - s) (by omega)
      exact dvd_mul_of_dvd_right (even_iff_two_dvd.mp hev) _
    · rcases eq_or_ne s 0 with hs0 | hsne
      · subst hs0
        have ht1 : t = 1 := by omega
        subst ht1
        rcases Nat.even_or_odd i with ⟨m, hm⟩ | ⟨m, hm⟩
        · have hch : (2 * i).choose 2 = i * (2 * i - 1) := by
            rw [Nat.choose_two_right, mul_assoc, Nat.mul_div_cancel_left _ (by omega)]
          have h2 : 2 ∣ (2 * i).choose 2 := by
            rw [hch, hm]
            exact ⟨m * (2 * (m + m) - 1), by ring⟩
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h2 _) _
        · have hm1 : 1 ≤ m := by omega
          have hcat : 2 ∣ catalan (2 * i - 1) := by
            have h4 : 2 * i - 1 = 2 * (2 * m) + 1 := by omega
            rw [h4, Nat.dvd_iff_mod_eq_zero, catalan_two_mul_add_one_mod_two,
              ← Nat.dvd_iff_mod_eq_zero, ← even_iff_two_dvd]
            exact even_catalan_two_mul m hm1
          exact dvd_mul_of_dvd_right hcat _
      · have hs1 : 1 ≤ s := by omega
        have ht1 : 2 * t - 1 = 4 * s + 1 := by omega
        have ht2 : t - 1 = 2 * s := by omega
        rw [ht1, ht2]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (two_dvd_choose_four_mul_add_one s hs1) _) _

end Part1


namespace Part2

def Lnat (i k : ℕ) : ℤ :=
  if k ≤ i then
    ((2 * i).choose (i - k) : ℤ) -
      if k + 1 ≤ i then ((2 * i).choose (i - k - 1) : ℤ) else 0
  else 0

def Anat (i k : ℕ) : ℤ :=
  if k ≤ i then (-1 : ℤ) ^ (i - k) * ((i + k).choose (2 * k) : ℤ) else 0

lemma Lnat_zero (i : ℕ) : Lnat i 0 = (catalan i : ℤ) := by
  cases i with
  | zero => simp [Lnat]
  | succ i =>
    have hL : Lnat (i + 1) 0 =
        ((2 * (i + 1)).choose (i + 1) : ℤ) - ((2 * (i + 1)).choose i : ℤ) := by
      simp [Lnat]
    have hmul : (i + 2 : ℤ) * Lnat (i + 1) 0 = ((2 * (i + 1)).choose (i + 1) : ℤ) := by
      rw [hL]
      have hchoose : (2 * (i + 1)).choose (i + 1) * (i + 1) =
          (2 * (i + 1)).choose i * (i + 2) := by
        have h := Nat.choose_succ_right_eq (2 * (i + 1)) i
        have hsub : 2 * (i + 1) - i = i + 2 := by omega
        rw [hsub] at h
        exact h
      have hchooseZ : ((2 * (i + 1)).choose (i + 1) : ℤ) * (i + 1 : ℤ) =
          ((2 * (i + 1)).choose i : ℤ) * (i + 2 : ℤ) := by
        exact_mod_cast hchoose
      linear_combination hchooseZ
    have hcat : (i + 2 : ℤ) * (catalan (i + 1) : ℤ) = ((2 * (i + 1)).choose (i + 1) : ℤ) := by
      have h1 : (i + 1 + 1) * catalan (i + 1) = (2 * (i + 1)).choose (i + 1) := by
        have hc := catalan_eq_centralBinom_div (i + 1)
        have hcb := Nat.centralBinom_eq_two_mul_choose (i + 1)
        rw [← hcb]
        have hdvd : i + 1 + 1 ∣ Nat.centralBinom (i + 1) :=
          Nat.succ_dvd_centralBinom (i + 1)
        rw [hc, Nat.mul_div_cancel' hdvd]
      exact_mod_cast h1
    have hne : (i + 2 : ℤ) ≠ 0 := by omega
    exact mul_left_cancel₀ hne (hmul.trans hcat.symm)

lemma Lnat_diag (i : ℕ) : Lnat i i = 1 := by
  simp [Lnat]

lemma Anat_diag (i : ℕ) : Anat i i = 1 := by
  simp [Anat, two_mul]

lemma Lnat_of_gt {i k : ℕ} (h : i < k) : Lnat i k = 0 := by
  have hk : ¬ k ≤ i := by omega
  simp [Lnat, hk]

lemma Anat_of_gt {i k : ℕ} (h : i < k) : Anat i k = 0 := by
  have hk : ¬ k ≤ i := by omega
  simp [Anat, hk]

private def bin (n : ℕ) (r : ℤ) : ℤ :=
  if 0 ≤ r then (n.choose r.toNat : ℤ) else 0

private lemma bin_pascal (n : ℕ) (r : ℤ) :
    bin (n + 1) (r + 1) = bin n r + bin n (r + 1) := by
  rcases lt_trichotomy r (-1) with hr | rfl | hr
  · have h1 : ¬ 0 ≤ r := by omega
    have h2 : ¬ 0 ≤ r + 1 := by omega
    simp [bin, h1, h2]
  · simp [bin]
  · have h0 : 0 ≤ r := by omega
    have h1 : 0 ≤ r + 1 := by omega
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have hto1 : (k : ℤ).toNat = k := Int.toNat_natCast k
    have hto2 : ((k : ℤ) + 1).toNat = k + 1 := by
      rw [← Int.natCast_succ]
      exact Int.toNat_natCast (k + 1)
    simp only [bin, h0, h1, ↓reduceIte, hto1, hto2]
    exact_mod_cast Nat.choose_succ_succ n k

private lemma bin_pascal2 (n : ℕ) (r : ℤ) :
    bin (n + 2) (r + 2) = bin n r + 2 * bin n (r + 1) + bin n (r + 2) := by
  have h1 := bin_pascal (n + 1) (r + 1)
  have h2 := bin_pascal n r
  have h3 := bin_pascal n (r + 1)
  have hr : r + 1 + 1 = r + 2 := by ring
  rw [hr] at h1 h3
  linarith

private lemma Lnat_eq_bin (i k : ℕ) :
    Lnat i k = bin (2 * i) ((i : ℤ) - k) - bin (2 * i) ((i : ℤ) - k - 1) := by
  unfold Lnat bin
  by_cases h1 : k ≤ i
  · rw [if_pos h1, if_pos (show (0 : ℤ) ≤ (i : ℤ) - k by omega)]
    have ht1 : ((i : ℤ) - k).toNat = i - k := by omega
    rw [ht1]
    by_cases h2 : k + 1 ≤ i
    · rw [if_pos h2, if_pos (show (0 : ℤ) ≤ (i : ℤ) - k - 1 by omega)]
      have ht2 : ((i : ℤ) - k - 1).toNat = i - k - 1 := by omega
      rw [ht2]
    · rw [if_neg h2, if_neg (show ¬ (0 : ℤ) ≤ (i : ℤ) - k - 1 by omega)]
  · rw [if_neg h1, if_neg (show ¬ (0 : ℤ) ≤ (i : ℤ) - k by omega),
      if_neg (show ¬ (0 : ℤ) ≤ (i : ℤ) - k - 1 by omega)]
    ring

private lemma bin_two_mul_symm (i : ℕ) :
    bin (2 * i) ((i : ℤ) + 1) = bin (2 * i) ((i : ℤ) - 1) := by
  cases i with
  | zero => simp [bin]
  | succ i =>
    have h1 : 0 ≤ ((i + 1 : ℕ) : ℤ) + 1 := by omega
    have h2 : 0 ≤ ((i + 1 : ℕ) : ℤ) - 1 := by omega
    have ht1 : (((i + 1 : ℕ) : ℤ) + 1).toNat = i + 2 := by omega
    have ht2 : (((i + 1 : ℕ) : ℤ) - 1).toNat = i := by omega
    simp only [bin, h1, h2, ↓reduceIte, ht1, ht2]
    have hle : i + 2 ≤ 2 * (i + 1) := by omega
    have hsub : 2 * (i + 1) - (i + 2) = i := by omega
    rw [← Nat.choose_symm hle, hsub]

private lemma Lnat_succ_zero (i : ℕ) :
    Lnat (i + 1) 0 = Lnat i 0 + Lnat i 1 := by
  rw [Lnat_eq_bin, Lnat_eq_bin, Lnat_eq_bin]
  have hp1 := bin_pascal2 (2 * i) ((i : ℤ) - 1)
  have hp2 := bin_pascal2 (2 * i) ((i : ℤ) - 2)
  have ha1 : (2 * (i + 1)) = 2 * i + 2 := by omega
  have ha2 : ((i + 1 : ℕ) : ℤ) - (0 : ℕ) = (i : ℤ) - 1 + 2 := by omega
  have ha3 : ((i + 1 : ℕ) : ℤ) - (0 : ℕ) - 1 = (i : ℤ) - 2 + 2 := by omega
  have hb1 : (i : ℤ) - 1 + 1 = (i : ℤ) := by ring
  have hb2 : (i : ℤ) - 1 + 2 = (i : ℤ) + 1 := by ring
  have hb3 : (i : ℤ) - 2 + 1 = (i : ℤ) - 1 := by ring
  have hb4 : (i : ℤ) - 2 + 2 = (i : ℤ) := by ring
  have hc1 : (i : ℤ) - (0 : ℕ) = (i : ℤ) := by simp
  have hc2 : (i : ℤ) - (1 : ℕ) = (i : ℤ) - 1 := by simp
  have hc3 : (i : ℤ) - (1 : ℕ) - 1 = (i : ℤ) - 2 := by simp; ring
  rw [ha1, ha3, ha2, hp1, hp2, hb1, hb2, hb3, hb4, hc1, hc3, hc2]
  have hsym := bin_two_mul_symm i
  linarith

private lemma Lnat_succ_succ (i k : ℕ) :
    Lnat (i + 1) (k + 1) = Lnat i k + 2 * Lnat i (k + 1) + Lnat i (k + 2) := by
  rw [Lnat_eq_bin, Lnat_eq_bin, Lnat_eq_bin, Lnat_eq_bin]
  have hp1 := bin_pascal2 (2 * i) ((i : ℤ) - k - 2)
  have hp2 := bin_pascal2 (2 * i) ((i : ℤ) - k - 3)
  have ha1 : 2 * (i + 1) = 2 * i + 2 := by omega
  have ha2 : ((i + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ) = (i : ℤ) - k - 2 + 2 := by
    push_cast; ring
  have ha3 : ((i + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ) - 1 = (i : ℤ) - k - 3 + 2 := by
    push_cast; ring
  have hb1 : (i : ℤ) - k - 2 + 1 = (i : ℤ) - k - 1 := by ring
  have hb2 : (i : ℤ) - k - 2 + 2 = (i : ℤ) - k := by ring
  have hb3 : (i : ℤ) - k - 3 + 1 = (i : ℤ) - k - 2 := by ring
  have hb4 : (i : ℤ) - k - 3 + 2 = (i : ℤ) - k - 1 := by ring
  have hc1 : (i : ℤ) - ((k + 1 : ℕ) : ℤ) = (i : ℤ) - k - 1 := by push_cast; ring
  have hc2 : (i : ℤ) - ((k + 1 : ℕ) : ℤ) - 1 = (i : ℤ) - k - 2 := by push_cast; ring
  have hc3 : (i : ℤ) - ((k + 2 : ℕ) : ℤ) = (i : ℤ) - k - 2 := by push_cast; ring
  have hc4 : (i : ℤ) - ((k + 2 : ℕ) : ℤ) - 1 = (i : ℤ) - k - 3 := by push_cast; ring
  rw [ha1, ha3, ha2, hp1, hp2, hb1, hb2, hb3, hb4, hc2, hc1, hc4, hc3]
  ring

private lemma sum_Lnat_succ_mul (i : ℕ) (f : ℕ → ℤ) :
    ∑ k ∈ Finset.range (i + 2), Lnat (i + 1) k * f k =
      Lnat i 0 * (f 0 + f 1) +
        ∑ k ∈ Finset.range i, Lnat i (k + 1) * (f k + 2 * f (k + 1) + f (k + 2)) := by
  have hext : ∑ k ∈ Finset.range (i + 2), Lnat (i + 1) k * f k =
      ∑ k ∈ Finset.range (i + 3), Lnat (i + 1) k * f k := by
    symm
    rw [Finset.sum_range_succ]
    have hgt : Lnat (i + 1) (i + 2) = 0 := Lnat_of_gt (by omega)
    rw [hgt, zero_mul, add_zero]
  rw [hext, Finset.sum_range_succ', Lnat_succ_zero]
  have hstep : ∀ k : ℕ, Lnat (i + 1) (k + 1) * f (k + 1) =
      (Lnat i k + 2 * Lnat i (k + 1) + Lnat i (k + 2)) * f (k + 1) := by
    intro k
    rw [Lnat_succ_succ]
  simp_rw [hstep, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hs1 : ∑ k ∈ Finset.range (i + 2), Lnat i k * f (k + 1) =
      (∑ k ∈ Finset.range i, Lnat i (k + 1) * f (k + 2)) + Lnat i 0 * f 1 := by
    have hcut : ∑ k ∈ Finset.range (i + 2), Lnat i k * f (k + 1) =
        ∑ k ∈ Finset.range (i + 1), Lnat i k * f (k + 1) := by
      rw [Finset.sum_range_succ]
      have hgt : Lnat i (i + 1) = 0 := Lnat_of_gt (by omega)
      rw [hgt, zero_mul, add_zero]
    rw [hcut, Finset.sum_range_succ']
  have hs2 : ∑ k ∈ Finset.range (i + 2), Lnat i (k + 1) * f (k + 1) =
      ∑ k ∈ Finset.range i, Lnat i (k + 1) * f (k + 1) := by
    have h1 : Finset.range i ⊆ Finset.range (i + 2) := Finset.range_mono (by omega)
    refine (Finset.sum_subset h1 ?_).symm
    intro k _ hk
    simp only [Finset.mem_range] at hk
    have hgt : Lnat i (k + 1) = 0 := Lnat_of_gt (by omega)
    rw [hgt, zero_mul]
  have hs3 : (∑ k ∈ Finset.range (i + 2), Lnat i (k + 2) * f (k + 1)) + Lnat i 1 * f 0 =
      ∑ k ∈ Finset.range i, Lnat i (k + 1) * f k := by
    rw [← Finset.sum_range_succ' (fun k => Lnat i (k + 1) * f k) (i + 2)]
    have h1 : Finset.range i ⊆ Finset.range (i + 3) := Finset.range_mono (by omega)
    refine (Finset.sum_subset h1 ?_).symm
    intro k _ hk
    simp only [Finset.mem_range] at hk
    have hgt : Lnat i (k + 1) = 0 := Lnat_of_gt (by omega)
    rw [hgt, zero_mul]
  have hrhs : ∑ k ∈ Finset.range i, Lnat i (k + 1) * (f k + 2 * f (k + 1) + f (k + 2)) =
      (∑ k ∈ Finset.range i, Lnat i (k + 1) * f k) +
      2 * (∑ k ∈ Finset.range i, Lnat i (k + 1) * f (k + 1)) +
      (∑ k ∈ Finset.range i, Lnat i (k + 1) * f (k + 2)) := by
    have hcongr : ∀ k ∈ Finset.range i,
        Lnat i (k + 1) * (f k + 2 * f (k + 1) + f (k + 2)) =
        Lnat i (k + 1) * f k + 2 * (Lnat i (k + 1) * f (k + 1)) + Lnat i (k + 1) * f (k + 2) := by
      intro k _
      ring
    rw [Finset.sum_congr rfl hcongr]
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hs1, hs2, hrhs]
  linarith [hs3]

private lemma sum_Lnat_mul_Lnat_aux (i : ℕ) :
    ∀ j : ℕ, ∑ k ∈ Finset.range (i + 1), Lnat i k * Lnat j k = Lnat (i + j) 0 := by
  induction i with
  | zero =>
    intro j
    simp [Lnat_diag]
  | succ i ih =>
    intro j
    rw [sum_Lnat_succ_mul i (fun k => Lnat j k)]
    rw [← Lnat_succ_zero j]
    have hcongr : ∀ k ∈ Finset.range i,
        Lnat i (k + 1) * (Lnat j k + 2 * Lnat j (k + 1) + Lnat j (k + 2)) =
        Lnat i (k + 1) * Lnat (j + 1) (k + 1) := by
      intro k _
      rw [Lnat_succ_succ]
    rw [Finset.sum_congr rfl hcongr]
    rw [add_comm (Lnat i 0 * Lnat (j + 1) 0),
      ← Finset.sum_range_succ' (fun k => Lnat i k * Lnat (j + 1) k) i]
    rw [ih (j + 1)]
    have hadd : i + (j + 1) = i + 1 + j := by omega
    rw [hadd]

lemma sum_Lnat_mul_Lnat (i j : ℕ) :
    ∑ k ∈ Finset.range (i + 1), Lnat i k * Lnat j k = (catalan (i + j) : ℤ) := by
  rw [sum_Lnat_mul_Lnat_aux, Lnat_zero]

private lemma Anat_zero_zero_add_one : Anat 0 0 + Anat 1 0 = 0 := by
  simp [Anat]

private lemma Anat_zero_succ_add_one (j : ℕ) :
    Anat 0 (j + 1) + Anat 1 (j + 1) = Anat 0 j := by
  cases j with
  | zero => simp [Anat]
  | succ j => simp [Anat]

private lemma Anat_rec_zero (m : ℕ) :
    Anat m 0 + 2 * Anat (m + 1) 0 + Anat (m + 2) 0 = 0 := by
  simp only [Anat, Nat.zero_le, ↓reduceIte, Nat.sub_zero, Nat.add_zero, mul_zero,
    Nat.choose_zero_right, Nat.cast_one, mul_one]
  ring

private lemma choose_pascal2_alt (n k : ℕ) :
    ((n + 2).choose (k + 2) : ℤ) - 2 * ((n + 1).choose (k + 2) : ℤ) + (n.choose (k + 2) : ℤ) =
      (n.choose k : ℤ) := by
  have h1 : (n + 2).choose (k + 2) = (n + 1).choose (k + 1) + (n + 1).choose (k + 2) :=
    Nat.choose_succ_succ (n + 1) (k + 1)
  have h2 : (n + 1).choose (k + 2) = n.choose (k + 1) + n.choose (k + 2) :=
    Nat.choose_succ_succ n (k + 1)
  have h3 : (n + 1).choose (k + 1) = n.choose k + n.choose (k + 1) :=
    Nat.choose_succ_succ n k
  have h1z : ((n + 2).choose (k + 2) : ℤ) =
      ((n + 1).choose (k + 1) : ℤ) + ((n + 1).choose (k + 2) : ℤ) := by exact_mod_cast h1
  have h2z : ((n + 1).choose (k + 2) : ℤ) =
      (n.choose (k + 1) : ℤ) + (n.choose (k + 2) : ℤ) := by exact_mod_cast h2
  have h3z : ((n + 1).choose (k + 1) : ℤ) =
      (n.choose k : ℤ) + (n.choose (k + 1) : ℤ) := by exact_mod_cast h3
  linarith

private lemma Anat_rec_succ (m j : ℕ) :
    Anat m (j + 1) + 2 * Anat (m + 1) (j + 1) + Anat (m + 2) (j + 1) = Anat (m + 1) j := by
  rcases lt_trichotomy (m + 1) j with hlt | heq | hgt
  · have h1 : ¬ j + 1 ≤ m := by omega
    have h2 : ¬ j + 1 ≤ m + 1 := by omega
    have h3 : ¬ j + 1 ≤ m + 2 := by omega
    have h4 : ¬ j ≤ m + 1 := by omega
    simp [Anat, h1, h2, h3, h4]
  · subst heq
    have h1 : ¬ m + 1 + 1 ≤ m := by omega
    have h2 : ¬ m + 1 + 1 ≤ m + 1 := by omega
    have h3 : m + 1 + 1 ≤ m + 2 := by omega
    have h4 : m + 1 ≤ m + 1 := le_rfl
    simp only [Anat, h1, h2, h3, h4, ↓reduceIte]
    have hs1 : m + 2 - (m + 1 + 1) = 0 := by omega
    have hs2 : m + 1 - (m + 1) = 0 := by omega
    have hc1 : m + 2 + (m + 1 + 1) = 2 * (m + 1 + 1) := by omega
    have hc2 : m + 1 + (m + 1) = 2 * (m + 1) := by omega
    rw [hs1, hs2, hc1, hc2]
    simp
  · by_cases hm : m = j
    · subst hm
      have h1 : ¬ m + 1 ≤ m := by omega
      have h2 : m + 1 ≤ m + 1 := le_rfl
      have h3 : m + 1 ≤ m + 2 := by omega
      have h4 : m ≤ m + 1 := by omega
      simp only [Anat, h1, h2, h3, h4, ↓reduceIte]
      have hs1 : m + 1 - (m + 1) = 0 := by omega
      have hs2 : m + 2 - (m + 1) = 1 := by omega
      have hs3 : m + 1 - m = 1 := by omega
      have hc1 : m + 1 + (m + 1) = 2 * (m + 1) := by omega
      have hc2 : m + 2 + (m + 1) = 2 * (m + 1) + 1 := by omega
      have hc3 : m + 1 + m = 2 * m + 1 := by omega
      rw [hs1, hs2, hs3, hc1, hc2, hc3]
      simp only [pow_zero, pow_one, Nat.choose_self, Nat.cast_one, mul_one,
        Nat.choose_succ_self_right]
      push_cast
      ring
    · have hle : j + 1 ≤ m := by omega
      have h1 : j + 1 ≤ m := hle
      have h2 : j + 1 ≤ m + 1 := by omega
      have h3 : j + 1 ≤ m + 2 := by omega
      have h4 : j ≤ m + 1 := by omega
      simp only [Anat, h1, h2, h3, h4, ↓reduceIte]
      set d := m - (j + 1)
      have hs2 : m + 1 - (j + 1) = d + 1 := by omega
      have hs3 : m + 2 - (j + 1) = d + 2 := by omega
      have hs4 : m + 1 - j = d + 2 := by omega
      have hc1 : m + (j + 1) = m + j + 1 := by omega
      have hc2 : m + 1 + (j + 1) = m + j + 2 := by omega
      have hc3 : m + 2 + (j + 1) = m + j + 3 := by omega
      have hc4 : m + 1 + j = m + j + 1 := by omega
      have hk1 : 2 * (j + 1) = 2 * j + 2 := by omega
      rw [hs2, hs3, hs4, hc1, hc2, hc3, hc4, hk1]
      have hp := choose_pascal2_alt (m + j + 1) (2 * j)
      have hpow1 : (-1 : ℤ) ^ (d + 1) = -(-1 : ℤ) ^ d := by ring
      have hpow2 : (-1 : ℤ) ^ (d + 2) = (-1 : ℤ) ^ d := by ring
      rw [hpow1, hpow2]
      have ha : m + j + 1 + 1 = m + j + 2 := by ring
      have hb : m + j + 1 + 2 = m + j + 3 := by ring
      rw [ha, hb] at hp
      calc
        (-1 : ℤ) ^ d * ((m + j + 1).choose (2 * j + 2) : ℤ) +
            2 * (-(-1 : ℤ) ^ d * ((m + j + 2).choose (2 * j + 2) : ℤ)) +
            (-1 : ℤ) ^ d * ((m + j + 3).choose (2 * j + 2) : ℤ)
          = (-1 : ℤ) ^ d * (((m + j + 3).choose (2 * j + 2) : ℤ) -
              2 * ((m + j + 2).choose (2 * j + 2) : ℤ) +
              ((m + j + 1).choose (2 * j + 2) : ℤ)) := by ring
        _ = (-1 : ℤ) ^ d * ((m + j + 1).choose (2 * j) : ℤ) := by rw [hp]

private lemma sum_Lnat_mul_Anat_aux (i : ℕ) :
    ∀ j : ℕ, ∑ k ∈ Finset.range (i + 1), Lnat i k * Anat k j = if i = j then 1 else 0 := by
  induction i with
  | zero =>
    intro j
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Lnat_diag, one_mul]
    cases j with
    | zero => simp [Anat]
    | succ j => simp [Anat]
  | succ i ih =>
    intro j
    rw [sum_Lnat_succ_mul i (fun k => Anat k j)]
    cases j with
    | zero =>
      rw [Anat_zero_zero_add_one, mul_zero, zero_add]
      have hzero : ∀ k ∈ Finset.range i,
          Lnat i (k + 1) * (Anat k 0 + 2 * Anat (k + 1) 0 + Anat (k + 2) 0) = 0 := by
        intro k _
        rw [Anat_rec_zero, mul_zero]
      rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero]
      simp
    | succ j =>
      rw [Anat_zero_succ_add_one]
      have hcongr : ∀ k ∈ Finset.range i,
          Lnat i (k + 1) * (Anat k (j + 1) + 2 * Anat (k + 1) (j + 1) + Anat (k + 2) (j + 1)) =
          Lnat i (k + 1) * Anat (k + 1) j := by
        intro k _
        rw [Anat_rec_succ]
      rw [Finset.sum_congr rfl hcongr]
      rw [add_comm (Lnat i 0 * Anat 0 j),
        ← Finset.sum_range_succ' (fun k => Lnat i k * Anat k j) i]
      rw [ih j]
      simp

lemma sum_Lnat_mul_Anat (i j : ℕ) :
    ∑ k ∈ Finset.range (i + 1), Lnat i k * Anat k j = if i = j then 1 else 0 :=
  sum_Lnat_mul_Anat_aux i j

private lemma Anat_col_one_mod_two (k : ℕ) :
    Anat k 1 % 2 = if k % 4 = 1 ∨ k % 4 = 2 then 1 else 0 := by
  cases k with
  | zero => simp [Anat]
  | succ k =>
    have hle : 1 ≤ k + 1 := by omega
    simp only [Anat, hle, ↓reduceIte, mul_one]
    have hpow : ((-1 : ℤ) ^ (k + 1 - 1) * ((k + 1 + 1).choose 2 : ℤ)) % 2 =
        ((k + 2).choose 2 : ℤ) % 2 := by
      have hm : (-1 : ℤ) ^ (k + 1 - 1) % 2 = 1 := by
        rcases Nat.even_or_odd (k + 1 - 1) with he | ho
        · rw [he.neg_one_pow]; norm_num
        · rw [ho.neg_one_pow]; norm_num
      rw [Int.mul_emod, hm, one_mul, Int.emod_emod]
    have hadd : k + 1 + 1 = k + 2 := by omega
    rw [hadd] at hpow
    rw [hpow]
    have h2 : ((k + 2).choose 2 : ℕ) = (k + 2) * (k + 1) / 2 := Nat.choose_two_right (k + 2)
    have hdvd : 2 ∣ (k + 2) * (k + 1) := by
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · refine ⟨(m + 1) * (2 * m + 1), ?_⟩; ring
      · refine ⟨(2 * m + 3) * (m + 1), ?_⟩; ring
    have hmul : 2 * ((k + 2).choose 2) = (k + 2) * (k + 1) := by
      rw [h2, Nat.mul_div_cancel' hdvd]
    set q := (k + 1) / 4
    set r := (k + 1) % 4
    have hdiv : k + 1 = 4 * q + r := by omega
    have hdiv2 : k + 2 = 4 * q + r + 1 := by omega
    have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases hr with hr | hr | hr | hr
    · have hc0 : (k + 2).choose 2 = 2 * (4 * q ^ 2 + q) := by
        have : (k + 2) * (k + 1) = 2 * (2 * (4 * q ^ 2 + q)) := by
          rw [hdiv, hdiv2, hr]; ring
        omega
      have hmod : ((k + 2).choose 2 : ℤ) % 2 = 0 := by
        rw [hc0]; push_cast; exact Int.mul_emod_right 2 _
      rw [hmod]
      simp [hr]
    · have hc1 : (k + 2).choose 2 = 2 * (4 * q ^ 2 + 3 * q) + 1 := by
        have : (k + 2) * (k + 1) = 2 * (2 * (4 * q ^ 2 + 3 * q) + 1) := by
          rw [hdiv, hdiv2, hr]; ring
        omega
      have hmod : ((k + 2).choose 2 : ℤ) % 2 = 1 := by
        rw [hc1]; push_cast; rw [Int.add_emod, Int.mul_emod_right]; norm_num
      rw [hmod]
      simp [hr]
    · have hc2 : (k + 2).choose 2 = 2 * (4 * q ^ 2 + 5 * q + 1) + 1 := by
        have : (k + 2) * (k + 1) = 2 * (2 * (4 * q ^ 2 + 5 * q + 1) + 1) := by
          rw [hdiv, hdiv2, hr]; ring
        omega
      have hmod : ((k + 2).choose 2 : ℤ) % 2 = 1 := by
        rw [hc2]; push_cast; rw [Int.add_emod, Int.mul_emod_right]; norm_num
      rw [hmod]
      simp [hr]
    · have hc3 : (k + 2).choose 2 = 2 * (4 * q ^ 2 + 7 * q + 3) := by
        have : (k + 2) * (k + 1) = 2 * (2 * (4 * q ^ 2 + 7 * q + 3)) := by
          rw [hdiv, hdiv2, hr]; ring
        omega
      have hmod : ((k + 2).choose 2 : ℤ) % 2 = 0 := by
        rw [hc3]; push_cast; exact Int.mul_emod_right 2 _
      rw [hmod]
      simp [hr]

lemma sum_Anat_col_one_mod_two (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), Anat k 1) % 2 = if n % 4 = 1 then 1 else 0 := by
  induction n with
  | zero => simp [Anat]
  | succ n ih =>
    rw [Finset.sum_range_succ, Int.add_emod, ih, Anat_col_one_mod_two (n + 1)]
    omega

end Part2


namespace Part3

open scoped Matrix

private lemma prod_one_add_two_mul_mod_four {m : ℕ} (s : Finset (Fin m)) (f : Fin m → ℤ) :
    (∏ i ∈ s, (1 + 2 * f i)) % 4 = (1 + 2 * ∑ i ∈ s, f i) % 4 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    rw [Int.mul_emod, ih, ← Int.mul_emod]
    have h : (1 + 2 * f a) * (1 + 2 * ∑ i ∈ s, f i) =
        1 + 2 * (f a + ∑ i ∈ s, f i) + 4 * (f a * ∑ i ∈ s, f i) := by ring
    rw [h]
    omega

lemma det_one_add_two_smul_mod_four {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) :
    (1 + (2 : ℤ) • M).det % 4 = (1 + 2 * M.trace) % 4 := by
  rw [Matrix.det_apply']
  simp only [Int.cast_id]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Equiv.Perm (Fin m)))]
  have h_one : ((Equiv.Perm.sign (1 : Equiv.Perm (Fin m)) : ℤ) *
      ∏ i : Fin m, (1 + (2 : ℤ) • M) ((1 : Equiv.Perm (Fin m)) i) i) % 4 =
      (1 + 2 * M.trace) % 4 := by
    simp only [Equiv.Perm.sign_one, Units.val_one, one_mul, Equiv.Perm.coe_one,
      id_eq, Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul]
    rw [prod_one_add_two_mul_mod_four Finset.univ (fun i => M i i)]
    rfl
  have h_rest : (∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin m)),
      (Equiv.Perm.sign σ : ℤ) * ∏ i : Fin m, (1 + (2 : ℤ) • M) (σ i) i) % 4 = 0 := by
    apply Int.emod_eq_zero_of_dvd
    apply Finset.dvd_sum
    intro σ hσ
    have hne : σ ≠ 1 := (Finset.mem_erase.mp hσ).1
    have hex : ∃ i : Fin m, σ i ≠ i := by
      by_contra h
      push Not at h
      exact hne (Equiv.ext h)
    rcases hex with ⟨i, hi⟩
    have hj : σ (σ i) ≠ σ i := by
      intro hEq
      exact hi (σ.injective hEq)
    have hprod : (4 : ℤ) ∣ ∏ k : Fin m, (1 + (2 : ℤ) • M) (σ k) k := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hj_mem : σ i ∈ Finset.univ.erase i :=
        Finset.mem_erase.mpr ⟨hi, Finset.mem_univ (σ i)⟩
      rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem]
      have h1 : (1 + (2 : ℤ) • M) (σ i) i = 2 * M (σ i) i := by
        rw [Matrix.add_apply, Matrix.one_apply_ne hi, Matrix.smul_apply, smul_eq_mul, zero_add]
      have h2 : (1 + (2 : ℤ) • M) (σ (σ i)) (σ i) = 2 * M (σ (σ i)) (σ i) := by
        rw [Matrix.add_apply, Matrix.one_apply_ne hj, Matrix.smul_apply, smul_eq_mul, zero_add]
      rw [h1, h2]
      refine ⟨M (σ i) i * M (σ (σ i)) (σ i) *
        ∏ k ∈ (Finset.univ.erase i).erase (σ i), (1 + (2 : ℤ) • M) (σ k) k, ?_⟩
      ring
    exact dvd_mul_of_dvd_right hprod _
  rw [Int.add_emod, h_one, h_rest, add_zero, Int.emod_emod]

private lemma sum_mod_two_congr {α : Type*} [DecidableEq α] (s : Finset α) (f g : α → ℤ)
    (h : ∀ x ∈ s, f x % 2 = g x % 2) :
    (∑ x ∈ s, f x) % 2 = (∑ x ∈ s, g x) % 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha_eq : f a % 2 = g a % 2 := h a (Finset.mem_insert_self a s)
    have hs_eq : (∑ x ∈ s, f x) % 2 = (∑ x ∈ s, g x) % 2 :=
      ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
    omega

lemma trace_mul_symm_mul_transpose_mod_two {m : ℕ} (A E : Matrix (Fin m) (Fin m) ℤ)
    (hE : E.IsSymm) :
    (A * E * Aᵀ).trace % 2 = (∑ i : Fin m, (∑ k : Fin m, A k i) * E i i) % 2 := by
  have htr : (A * E * Aᵀ).trace =
      ∑ k : Fin m, ∑ i : Fin m, ∑ j : Fin m, A k i * E i j * A k j := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    congr 1; ext k
    exact Finset.sum_comm
  rw [htr]
  have h_row : ∀ k : Fin m,
      (∑ i : Fin m, ∑ j : Fin m, A k i * E i j * A k j) % 2 =
      (∑ i : Fin m, A k i * E i i) % 2 := by
    intro k
    have hsplit : ∀ i j : Fin m,
        A k i * E i j * A k j =
        (if i = j then A k i * E i j * A k j else 0) +
        ((if i < j then A k i * E i j * A k j else 0) +
         (if j < i then A k i * E i j * A k j else 0)) := by
      intro i j
      rcases lt_trichotomy i j with hij | rfl | hji
      · simp [hij, ne_of_lt hij, not_lt_of_gt hij]
      · simp
      · simp [hji, ne_of_gt hji, not_lt_of_gt hji]
    have hexp : (∑ i : Fin m, ∑ j : Fin m, A k i * E i j * A k j) =
        ∑ i : Fin m, ∑ j : Fin m,
          ((if i = j then A k i * E i j * A k j else 0) +
          ((if i < j then A k i * E i j * A k j else 0) +
           (if j < i then A k i * E i j * A k j else 0))) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hsplit i j
    rw [hexp]
    simp only [Finset.sum_add_distrib]
    have hdiag : (∑ i : Fin m, ∑ j : Fin m, if i = j then A k i * E i j * A k j else 0) =
        ∑ i : Fin m, A k i * E i i * A k i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_ite_eq]
      simp
    have hsymm : (∑ i : Fin m, ∑ j : Fin m, if j < i then A k i * E i j * A k j else 0) =
        ∑ i : Fin m, ∑ j : Fin m, if i < j then A k i * E i j * A k j else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hEij : E j i = E i j := by
        have := congr_fun (congr_fun hE i) j
        simpa [Matrix.transpose_apply] using this
      split_ifs with h
      · rw [hEij]; ring
      · rfl
    rw [hdiag, hsymm]
    have h2 : ((∑ i : Fin m, ∑ j : Fin m, if i < j then A k i * E i j * A k j else 0) +
        (∑ i : Fin m, ∑ j : Fin m, if i < j then A k i * E i j * A k j else 0)) % 2 = 0 := by
      omega
    rw [Int.add_emod, h2, add_zero, Int.emod_emod]
    apply sum_mod_two_congr
    intro i _
    have hsq : A k i * E i i * A k i = (A k i * A k i) * E i i := by ring
    rw [hsq]
    rcases Int.emod_two_eq_zero_or_one (A k i) with hx | hx
    · have h0 : (A k i * A k i) % 2 = 0 := by rw [Int.mul_emod, hx]; norm_num
      rw [Int.mul_emod, h0, zero_mul, Int.zero_emod]
      rw [Int.mul_emod, hx, zero_mul, Int.zero_emod]
    · have h1 : (A k i * A k i) % 2 = 1 := by rw [Int.mul_emod, hx]; norm_num
      rw [Int.mul_emod, h1, one_mul, Int.emod_emod]
      rw [Int.mul_emod, hx, one_mul, Int.emod_emod]
  rw [sum_mod_two_congr Finset.univ _ _ (fun k _ => h_row k)]
  congr 1
  rw [Finset.sum_comm]
  congr 1; ext i
  rw [Finset.sum_mul]

lemma det_pascal_mul_hankel (n : ℕ) (f g : ℕ → ℤ)
    (hfg : ∀ m, f m = ∑ j ∈ Finset.range (m + 1), (m.choose j : ℤ) * g j) :
    (Matrix.of fun i j : Fin (n + 1) => f (i + j)).det =
      (Matrix.of fun i j : Fin (n + 1) => g (i + j)).det := by
  let P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
    Matrix.of fun i r => (i.val.choose r.val : ℤ)
  let Hg : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
    Matrix.of fun i j => g (i.val + j.val)
  let Hf : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
    Matrix.of fun i j => f (i.val + j.val)
  have hP_tri : P.IsLowerTriangular := by
    intro i j hij
    have hij' : i.val < j.val := hij
    change (i.val.choose j.val : ℤ) = 0
    rw [Nat.choose_eq_zero_of_lt hij']
    simp
  have hP_det : P.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular P hP_tri]
    simp [P]
  have h_mul : P * Hg * Pᵀ = Hf := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, P, Hg, Hf]
    have h_inner : ∀ r : Fin (n + 1),
        (∑ s : Fin (n + 1), (i.val.choose s.val : ℤ) * g (s.val + r.val)) =
        ∑ s ∈ Finset.range (i.val + 1), (i.val.choose s : ℤ) * g (s + r.val) := by
      intro r
      rw [Fin.sum_univ_eq_sum_range (fun s => (i.val.choose s : ℤ) * g (s + r.val))]
      symm
      apply Finset.sum_subset
      · intro s hs
        rw [Finset.mem_range] at hs ⊢
        omega
      · intro s _ hs
        rw [Finset.mem_range, not_lt] at hs
        rw [Nat.choose_eq_zero_of_lt hs]
        simp
    simp_rw [h_inner]
    rw [Fin.sum_univ_eq_sum_range (fun r =>
      (∑ s ∈ Finset.range (i.val + 1), (i.val.choose s : ℤ) * g (s + r)) * (j.val.choose r : ℤ))]
    have h_outer :
        (∑ r ∈ Finset.range (n + 1),
          (∑ s ∈ Finset.range (i.val + 1), (i.val.choose s : ℤ) * g (s + r)) *
            (j.val.choose r : ℤ)) =
        ∑ r ∈ Finset.range (j.val + 1),
          (∑ s ∈ Finset.range (i.val + 1), (i.val.choose s : ℤ) * g (s + r)) *
            (j.val.choose r : ℤ) := by
      symm
      apply Finset.sum_subset
      · intro r hr
        rw [Finset.mem_range] at hr ⊢
        omega
      · intro r _ hr
        rw [Finset.mem_range, not_lt] at hr
        rw [Nat.choose_eq_zero_of_lt hr]
        simp
    rw [h_outer]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have h_expand :
        (∑ s ∈ Finset.range (i.val + 1), ∑ r ∈ Finset.range (j.val + 1),
          (i.val.choose s : ℤ) * g (s + r) * (j.val.choose r : ℤ)) =
        ∑ m ∈ Finset.range (i.val + j.val + 1), ((i.val + j.val).choose m : ℤ) * g m := by
      rw [← Finset.sum_product' (s := Finset.range (i.val + 1)) (t := Finset.range (j.val + 1))
        (f := fun s r => (i.val.choose s : ℤ) * g (s + r) * (j.val.choose r : ℤ))]
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.range (i.val + 1) ×ˢ Finset.range (j.val + 1))
        (t := Finset.range (i.val + j.val + 1)) (g := fun p : ℕ × ℕ => p.1 + p.2)]
      · apply Finset.sum_congr rfl
        intro m _
        rw [Nat.add_choose_eq, Nat.cast_sum, Finset.sum_mul]
        have hcongr : ∀ p ∈ (Finset.range (i.val + 1) ×ˢ Finset.range (j.val + 1)).filter
            (fun p : ℕ × ℕ => p.1 + p.2 = m),
            (i.val.choose p.1 : ℤ) * g (p.1 + p.2) * (j.val.choose p.2 : ℤ) =
              ((i.val.choose p.1 * j.val.choose p.2 : ℕ) : ℤ) * g m := by
          intro p hp
          rw [Finset.mem_filter] at hp
          rw [hp.2]
          push_cast
          ring
        rw [Finset.sum_congr rfl hcongr]
        apply Finset.sum_subset
        · intro p hp
          rw [Finset.mem_filter] at hp
          exact Finset.HasAntidiagonal.mem_antidiagonal.mpr hp.2
        · intro p hp hpn
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
          rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hpn
          have hlt : i.val < p.1 ∨ j.val < p.2 := by omega
          rcases hlt with h | h
          · simp [Nat.choose_eq_zero_of_lt h]
          · simp [Nat.choose_eq_zero_of_lt h]
      · intro p hp
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
        rw [Finset.mem_range]
        omega
    rw [h_expand, hfg (i.val + j.val)]
  calc Hf.det = (P * Hg * Pᵀ).det := by rw [h_mul]
    _ = P.det * Hg.det * (Pᵀ).det := by rw [Matrix.det_mul, Matrix.det_mul]
    _ = Hg.det := by rw [Matrix.det_transpose, hP_det, one_mul, mul_one]

end Part3

namespace Final

open scoped Matrix

def Hc (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  Matrix.of fun i j => Part1.c (i.val + j.val)

def HC (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  Matrix.of fun i j => (catalan (i.val + j.val) : ℤ)

def He (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  Matrix.of fun i j => Part1.e (i.val + j.val)

def Lm (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  Matrix.of fun i k => Part2.Lnat i.val k.val

def Am (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  Matrix.of fun i k => Part2.Anat i.val k.val

lemma a_eq_det (n : ℕ) : OMA.S_oeis_a228456.a n = (Hc n).det := by
  unfold OMA.S_oeis_a228456.a Hc
  exact Part3.det_pascal_mul_hankel n OMA.S_oeis_a228456.b Part1.c
    (fun m => Part1.b_eq_binom_c m)

lemma Hc_eq (n : ℕ) : Hc n = HC n + (2 : ℤ) • He n := by
  ext i j
  simp only [Hc, HC, He, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  exact Part1.c_eq_catalan_add_two_e _

lemma LL_eq (n : ℕ) : Lm n * (Lm n)ᵀ = HC n := by
  ext i j
  have hi := i.isLt
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Lm, HC, Matrix.of_apply]
  rw [Fin.sum_univ_eq_sum_range (fun k => Part2.Lnat i.val k * Part2.Lnat j.val k) (n + 1)]
  rw [← Part2.sum_Lnat_mul_Lnat]
  symm
  apply Finset.sum_subset
  · intro k hk
    rw [Finset.mem_range] at hk ⊢
    omega
  · intro k _ hk
    rw [Finset.mem_range, not_lt] at hk
    rw [Part2.Lnat_of_gt (by omega)]
    simp

lemma LA_eq (n : ℕ) : Lm n * Am n = 1 := by
  ext i j
  have hi := i.isLt
  simp only [Matrix.mul_apply, Lm, Am, Matrix.of_apply, Matrix.one_apply]
  rw [Fin.sum_univ_eq_sum_range (fun k => Part2.Lnat i.val k * Part2.Anat k j.val) (n + 1)]
  have hsub : (∑ k ∈ Finset.range (n + 1), Part2.Lnat i.val k * Part2.Anat k j.val) =
      ∑ k ∈ Finset.range (i.val + 1), Part2.Lnat i.val k * Part2.Anat k j.val := by
    symm
    apply Finset.sum_subset
    · intro k hk
      rw [Finset.mem_range] at hk ⊢
      omega
    · intro k _ hk
      rw [Finset.mem_range, not_lt] at hk
      rw [Part2.Lnat_of_gt (by omega)]
      simp
  rw [hsub, Part2.sum_Lnat_mul_Anat]
  rcases eq_or_ne i j with h | h
  · subst h
    simp
  · have h' : i.val ≠ j.val := fun e => h (Fin.ext e)
    rw [if_neg h', if_neg h]

lemma AL_eq (n : ℕ) : Am n * Lm n = 1 := mul_eq_one_comm.mp (LA_eq n)

lemma Am_det (n : ℕ) : (Am n).det = 1 := by
  have htri : (Am n).IsLowerTriangular := by
    intro i j hij
    have hij' : i.val < j.val := hij
    change Part2.Anat i.val j.val = 0
    exact Part2.Anat_of_gt hij'
  rw [Matrix.det_of_isLowerTriangular (Am n) htri]
  simp [Am, Part2.Anat_diag]

lemma conj_eq (n : ℕ) : Am n * Hc n * (Am n)ᵀ = 1 + (2 : ℤ) • (Am n * He n * (Am n)ᵀ) := by
  have h1 : Am n * (Lm n * (Lm n)ᵀ) * (Am n)ᵀ = 1 := by
    rw [← Matrix.mul_assoc, AL_eq, Matrix.one_mul, ← Matrix.transpose_mul, AL_eq,
      Matrix.transpose_one]
  rw [Hc_eq, ← LL_eq, Matrix.mul_add, Matrix.add_mul, h1, Matrix.mul_smul, Matrix.smul_mul]

lemma a_mod_four (n : ℕ) :
    OMA.S_oeis_a228456.a n % 4 = (1 + 2 * (Am n * He n * (Am n)ᵀ).trace) % 4 := by
  have hdet : (Hc n).det = (Am n * Hc n * (Am n)ᵀ).det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Am_det]
    ring
  rw [a_eq_det, hdet, conj_eq]
  exact Part3.det_one_add_two_smul_mod_four _

lemma He_symm (n : ℕ) : (He n).IsSymm :=
  Matrix.IsSymm.ext fun i j => by
    simp only [He, Matrix.of_apply]
    rw [add_comm]

lemma trace_even (n : ℕ) (hn : n % 4 ≠ 1) : (Am n * He n * (Am n)ᵀ).trace % 2 = 0 := by
  rw [Part3.trace_mul_symm_mul_transpose_mod_two (Am n) (He n) (He_symm n)]
  simp only [Am, He, Matrix.of_apply]
  have hin : ∀ i : ℕ, (∑ k : Fin (n + 1), Part2.Anat k.val i) =
      ∑ k ∈ Finset.range (n + 1), Part2.Anat k i :=
    fun i => Fin.sum_univ_eq_sum_range (fun k => Part2.Anat k i) (n + 1)
  simp only [hin]
  rw [Fin.sum_univ_eq_sum_range
    (fun i => (∑ k ∈ Finset.range (n + 1), Part2.Anat k i) * Part1.e (i + i)) (n + 1)]
  rw [Part3.sum_mod_two_congr (Finset.range (n + 1)) _
    (fun i => if i = 1 then ∑ k ∈ Finset.range (n + 1), Part2.Anat k 1 else 0) ?_]
  · simp only [Finset.sum_ite_eq', Finset.mem_range]
    split_ifs
    · have h := Part2.sum_Anat_col_one_mod_two n
      rw [if_neg hn] at h
      exact h
    · simp
  · intro i _
    rw [← two_mul]
    by_cases h : i = 1
    · subst h
      rw [if_pos rfl, Int.mul_emod, Part1.e_two_mul_mod_two, if_pos rfl]
      simp
    · rw [if_neg h, Int.mul_emod, Part1.e_two_mul_mod_two, if_neg h]
      simp

end Final

theorem OMA.solution : OMA.R_oeis_a228456_R1.H2 := by
  intro n hn
  have h4 := Final.a_mod_four n
  have h2 := Final.trace_even n hn
  omega
