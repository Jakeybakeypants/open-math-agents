import Mathlib

namespace OMA.S_oeis_a383229

/-- `k >= 1` is a record low-water mark of `|sin(k)^k|` (OEIS A383229). -/
def IsRecordLow (k : ℕ) : Prop :=
  1 ≤ k ∧ ∀ j : ℕ, 1 ≤ j → j < k →
    |(Real.sin (k : ℝ)) ^ k| < |(Real.sin (j : ℝ)) ^ j|

/-- `a` and `b` are consecutive terms of OEIS A383229. -/
def IsConsecutiveRecordLows (a b : ℕ) : Prop :=
  IsRecordLow a ∧ IsRecordLow b ∧ a < b ∧ ∀ k : ℕ, a < k → k < b → ¬ IsRecordLow k

/-- `p` is the numerator of a convergent `p_n / q_n` (`n >= 0`) to `Real.pi`
(OEIS A002485 starting from `3, 22, 333, 355, ...`). -/
def IsPiConvergentNum (p : ℕ) : Prop :=
  ∃ n : ℕ, (GenContFract.of Real.pi).nums n = (p : ℝ)

/-- `p` is the numerator of a semiconvergent `(p_{n-1} + m * p_n) / (q_{n-1} + m * q_n)`
(`n >= 0`, `1 <= m < a_{n+1}`) to `Real.pi`. -/
def IsPiSemiconvergentNum (p : ℕ) : Prop :=
  ∃ (n m : ℕ) (b : ℝ),
    (GenContFract.of Real.pi).partDens.get? n = some b ∧
    1 ≤ m ∧ (m : ℝ) < b ∧
    ((GenContFract.of Real.pi).contsAux n).a +
      (m : ℝ) * ((GenContFract.of Real.pi).contsAux (n + 1)).a = (p : ℝ)

/-- Conjecture (Jwalin Bhatt, OEIS A383229): Every forward difference of A383229 is a positive
integer multiple of the numerator of a convergent or semiconvergent to `Real.pi` (where the
initial `1/0` entry of A002485 accounts for the differences equal to `1` without allowing
arbitrary multiples of `1`). -/
theorem main :
    ∀ a b : ℕ, IsConsecutiveRecordLows a b →
      b - a = 1 ∨
        ∃ m p : ℕ, 0 < m ∧ (IsPiConvergentNum p ∨ IsPiSemiconvergentNum p) ∧ b - a = m * p := by
  sorry

end OMA.S_oeis_a383229
