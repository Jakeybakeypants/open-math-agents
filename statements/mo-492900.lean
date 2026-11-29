import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# A functional equation related to a problem for Markov processes

Source: https://mathoverflow.net/questions/492900

Let `G(z) := P(Z > z)` for real `z`, where `Z ~ N(0, 1)`. Let `D` be the set of all continuous
strictly decreasing functions from `(0, ∞)` onto `(0, ∞)`. For `g ∈ D`, let `h_g(x) := x - g(x)`
for `x > 0` (which is a continuous strictly increasing bijection from `(0, ∞)` onto `ℝ`).

The question asks whether there exists `g ∈ D` satisfying
`G(g⁻¹(t)) = G(h_g⁻¹(-t)) - G(h_g⁻¹(t))`
for all real `t > 0`.
-/

namespace OMA.S_mo_492900

/-- The upper tail probability `G(z) = P(Z > z)` of the standard normal distribution `N(0, 1)`. -/
noncomputable def G (z : ℝ) : ℝ :=
  (ProbabilityTheory.gaussianReal 0 1).real (Set.Ioi z)

/-- The class `D` of continuous strictly decreasing functions from `(0, ∞)` onto `(0, ∞)`. -/
def InD (g : ℝ → ℝ) : Prop :=
  ContinuousOn g (Set.Ioi 0) ∧ StrictAntiOn g (Set.Ioi 0) ∧ g '' Set.Ioi 0 = Set.Ioi 0

/-- The auxiliary function `h_g(x) = x - g(x)`. -/
def h (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  x - g x

/-- Does there exist a continuous strictly decreasing bijection `g` from `(0, ∞)` onto `(0, ∞)`
such that `G(g⁻¹(t)) = G(h_g⁻¹(-t)) - G(h_g⁻¹(t))` for all `t > 0`? -/
theorem main :
    ∃ g : ℝ → ℝ, InD g ∧
      ∀ t : ℝ, 0 < t →
        G (Function.invFunOn g (Set.Ioi 0) t) =
          G (Function.invFunOn (h g) (Set.Ioi 0) (-t)) -
          G (Function.invFunOn (h g) (Set.Ioi 0) t) := by
  sorry

end OMA.S_mo_492900
