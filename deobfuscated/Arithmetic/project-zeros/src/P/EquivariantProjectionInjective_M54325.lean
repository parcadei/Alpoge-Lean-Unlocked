module
public import P.RationalMatrixAlgebraConditions_M09698

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.UniformResidueMeasure

theorem equivariant_projection_injective {κ m N n : ℕ} {𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ)} (hinj : Function.Injective (domain_weight_vector 𝓔 N))
    {valuation_range : ℝ} (hR : ∀ x α, |(domain_weight_vector 𝓔 N x α : ℝ)| ≤ valuation_range) (hn : 2 * valuation_range < (2 : ℝ) ^ n) :
    Function.Injective fun (x : EquivariantDomainMap 𝓔 N) (α : NormalizedWeightCoordinates κ m) => ((domain_weight_vector 𝓔 N x α : ℤ) : ZMod (2 ^ n)) := by
  intro x y hxy
  apply hinj
  funext α
  have h : ((domain_weight_vector 𝓔 N x α : ℤ) : ZMod (2 ^ n)) = ((domain_weight_vector 𝓔 N y α : ℤ) : ZMod (2 ^ n)) := congrFun hxy α
  have hd : ((2 ^ n : ℕ) : ℤ) ∣ domain_weight_vector 𝓔 N y α - domain_weight_vector 𝓔 N x α :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub (domain_weight_vector 𝓔 N x α) (domain_weight_vector 𝓔 N y α) (2 ^ n)).1 h
  have hr : |(domain_weight_vector 𝓔 N y α : ℝ) - domain_weight_vector 𝓔 N x α| < (2 : ℝ) ^ n :=
    calc |(domain_weight_vector 𝓔 N y α : ℝ) - domain_weight_vector 𝓔 N x α| ≤ |(domain_weight_vector 𝓔 N y α : ℝ)| + |(domain_weight_vector 𝓔 N x α : ℝ)| := abs_sub _ _
      _ ≤ valuation_range + valuation_range := add_le_add (hR y α) (hR x α)
      _ = 2 * valuation_range := by ring
      _ < 2 ^ n := hn
  have hz : |domain_weight_vector 𝓔 N y α - domain_weight_vector 𝓔 N x α| < ((2 ^ n : ℕ) : ℤ) := by
    have : ((|domain_weight_vector 𝓔 N y α - domain_weight_vector 𝓔 N x α| : ℤ) : ℝ) < (((2 ^ n : ℕ) : ℤ) : ℝ) := by
      rw [Int.cast_abs]
      push_cast
      exact hr
    exact_mod_cast this
  have := Int.eq_zero_of_abs_lt_dvd hd hz
  linarith

end ExtendedRiemannHypothesis_1.Filter.UniformResidueMeasure
