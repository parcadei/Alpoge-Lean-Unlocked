import P.DifferentialGeneratingSystem_M58570
import P.NondegenerateEvaluationFrame_M04871

set_option autoImplicit false
namespace PolynomialMethods.growth_subalgebra
open Matrix finite_scale_index finite_scale_index.growth_subalgebra
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
open binary_lie_comparison_property (SeparatedWeightBounds)
variable {n l R : ℕ} {H : WeightedLieBasis n l} (σ : Std H) (s : Sc R H.L) (h : 99 ≤ R)
include σ s h
theorem exists_positive_level_bound : ∃ c ≤ CompatibleLevelOperators R 3, 0 < c ∧ (∀ {i j m ν}, InvariantPolynomialCorrespondence H i j m ν → m.natAbs ≤ c) ∧
    ∀ c', c ≤ c' → ∀ (A : Type) [CommRing A], IsUnit (c'.factorial : A) → SeparatedWeightHypotheses H A :=
  ⟨_, le_rfl, Nat.pow_pos (by omega), nat_abs_le_level_bound s h, fun _ e A _ u => (separated_weights_of_factorial_unit_1 σ s h e A u).1⟩
theorem exists_factorial_unit_threshold : ∃ c ≤ CompatibleLevelOperators R 3, 0 < c ∧ ∀ c', c ≤ c' → ∀ (A : Type) [CommRing A], IsUnit (c'.factorial : A) → SeparatedWeightHypotheses H A ∧ SeparatedWeightBounds H A :=
  ⟨_, le_rfl, Nat.pow_pos (by omega), fun _ e A _ u => (separated_weights_of_factorial_unit_1 σ s h e A u).imp_right And.left⟩
theorem eventually_separated_weights : ∃ c ≤ CompatibleLevelOperators R 3, ∀ c', c ≤ c' → ∀ (A : Type) [CommRing A], IsUnit (c'.factorial : A) → SeparatedWeightBounds H A :=
  ⟨_, le_rfl, fun _ e A _ u => (separated_weights_of_factorial_unit_1 σ s h e A u).2.1⟩
theorem exists_factorial_parametrization_threshold : ∃ c ≤ CompatibleLevelOperators R 3, ∀ c', c ≤ c' → ∀ (A : Type) [CommRing A], IsUnit (c'.factorial : A) → ConvexEquivariantParametrization H A :=
  ⟨_, le_rfl, fun _ e A _ u => (separated_weights_of_factorial_unit_1 σ s h e A u).2.2⟩
omit s in
theorem valuation_triple_comparison_le_one {i j m ν} (c : InvariantPolynomialCorrespondence H i j m ν) (k) : SeparatingRingProjections R 1 (ν k) := by
  obtain ⟨a, e⟩ := σ.base.1 k
  have := c.norm_sq_mul_pow_le_sum_of_squares a
  rw [e, single_one_dotProduct] at this
  rw [SeparatingRingProjections, pow_one]; omega
theorem scaled_det_nat_abs_le {c} {V : Matrix (Fin l) (Fin l) ℤ} (a : c ≤ CompatibleLevelOperators R 3) (b : ∀ k, ∃ i j m, H.wt i = Pi.single k 1 ∧ InvariantPolynomialCorrespondence H i j m (V k)) :
    c * V.det.natAbs ≤ CompatibleLevelOperators R 4 := (Nat.mul_le_mul a ((separating_projections_det h ((index_le_size σ).trans s.1) fun k j => let ⟨_, _, _, _, d⟩ := b k; valuation_triple_comparison_le_one σ h d j).exists_ring_maps_with_nilpotent_images h
      (by nlinarith [Nat.mul_le_mul h h]))).trans ((sq _).symm.trans_le (compatible_level_pow_le (e := 1) h (by rw [pow_one]; omega)))

end PolynomialMethods.growth_subalgebra
