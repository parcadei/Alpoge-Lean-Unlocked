import P.EnergyGapLePerturbedNormSq_M00823

namespace ExplicitBounds_1.ArithmeticCoordinates
open NumberField Module w_arith _root_.AbcStatement_1

theorem Statement_5 (δ : ℕ) (K : Type) [Field K] [NumberField K]
    (i : K →+* PlaneModel_1.Alg_100) (G : MvPolynomial (Fin 2) K) (η : ℝ) (hδ : G.totalDegree ≤ δ)
    (hG : PlaneModel_1.HasLargeHeight_1 (MvPolynomial.map i G)) (hη : ∀ m, ht (G.coeff m) ≤ η) (x y : K)
    (h : MvPolynomial.eval ![x, y] G = 0) :
    max (ht x) (ht y) ≤ (15 * δ * finrank ℚ K : ℝ) ^ (2 * 10 ^ 9 * finrank ℚ K) *
      (1 + η + Real.log |(discr K : ℝ)|) +
        (15 * δ * finrank ℚ K : ℝ) ^ (4 * 10 ^ 16 * finrank ℚ K) :=
  have both := energy_gap_le_perturbed_norm_sq _ δ K i G η rfl hδ hG hη ![x, y] h
  max_le (both 0) (both 1)

end ExplicitBounds_1.ArithmeticCoordinates
