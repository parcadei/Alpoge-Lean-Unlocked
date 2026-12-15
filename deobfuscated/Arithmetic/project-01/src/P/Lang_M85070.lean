import P.ArithmeticAction_M27021
import P.BoundedSpecialization_M77219
set_option autoImplicit false

namespace PolynomialHeightEstimates
open MvPolynomial ValuedFieldExtensions_3.Y

def valuation_coefficient_bound : Prop := ∀ M δ β r, 1 ≤ M → 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : dist_le_of_observable_family_close K M δ β r), f.GeneratedDegreeBound →
  ∃ (r' : ℕ) (u : GL (Fin (M + 1)) K) (g : dist_le_of_observable_family_close K M δ β r') (H : MvPolynomial (Fin (M + 1)) K), f.FilteredMatrixExpansion u g ∧
    (∃ e ≤ ack 7 (M + δ + β + Module.finrank ℚ K), H.IsHomogeneous e) ∧ ¬ f.padic_matrix_polynomial_condition (map (algebraMap K _) H) ∧ ∀ x : Fin (M + 1) → K, x ≠ 0 →
      f.power_series_evaluation_condition x → eval x H ≠ 0 → 1 + g.size ≤ (ack 7 (M + δ + β + Module.finrank ℚ K) : ℕ) * f.iff_exists_bounded_block_data x
def Lang_1 : Prop := ∀ N δ, 1 ≤ N → 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : ValuedPolynomial_5.ProjectiveEndomorphismData K N δ) (x : Fin (N + 1) → K),
  (∀ (G : MvPolynomial (Fin (N + 1)) K) e, G ≠ 0 → G.IsHomogeneous e → ∃ n, eval (f.arithmeticAction_1^[n] x) G ≠ 0) →
    ∃ (u : GL (Fin (N + 1)) K) (g : ValuedPolynomial_5.ProjectiveEndomorphismData K N δ), (∀ y, g.arithmeticAction_1 (u.1.mulVec y) = u.1.mulVec (f.arithmeticAction_1 y)) ∧
      1 + ValuedFieldExtensions_3.size g ≤ (ack 8 (N + δ + Module.finrank ℚ K) : ℕ) * f.iff_exists_bounded_block_data x

end PolynomialHeightEstimates
