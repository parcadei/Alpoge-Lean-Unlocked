import P.CMFieldProperties_M78056

noncomputable section
namespace w_arith.SmoothCurve_1
open PolynomialLinearAlgebra_1 Module NumberField IsDedekindDomain
open scoped LaurentSeries

def uniform_bound_with_two_nat_three_real_params (g r : ℕ) (a b B : ℝ) : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] (C : SmoothCurve_1 F) (x : C.FieldValuedPoint) (j : C.field →ₐ[F] F⸨X⸩) (S : Finset (HeightOneSpectrum (𝓞 F))),
  finrank ℚ F ≤ r → C.prime_matrix_condition_of_siegel_geometry = g → is_local_expansion x j → C.uniform_mordell_bound_1 S → ∀ m : ℕ, 0 < m →
    laurent_subalgebra_height_bound m (exists_countable_compatible_extension (regular_away_from_pole_algebra j) E) (m * finrank F E *
      (a * ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) + b * Real.log |(discr F : ℝ)| + B))

def weighted_order_bound : Prop := (∀ n : ℕ, 0 < n → ∀ a < (1 : ℝ), ∀ b B, ¬ uniform_bound_with_two_nat_three_real_params (2 * n + 1 - n.gcd 4) 1 a b B) ∧
  ∀ g r : ℕ, 2 ≤ g → 2 ≤ r → ∀ b < (1 : ℝ), ∀ a B, ¬ uniform_bound_with_two_nat_three_real_params g r a b B

end w_arith.SmoothCurve_1
