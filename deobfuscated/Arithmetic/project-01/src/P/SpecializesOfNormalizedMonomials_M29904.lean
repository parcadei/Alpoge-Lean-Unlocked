import P.ProjectiveEndomorphismLowerBound_M01022
import P.DerivationCompatibilityOfRealizations_M55849
import P.InvariantSiegelFamily_M65379
set_option autoImplicit false

namespace ValuedPolynomial_5.BoundedSpecialization
open MvPolynomial Module E291425 AlgebraicCoordinates_1 AlgebraicCoordinates_1.C
noncomputable section
variable {K : Type} [Field K] [NumberField K] {δ : ℕ}

structure FiniteCoordinateOrbit (f : AlgebraicCoordinates_1.ProjectiveEndomorphismData K δ) (δ0 : 0 < δ) (D a : ℕ) (x : finite_coordinate_space K 2) : Type 1 where
  σ : Type
  [fin : Finite σ]
  C : σ → WittCoordinateLift (padic_matrix_set_transform K) 2
  mem_succ_of_bounded_iteration : σ → σ
  o : ∀ s, Over (disjoint_average_norm_dist_bounds f δ0) (C s) (C (mem_succ_of_bounded_iteration s))
  eve_101 : ∃ l, 0 < l ∧ l ≤ D ∧ ∀ s, mem_succ_of_bounded_iteration^[l] s = s
  all : ∃ s₀, ∀ s, ∃ j ≤ D, mem_succ_of_bounded_iteration^[j] s₀ = s
  le : ∀ s, (C s).e ≤ D
  transfer_definable_iff_from_distinguished_model : ∀ s, HasBoundedRelationComplexity (C s)
  co : ∀ s, ∃ O z, bou_100 (C s) O ∧ WeightedAutomorphyFactor (C s) O z ∧ ∃ j ≤ a, O.valuation_tuple_compatibility (C s).y (up (f.arithmeticAction_1^[j] x))
def theta_locus_cardinality_criterion : Prop := ∀ δ (δ0 : 0 < δ), ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : AlgebraicCoordinates_1.ProjectiveEndomorphismData K δ) (D : ℕ) (x : finite_coordinate_space K 2),
  x ≠ 0 → ¬ f.FermionicVacuumRelations x → ¬ GeneralPosition_1 D {y | ∃ j ≤ c * D ^ c, y = f.arithmeticAction_1^[j] x} → Nonempty (FiniteCoordinateOrbit f δ0 D (c * D ^ c) x)
def specializes_of_normalized_monomials {σ : Type} (mem_succ_of_bounded_iteration : σ → σ) {e : σ → ℕ} (ψ : ∀ s, AlgebraicCoordinates_1.DifferentialLieComparison K 1 (e s)) (z : σ × finite_coordinate_space K 1) : σ × finite_coordinate_space K 1 :=
  (mem_succ_of_bounded_iteration z.1, (ψ z.1).arithmeticAction_1 z.2)
def approximate_orbit_set {σ : Type} (T : σ × finite_coordinate_space K 1 → σ × finite_coordinate_space K 1) (δ : ℕ) (s : σ) (ε : ℝ) : Set (finite_coordinate_space K 1) :=
  {t | t ≠ 0 ∧ ∃ C : ℝ, ∀ n, ht (T^[n] (s, t)).2 ≤ ε * (δ : ℝ) ^ n + C}
def approximate_orbit_error_lower_bound : Prop := ∀ δ, 2 ≤ δ → ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (σ : Type) [Finite σ] (mem_succ_of_bounded_iteration : σ → σ) (e m : σ → ℕ)
  (ψ : ∀ s, AlgebraicCoordinates_1.DifferentialLieComparison K 1 (e s)) (D : ℕ) (ε : ℝ), (∃ s₀, ∀ s, ∃ j ≤ D, mem_succ_of_bounded_iteration^[j] s₀ = s) →
  (∀ s, 0 < m s ∧ m s ≤ D ∧ e s ≤ δ ^ 2 ∧ e s * m (mem_succ_of_bounded_iteration s) = δ * m s) →
  (∀ s, GeneralPosition_1 (c * finrank ℚ K ^ c) (approximate_orbit_set (specializes_of_normalized_monomials mem_succ_of_bounded_iteration ψ) δ s ε)) → 1 ≤ (δ : ℝ) ^ (c * (finrank ℚ K * D)) * ε
def arithmetic_polynomial_condition_112 : Prop := intermediate_field_height_condition_1 → approximate_orbit_error_lower_bound
def theta_valuation_condition : Prop := ∀ δ (δ0 : 0 < δ), 2 ≤ δ → ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : AlgebraicCoordinates_1.ProjectiveEndomorphismData K δ) (D a : ℕ)
  (x : finite_coordinate_space K 2) (ε : ℝ) (Z : FiniteCoordinateOrbit f δ0 D a x), ¬ f.FermionicVacuumRelations x → x ∈ coordinate_neighborhood f.derivation_compatibility_of_realizations ε → (∀ s, ¬ analytic_function_subring (Z.C s)) →
    1 ≤ (δ : ℝ) ^ (a + c * (finrank ℚ K * D) ^ c) * ε
def theta_valuation_of_analytic_differential : Prop := approximate_orbit_error_lower_bound → theta_valuation_condition
def number_field_elimination_condition : Prop := ∃ c : ℕ, ∀ δ (δ0 : 0 < δ), 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : AlgebraicCoordinates_1.ProjectiveEndomorphismData K δ) (P : WittCoordinateLift (padic_matrix_set_transform K) 2)
  (O : Place_1 (padic_matrix_set_transform K) P.Φ) (z : P.Φ) (x : finite_coordinate_space K 2) (ε : ℝ), Over (disjoint_average_norm_dist_bounds f δ0) P P → HasBoundedRelationComplexity P → analytic_function_subring P → bou_100 P O → WeightedAutomorphyFactor P O z →
    O.valuation_tuple_compatibility P.y (up x) → ¬ f.FermionicVacuumRelations x → x ∈ coordinate_neighborhood f.derivation_compatibility_of_realizations ε → 1 ≤ (δ : ℝ) ^ (c * (finrank ℚ K * P.e) ^ c) * ε
def has_bounded_valuation_representation : Prop := ∀ (K : Type) [Field K] [NumberField K] (P : WittCoordinateLift (padic_matrix_set_transform K) 2) (O : Place_1 (padic_matrix_set_transform K) P.Φ) (z : P.Φ), EquivariantDomainMap O z →
  O.valuation_pow_degree_le_of_total_degree_le z = -2 → ∃ (T : Set (Place_1 (padic_matrix_set_transform K) P.Φ)) (C : ℝ), T.Finite ∧ ∀ v ∉ T, ∀ (p : finite_coordinate_space K 2) (c : K), v.valuation_tuple_compatibility P.y (up p) →
    Val P z v c → ht (![c, 1] : finite_coordinate_space K 1) ≤ (2 * P.e + 4) * ht p + C
def cubic_relation_height_bound : Prop := ∀ (K : Type) [Field K] [NumberField K] (p q r : K), ∃ C : ℝ, ∀ a b c : K, a ^ 3 + p * a ^ 2 + q * a + r ≠ 0 →
  (c - a) ^ 2 * (b - a) ^ 2 - 2 * (c - a) * (2 * (a ^ 3 + p * a ^ 2 + q * a + r) + (3 * a ^ 2 + 2 * p * a + q) * (b - a)) +
    (3 * a ^ 2 + 2 * p * a + q) ^ 2 - 4 * (a ^ 3 + p * a ^ 2 + q * a + r) * (b + p + 2 * a) = 0 →
  ht (![c, 1] : finite_coordinate_space K 1) ≤ 40 * (ht (![a, 1] : finite_coordinate_space K 1) + ht (![b, 1] : finite_coordinate_space K 1)) + C
def arithmetic_polynomial_bound_26 : Prop := polynomial_filtration_condition_2 → has_bounded_valuation_representation → cubic_relation_height_bound → number_field_elimination_condition
def number_field_extension_of_theta_elimination : Prop := polynomial_filtration_condition_2 → theta_locus_cardinality_criterion → theta_valuation_condition → number_field_elimination_condition → projective_endomorphism_lower_bound

end
end ValuedPolynomial_5.BoundedSpecialization
