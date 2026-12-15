import P.TransferInvariantValuationPredicate_M88588

set_option autoImplicit false
noncomputable section
namespace differentiable_function_integral_estimate
open SiegelGeometry is_admissible_matrix MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def hermitian_pairing_eq_twice_norm_sq (M : ℕ) (T : WittCoordinateLift (g + r)) : is_admissible_complex_matrix g r M → ℂ :=
  let t : Fin (g + r) → ℂ := Fin.addCases (fun _ => 1) fun _ => (M : ℂ)⁻¹
  co M (Matrix.of fun i j => t i * t j * T i j)
def bounded_domain_height_condition (M δ D : ℕ) (H : ℝ) (V : Set (WittCoordinateLift (g + r))) : Prop :=
  ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K) (𝒢 : Set (MvPolynomial (is_admissible_complex_matrix g r M) K)), Module.finrank ℚ K ≤ D ∧
    (∀ P ∈ 𝒢, (∃ k ≤ δ, P.IsHomogeneous k) ∧ ∀ m, Height.logHeight₁ (P.coeff m) ≤ H * Module.finrank ℚ K) ∧
    V = {T ∈ theta_coordinate_value_pow_four_transform g r | ∀ P ∈ 𝒢, aeval (hermitian_pairing_eq_twice_norm_sq M T) P = 0}
def PolynomialGrowthFiltration (M w : ℕ) (ω : ℝ) (W : Set (WittCoordinateLift (g + r))) : Prop := ∀ c : Fin (w + 2) → is_admissible_complex_matrix g r M,
  ∃ (e : ℕ) (P : MvPolynomial (Fin (w + 2)) ℂ), (e : ℝ) ≤ ω ∧ P ≠ 0 ∧ P.IsHomogeneous e ∧ ∀ T ∈ W, eval (hermitian_pairing_eq_twice_norm_sq M T ∘ c) P = 0
def subgroup_growth_condition_1 (Γ : Subgroup (GermExpressionBound (g + r))) (ω : ℝ) (S : Set (WittCoordinateLift (g + r))) : Prop :=
  ∃ (γ : GermExpressionBound (g + r)) (𝔥 : Lie (g + r)), laurent_series_compatible γ ∧ S = exists_bounded_galois_extension (witt_lift_equivalence Γ) (arithmeticAction_1 γ.1 '' witt_coordinate_locus 𝔥) ∧
    ∀ A ∈ 𝔥, A ∈ Submodule.span ℚ {B | B ∈ 𝔥 ∧ ∃ Z : upper_half_plane_relation (g + r) ℤ, B = exists_derivation_over_algebraic_extension Z ∧ ∀ i j, (|Z i j| : ℝ) ≤ ω}
def subgroup_growth_condition (Γ : Subgroup (GermExpressionBound (g + r))) (M : ℕ) (ω : ℝ) (V : Set (WittCoordinateLift (g + r))) : Prop :=
  {W | domain_pair_condition (theta_coordinate_value_pow_four_transform g r) (mixed_shimura_forms_eq Γ) (witt_orbit_condition_1 Γ) V W}.Finite ∧
    ({W | domain_pair_condition (theta_coordinate_value_pow_four_transform g r) (mixed_shimura_forms_eq Γ) (witt_orbit_condition_1 Γ) V W}.ncard : ℝ) ≤ ω ∧
    ∀ W, domain_pair_condition (theta_coordinate_value_pow_four_transform g r) (mixed_shimura_forms_eq Γ) (witt_orbit_condition_1 Γ) V W → PolynomialGrowthFiltration M (dim (theta_coordinate_value_pow_four_transform g r) (mixed_shimura_forms_eq Γ) W) ω W ∧
      ∃ S, IsLeast {S | witt_orbit_condition_1 Γ S ∧ W ⊆ S} S ∧ subgroup_growth_condition_1 Γ ω S
def norm_kronecker_eq_mul (g : ℕ) : ℕ := (ack 5 (g + 66000)).factorial
def exists_polynomial_gl_curve_of_nilpotent (g r M δ : ℕ) : ℕ := ack 5 (M + δ + 1500 * (g + r + 2) ^ 2)

def subgroup_growth_of_domain_height_bound : Prop := ∀ g r M, 0 < M → norm_kronecker_eq_mul g ∣ M → ∀ Γ : Subgroup (GermExpressionBound (g + r)), (∀ γ ∈ Γ, laurent_series_compatible γ) →
  (∀ γ : GermExpressionBound (g + r), laurent_series_compatible γ → (∀ i j, (M : ℤ) ∣ (γ.1 - 1) i j) → γ ∈ Γ) → ∀ V, Closed_1 (theta_coordinate_value_pow_four_transform g r) (mixed_shimura_forms_eq Γ) V →
    (∃ 𝒢 : Set (MvPolynomial (is_admissible_complex_matrix g r M) ℂ), (∀ P ∈ 𝒢, ∃ k, P.IsHomogeneous k) ∧
      V = {T ∈ theta_coordinate_value_pow_four_transform g r | ∀ P ∈ 𝒢, eval (hermitian_pairing_eq_twice_norm_sq M T) P = 0}) ∧
    ∀ (δ D : ℕ) (H : ℝ), 0 ≤ H → bounded_domain_height_condition M δ D H V → subgroup_growth_condition Γ M ((D + H + 2) ^ exists_polynomial_gl_curve_of_nilpotent g r M δ) V

variable {n : ℕ}
def height_parameter_lift (p : height_parameters_1 g n) (t : ℂ) : WittCoordinateLift (g + (n + 1)) :=
  let z : Matrix (Fin g) (Fin (n + 1)) ℂ := Matrix.of fun i => Fin.cons (p.2.1 i) 0
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks p.1 z z.transpose
    (Matrix.diagonal (Fin.cons t fun j => Complex.log (p.2.2 j) / (Real.pi * Complex.I))))
def height_degree_bound_2 (M δ D : ℕ) (H : ℝ) (V : Set (height_parameters_1 g n)) : Prop :=
  ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K) (𝒢 : Set (MvPolynomial (is_admissible_complex_matrix g (n + 1) M) K)), Module.finrank ℚ K ≤ D ∧
    (∀ P ∈ 𝒢, (∃ k ≤ δ, P.IsHomogeneous k) ∧ ∀ m, Height.logHeight₁ (P.coeff m) ≤ H * Module.finrank ℚ K) ∧
    ∀ p ∈ exists_etale_algebra_of_polynomials g n, ∀ t, p ∈ V ↔ ∀ P ∈ 𝒢, aeval (co M (height_parameter_lift p t)) P = 0
def weighted_height_condition (M w : ℕ) (ω : ℝ) (W : Set (height_parameters_1 g n)) : Prop := ∀ c : Fin (w + 3) → is_admissible_complex_matrix g (n + 1) M,
  ∃ (e : ℕ) (P : MvPolynomial (Fin (w + 3)) ℂ), (e : ℝ) ≤ ω ∧ P ≠ 0 ∧ P.IsHomogeneous e ∧
    ∀ p ∈ W, ∀ t, eval (co M (height_parameter_lift p t) ∘ c) P = 0
def subgroup_height_bound (Γ : Subgroup (GermExpressionBound g)) (M : ℕ) (ω : ℝ) (S : Set (height_parameters_1 g n)) : Prop :=
  ∃ (𝔥 : Lie (g + (n + 1))) (N : ℕ), (N : ℝ) ≤ ω ∧ PolynomialExpressionBound 𝔥 N ∧
    S = exists_bounded_galois_extension (same_subgroup_orbit Γ) {p ∈ exists_etale_algebra_of_polynomials g n | ∃ T ∈ witt_coordinate_locus 𝔥, HomogeneousEliminationData (co M T) (co M (height_parameter_lift p 0))}
def orbit_height_bound (Γ : Subgroup (GermExpressionBound g)) (M : ℕ) (ω : ℝ) (V : Set (height_parameters_1 g n)) : Prop :=
  {W | domain_pair_condition (exists_etale_algebra_of_polynomials g n) (bounded_germ_family Γ n) (height_orbit_condition Γ) V W}.Finite ∧
    ({W | domain_pair_condition (exists_etale_algebra_of_polynomials g n) (bounded_germ_family Γ n) (height_orbit_condition Γ) V W}.ncard : ℝ) ≤ ω ∧
    ∀ W, domain_pair_condition (exists_etale_algebra_of_polynomials g n) (bounded_germ_family Γ n) (height_orbit_condition Γ) V W → weighted_height_condition M (dim (exists_etale_algebra_of_polynomials g n) (bounded_germ_family Γ n) W) ω W ∧
      ∃ S, IsLeast {S | height_orbit_condition Γ S ∧ W ⊆ S} S ∧ subgroup_height_bound Γ M ω S

def orbit_height_of_height_degree_bound : Prop := ∀ g n M, 0 < M → norm_kronecker_eq_mul g ∣ M → ∀ Γ : Subgroup (GermExpressionBound g),
  (∀ γ : GermExpressionBound g, (∀ i j, (M : ℤ) ∣ (γ.1 - 1) i j) → γ ∈ Γ) → ∀ V, Closed_1 (exists_etale_algebra_of_polynomials g n) (bounded_germ_family Γ n) V →
    (∃ 𝒢 : Set (MvPolynomial (is_admissible_complex_matrix g (n + 1) M) ℂ), (∀ P ∈ 𝒢, ∃ k, P.IsHomogeneous k) ∧
      ∀ p ∈ exists_etale_algebra_of_polynomials g n, ∀ t, p ∈ V ↔ ∀ P ∈ 𝒢, eval (co M (height_parameter_lift p t)) P = 0) ∧
    ∀ (δ D : ℕ) (H : ℝ), 0 ≤ H → height_degree_bound_2 M δ D H V → orbit_height_bound Γ M ((D + H + 2) ^ exists_polynomial_gl_curve_of_nilpotent g (n + 1) M (δ + n + 1)) V
end differentiable_function_integral_estimate
