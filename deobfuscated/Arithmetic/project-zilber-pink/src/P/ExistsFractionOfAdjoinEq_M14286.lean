import P.PairedRepresentationBounds_M36061
import P.FgAdjoinAndIsTranscendenceBasis_M19245
set_option autoImplicit false
noncomputable section
namespace PolynomialMatrix_4.Le
theorem exists_fraction_of_adjoin_eq {j R : ℕ} {α β : Type} [Fintype α] [Fintype β] (h : Le j R (Fintype.card α)) (h' : Le j R (Fintype.card β)) :
    Le (j + 1) R (Module.finrank ℚ (Matrix α β ℚ)) :=
  (h.mul h').hei_100 (by rw [Module.finrank_matrix, Module.finrank_self, mul_one])
end PolynomialMatrix_4.Le
namespace is_admissible_matrix
open PolynomialMatrix_4
def scale_growth_condition (j R : ℕ) (f : ℕ → ℕ) : Prop := ∃ c, Le j R c ∧ sequence_growth_condition_3 c f
namespace scale_growth_condition
variable {j k R a : ℕ} {f h : ℕ → ℕ}
theorem const (x : Le j R a) : scale_growth_condition j R fun _ => a := ⟨a, x, sequence_growth_condition_3.const a⟩
theorem analytic_at_matrix_of : scale_growth_condition j R fun x => x := ⟨1, Le.exists_exponential_counting_parameters, sequence_growth_condition_3.analytic_at_matrix_of⟩
theorem mul (x : scale_growth_condition j R f) (y : scale_growth_condition j R h) : scale_growth_condition (j + 1) R fun N => f N * h N :=
  let ⟨_, a, b⟩ := x; let ⟨_, c, d⟩ := y; ⟨_, a.add c, b.mul d⟩
theorem add (x : scale_growth_condition j R f) (y : scale_growth_condition j R h) : scale_growth_condition (j + 2) R fun N => f N + h N :=
  let ⟨_, a, b⟩ := x; let ⟨_, c, d⟩ := y; ⟨_, (a.add c).add Le.exists_exponential_counting_parameters, b.add d⟩
theorem pow (x : scale_growth_condition j R f) (y : Le j R a) : scale_growth_condition (j + 1) R fun N => f N ^ a :=
  let ⟨_, b, c⟩ := x; ⟨_, b.mul y, c.pow a⟩
theorem differential_elimination_bound (hR : ContainsSpecialLinear_1 R) (x : scale_growth_condition 99 (E k R) f) : ∃ c, c ≤ E (k + 1) R ∧ ∀ N, f N ≤ (N + 2) ^ c :=
  let ⟨c, a, b⟩ := x; ⟨c, con_101 hR a, b⟩
theorem logarithmic_size_estimate (hR : ContainsSpecialLinear_1 R) (x : scale_growth_condition 98 (E k R) f) : ∃ c, c ≤ E (k + 1) R ∧ ∀ X : ℝ, 0 ≤ X → (f ⌈X⌉₊ : ℝ) ≤ (X + 2) ^ c := by
  obtain ⟨c, a, h⟩ := x
  refine ⟨2 * c, con_101 hR (Le.mul Le.exists_exponential_counting_parameters a), fun X first_variable_not_mem_ideal => (show _ ≤ ((⌈X⌉₊ : ℝ) + 2) ^ c by exact_mod_cast h _).trans ?_⟩
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith [Nat.ceil_lt_add_one first_variable_not_mem_ideal]) c
end scale_growth_condition
end is_admissible_matrix
section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth
open Matrix Complex NumberField
open MatrixSubmoduleGeometry (eval_product_coeff_relation exists_integral_adjoint_separator exists_bounded_radical_certificate mixed_monomial_coordinate exists_fraction_of_adjoin_eq PeriodUniformization EvenAutomorphicFunctionConditions DifferentiablePointGerm theta_transformation_law_3 mat_110 FiberDegreeCompatibility Dual)
def lifted_coordinate_height_difference_bound : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (M : ℕ), 4 ∣ M → 0 < M → ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → Fintype.card ι ≤ R₀ → M ≤ R₀ → ∃ c : ℝ, c ≤ PolynomialMatrix_4.E 1 R₀ ∧
  ∀ (E : Matrix ι ι ℤ) J θ g,
  EvenAutomorphicFunctionConditions E J θ → theta_transformation_law_3 g E θ → g ≤ Fintype.card ι → NaturalScalarFamilyCondition (is_algebraic_of_mem_adjoin_1 E θ M 0) → ∃ 𝒜 : Submodule ℚ (ι → ℝ),
    (∀ P, P ∈ 𝒜 ↔ NaturalScalarFamilyCondition (is_algebraic_of_mem_adjoin_1 E θ M P)) ∧ (∀ a, mixed_monomial_coordinate a ∈ 𝒜) ∧ ∀ P ∈ 𝒜, (∀ N, 0 < N → M ∣ N → NaturalScalarFamilyCondition (is_algebraic_of_mem_adjoin_1 E θ N P) ∧
      complex_vector_height (is_algebraic_of_mem_adjoin_1 E θ N P) ≤ complex_vector_height (is_algebraic_of_mem_adjoin_1 E θ M P) + c * (complex_vector_height (is_algebraic_of_mem_adjoin_1 E θ M 0) + 1)) ∧ ∀ Q ∈ 𝒜,
      |complex_vector_height (is_algebraic_of_mem_adjoin_1 E θ M (P + Q)) + complex_vector_height (is_algebraic_of_mem_adjoin_1 E θ M (P - Q)) - 2 * complex_vector_height (is_algebraic_of_mem_adjoin_1 E θ M P) - 2 * complex_vector_height (is_algebraic_of_mem_adjoin_1 E θ M Q)| ≤
        c * (complex_vector_height (is_algebraic_of_mem_adjoin_1 E θ M 0) + 1)
def intermediate_field_specialization_principle : Prop := ∀ n : ℕ, ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → n ≤ R₀ → ∃ c : ℕ, c ≤ PolynomialMatrix_4.E 1 R₀ ∧
  ∀ (ν : (Fin n → ℤ) → ℝ) (X : ℝ), 1 ≤ X → (∀ a b, ν (a + b) ≤ ν a + ν b) →
  (∀ (t : ℤ) a, ν (t • a) = |(t : ℝ)| * ν a) → (∀ i, ν (Pi.single i 1) ≤ X) → (∀ a, ν a * X < 1 → ν a = 0) →
  ∀ a, ν a = 0 → ∃ q : ℤ, q ≠ 0 ∧ q • a ∈ Submodule.span ℤ {b | ν b = 0 ∧ ∀ i, |(b i : ℝ)| ≤ (X + 1) ^ c}
def number_field_matrix_condition_45 : Prop := ∃ c : ℕ, c ≤ 5 ∧ ∀ (k : Equ_100) [NumberField k] (x : k), x ≠ 0 →
  Height.logHeight₁ x * (Module.finrank ℚ k + 2) ^ c < 1 → ∃ e : ℕ, 0 < e ∧ e ≤ (Module.finrank ℚ k + 2) ^ c ∧ x ^ e = 1
end is_admissible_matrix.galois_equivariant_correspondence_growth
end
section
namespace is_admissible_matrix.complex_span_of_rational_vectors
open Matrix Complex NumberField is_admissible_matrix.galois_equivariant_correspondence_growth
open MatrixSubmoduleGeometry (eval_product_coeff_relation exists_integral_adjoint_separator exists_bounded_radical_certificate mixed_monomial_coordinate exists_fraction_of_adjoin_eq PeriodUniformization EvenAutomorphicFunctionConditions GeneratedDegreeBound Std theta_transformation_law_3 mat_110 IsRat pairing_condition_of_abs_det_le exists_positive_trace_ratio period_endomorphism_algebra projective_point_field_condition)
def number_field_matrix_condition_23 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → Fintype.card ι ≤ R₀ → ∃ c : ℕ, c ≤ PolynomialMatrix_4.E 1 R₀ ∧
  ∀ (E : Matrix ι ι ℤ) J θ (k : Equ_100) [NumberField k]
  (η : ℝ) (N' R : ℕ) (w : ι → ℝ) (y : Fin (4 * R + 3) → ι → ℤ), EvenAutomorphicFunctionConditions E J θ → 0 < N' → 1 ≤ η → 60 * R * exists_bounded_radical_certificate E J w ≤ 1 →
  (∀ σ, ThetaLevelHypotheses k σ → ∀ N, 0 < N → ∃ (u : _) (b : ι → ℤ), theta_transformation_law_1 E θ N σ u w (N' • b)) →
  (∀ N, 0 < N → N' ∣ N → ∀ t : ℚ, |t| ≤ R → NaturalScalarFamilyCondition (is_algebraic_of_mem_adjoin_1 E θ N ((t : ℝ) • w)) ∧ complex_vector_height (is_algebraic_of_mem_adjoin_1 E θ N ((t : ℝ) • w)) ≤ η) →
  (∀ P x, ∃ a, ‖θ x‖ ≤ Real.exp η * ‖PeriodUniformization E (exists_fraction_of_adjoin_eq N' a) θ P‖) →
  c * Module.finrank ℚ k * (η + Real.log (R + 1)) < R → ∀ n : ℕ, ∃ ξ : Fin _ → ℂ, ξ ≠ 0 ∧ ∀ j : ℤ, |j| ≤ R * 2 ^ n →
    ∀ a : ι → ℤ, ∑ i, ξ i * PeriodUniformization E (exists_fraction_of_adjoin_eq N' (y i)) θ (((j : ℝ) / 2 ^ n) • w + mixed_monomial_coordinate (N' • a)) = 0
def number_field_matrix_bound_9 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (M r : ℕ), 4 ∣ M → 0 < M → ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → Fintype.card ι ≤ R₀ → M ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ PolynomialMatrix_4.E 2 R₀ ∧
  ∀ (E : Matrix ι ι ℤ) J θ g
  (k : Equ_100) [NumberField k] (X : ℝ) (v : Matrix ι (Fin r) ℝ), EvenAutomorphicFunctionConditions E J θ → theta_transformation_law_3 g E θ → g ≤ Fintype.card ι → Std E →
  Module.finrank ℚ k ≤ X → (∀ i j, |J i j| ≤ X) → NaturalScalarFamilyCondition (is_algebraic_of_mem_adjoin_1 E θ M 0) → complex_vector_height (is_algebraic_of_mem_adjoin_1 E θ M 0) ≤ X →
  (∀ j, NaturalScalarFamilyCondition (is_algebraic_of_mem_adjoin_1 E θ M (vᵀ j)) ∧ complex_vector_height (is_algebraic_of_mem_adjoin_1 E θ M (vᵀ j)) ≤ X) →
  (∀ P x, ∃ a, ‖θ x‖ ≤ Real.exp X * ‖is_algebraic_of_mem_adjoin_1 E θ M P a‖) → equivariant_coordinate_condition_2 E θ k v → Bou_100 v ((X + 2) ^ c)
def number_field_matrix_integrality : Prop := ∀ r : ℕ, ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ PolynomialMatrix_4.E 2 R₀ ∧
  ∀ (k : Equ_100) [NumberField k] (X : ℝ) (z : Fin r → ℂ), Module.finrank ℚ k ≤ X →
  (∀ j, SiegelGeometry.ex (z j) ∈ k ∧ complex_vector_height ![1, SiegelGeometry.ex (z j)] ≤ X) → Bou_100 (replicateRow Unit z) ((X + 2) ^ c)
def number_field_matrix_height : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → Fintype.card ι ≤ R₀ → ∃ m c : ℕ, m ≤ PolynomialMatrix_4.E 2 R₀ ∧
  c ≤ PolynomialMatrix_4.E 2 R₀ ∧ ∀ (E : Matrix ι ι ℤ) J (X : ℝ), GeneratedDegreeBound E J → Std E →
  0 ≤ X → projective_point_field_condition (period_endomorphism_algebra J) X → ∃ (A : Fin m → Matrix (ι × Fin 2) (ι × Fin 2) ℤ) (D : Fin m → ℕ),
    (∀ l, OrderedFamilyIso E J (A l) (D l) ∧ (D l : ℝ) ≤ (X + 2) ^ c ∧ pairing_condition_of_abs_det_le (extract_matrix_block (A l)) ∈ period_endomorphism_algebra J ∧ ∀ p q, |(A l p q : ℝ)| ≤ (X + 2) ^ c) ∧
      period_endomorphism_algebra J ⊆ Submodule.span ℚ (Set.range fun l => pairing_condition_of_abs_det_le (extract_matrix_block (A l)))
def bounded_extension_for_arithmetic_projector : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → Fintype.card ι ≤ R₀ → ∃ c : ℕ, c ≤ PolynomialMatrix_4.E 1 R₀ ∧
  ∀ (E : Matrix ι ι ℤ) J θ (k : Equ_100) [NumberField k]
  (w : ι → ℝ) (N : ℕ), EvenAutomorphicFunctionConditions E J θ → 0 < N → (∀ σ, ThetaLevelHypotheses k σ → ∃ u b, theta_transformation_law_1 E θ N σ u w b) → ∃ k' : Equ_100,
    FiniteDimensional ℚ k' ∧ k ≤ k' ∧ Module.finrank ℚ k' ≤ Module.finrank ℚ k * (N + 2) ^ c ∧ ArithmeticProjectorData k' (is_algebraic_of_mem_adjoin_1 E θ N w)
def bounded_rational_matrix_shift_to_common_kernel : Prop := ∀ (m n : Type) [Fintype m] [Fintype n], ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → Fintype.card m ≤ R₀ → Fintype.card n ≤ R₀ → ∃ c : ℕ, c ≤ PolynomialMatrix_4.E 3 R₀ ∧
  ∀ (X : ℕ) (𝒮 : Set (Matrix m n ℤ)) (x : Matrix m n ℂ),
  (∀ i j, |(x i j).re| ≤ X) → (∀ a ∈ 𝒮, (∀ i j, |a i j| ≤ X) ∧ ∃ (e : ℕ) (z : ℤ), 0 < e ∧ e ≤ X ∧
    e * ∑ i, ∑ j, a i j * x i j = z) →
  ∃ (q : ℕ) (z : Matrix m n ℤ) (U : Submodule ℚ (Matrix m n ℚ)), 0 < q ∧ q ≤ (X + 2) ^ c ∧ (∀ i j, |z i j| ≤ (X + 2) ^ c) ∧
    finite_index_span_condition U ((X + 2) ^ c) ∧ (∀ w, w ∈ U ↔ ∀ a ∈ 𝒮, ∑ i, ∑ j, a i j * w i j = 0) ∧
    (∀ a ∈ 𝒮, ∑ i, ∑ j, a i j * (x i j + z i j / q) = 0) ∧
    ∀ (K : Type) [Field K] [CharZero K] (w : Matrix m n K), w ∈ extend_matrix_subspace K U ↔ ∀ a ∈ 𝒮, ∑ i, ∑ j, a i j * w i j = 0
end is_admissible_matrix.complex_span_of_rational_vectors
end
section
namespace is_admissible_matrix.complex_span_of_rational_vectors
open Matrix Complex NumberField SiegelGeometry
open is_admissible_matrix.galois_equivariant_correspondence_growth (Equ_100 complex_vector_height NaturalScalarFamilyCondition definable_coordinate_bounds is_algebraic_of_mem_adjoin_1 arithmetic_lie_lift OrthogonalMatrixSplitting uniform_height_bound_condition_2 differential_height_or_witt_bound integral_differential_tensor_lattice monomial_parameter_count_condition exists_symplectic_action_with_shift siegel_family_number_field_valuation_condition)
open SiegelGeometry.finite_place_chordal_distance_properties (GeneratedFunctionAlgebra arithmetic_point_condition LieWeightReduction)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
def matrix_height_bound_4 (g M b : ℕ) : Prop := ∀ τ : WittCoordinateLift g, Med_100 (1 / N.dist_le_of_rare_residue_error g) τ → ∀ y,
  Real.exp (-(b * (1 + witt_lift_scale τ))) ≤ ‖exi_113 M τ y‖ ∧ ‖exi_113 M τ y‖ ≤ b
def matrix_height_and_paired_bounds (g M b : ℕ) : Prop := PolynomialMatrix_4.Num_100 g M b ∧ matrix_height_bound_4 g M b ∧ PointedDifferentialAlgebra.PairedRepresentationBounds g M ∧ PointedDifferentialAlgebra.PairedRepresentationBounds g (M ^ 2)
def number_field_matrix_extension : Prop := ∀ g M R₀, PolynomialMatrix_4.Num_100 g M R₀ → ∃ e : ℕ, e ≤ PolynomialMatrix_4.E 15 R₀ ∧
  ∀ (τ : WittCoordinateLift g) k η, Med_100 (1 / N.dist_le_of_rare_residue_error g) τ → GeneratedFunctionAlgebra M k τ → arithmetic_point_condition M k τ η →
  let P := (Module.finrank ℚ k + η + 2) ^ e
  (∀ i j, |complex_of_rooted_direction_system τ i j| ≤ P) ∧ witt_lift_scale τ ≤ P ∧ MatrixSubmoduleGeometry.projective_point_field_condition (MatrixSubmoduleGeometry.period_endomorphism_algebra (-complex_of_rooted_direction_system τ)) P ∧ ∃ 𝔩, LieWeightReduction 𝔩 τ ∧ MatrixSubmoduleGeometry.projective_point_field_condition (finite_place_chordal_distance_properties.optional_place_transition 𝔩) P
def polynomial_model_bound : Prop := ∀ g M, PointedDifferentialAlgebra.PairedRepresentationBounds g M → PointedDifferentialAlgebra.PairedRepresentationBounds g (M ^ 2) → ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → g ≤ R₀ → M ≤ R₀ → ∃ C : ℕ, C ≤ PolynomialMatrix_4.E 3 R₀ ∧
  ∀ (τ : WittCoordinateLift g) k, GeneratedFunctionAlgebra M k τ → ∃ k₁ : Equ_100, FiniteDimensional ℚ k₁ ∧ k ≤ k₁ ∧
  Module.finrank ℚ k₁ ≤ C * Module.finrank ℚ k ^ 2 ∧ ∀ r (v : is_admissible_matrix.is_projective_tensor_power g r ℝ) k', k₁ ≤ k' →
    (∀ j, ArithmeticProjectorData k' (is_algebraic_of_mem_adjoin_1 (-J (Fin g) ℤ) (finite_place_chordal_distance_properties.complex_series_value τ) M (vᵀ j))) → equivariant_coordinate_condition_2 (-J (Fin g) ℤ) (finite_place_chordal_distance_properties.complex_series_value τ) k' v
def bounded_rational_tensor_realization : Prop := ∀ g r m, ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → g ≤ R₀ → r ≤ R₀ → m ≤ R₀ → ∃ c : ℕ, c ≤ PolynomialMatrix_4.E 5 R₀ ∧
  ∀ τ ∈ exi_130 g, ∀ (v : is_admissible_matrix.is_projective_tensor_power g r ℝ) (ψ : Fin m → upper_half_plane_relation g ℤ) (D : Fin m → ℕ) (X : ℕ),
  (∀ i j, |v i j| ≤ 1) → (∀ l, 0 < D l ∧ D l ≤ X ∧ exists_derivation_over_algebraic_extension (ψ l) ∈ MatrixSubmoduleGeometry.period_endomorphism_algebra (-complex_of_rooted_direction_system τ) ∧ ∀ i j, |ψ l i j| ≤ X) →
  MatrixSubmoduleGeometry.period_endomorphism_algebra (-complex_of_rooted_direction_system τ) ⊆ Submodule.span ℚ (Set.range fun l => exists_derivation_over_algebraic_extension (ψ l)) →
  Bou_100 (of fun p : Fin (m * r) => (D p.divNat : ℝ)⁻¹ • toR (exists_derivation_over_algebraic_extension (ψ p.divNat)) *ᵥ vᵀ p.modNat)ᵀ X →
  ∃ (q : ℕ) (v₀ : is_admissible_matrix.is_projective_tensor_power g r ℤ) (U : _), 0 < q ∧ q ≤ (X + 2) ^ c ∧ (∀ i j, |v₀ i j| ≤ (X + 2) ^ c) ∧ finite_index_span_condition U ((X + 2) ^ c) ∧
    rational_tensor_subspace_condition τ v (projective_realization_bound q v₀) U
def arithmetic_matrix_compatibility : Prop := ∀ g r, ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → g ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ PolynomialMatrix_4.E 5 R₀ ∧
  ∀ (U : Submodule ℚ (is_admissible_matrix.is_projective_tensor_power g r ℚ)) (X : ℕ), finite_index_span_condition U X → ∃ χ : Fin (r * r) → IteratedIdealBounds r ℤ,
  (∀ l, tensor_subspace_condition (χ l) U ∧ ∀ i j, |χ l i j| ≤ (X + 2) ^ c) ∧ ∀ (s : WittCoordinateLift r) (Y n : ℕ), 0 < n → n ≤ Y → s.IsSymm → X ≤ Y → (∀ i j, |(s i j).re| ≤ Y) →
    Bou_100 (replicateRow Unit fun l => (n : ℂ) * ((χ l).map Int.cast * s).trace) Y → ∃ (q : ℕ) (s₀ : IteratedIdealBounds r ℤ) (L : _), 0 < q ∧
      q ≤ (Y + 2) ^ c ∧ (∀ i j, |s₀ i j| ≤ (Y + 2) ^ c) ∧ finite_index_span_condition L ((Y + 2) ^ c) ∧ tensor_submodule_condition_1 s U (projective_realization_bound q s₀) L
def number_field_matrix_condition_40 : Prop := ∀ g r, ∀ R₀ : ℕ, PolynomialMatrix_4.ContainsSpecialLinear_1 R₀ → g ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ PolynomialMatrix_4.E 5 R₀ ∧
  ∀ (𝔩 𝔢 : Submodule ℚ (upper_half_plane_relation g ℚ)) (U : Submodule ℚ (is_admissible_matrix.is_projective_tensor_power g r ℚ)) (L : Sub r) (X q q' : ℕ)
  (v₀ : is_admissible_matrix.is_projective_tensor_power g r ℤ) (s₀ : IteratedIdealBounds r ℤ) (𝔥 : Lie (g + r)), finite_index_span_condition 𝔩 X → finite_index_span_condition 𝔢 X → finite_index_span_condition U X → finite_index_span_condition L X → 0 < q → q ≤ X → 0 < q' → q' ≤ X → (∀ i j, |v₀ i j| ≤ X) →
  (∀ i j, |s₀ i j| ≤ X) → s₀.IsSymm → (∀ A, A ∈ 𝔥 ↔ ∃ c a, ∃ v ∈ U, ∃ S ∈ L, rel_index_bound_and_finite_cover 1 (projective_realization_bound q v₀) (projective_realization_bound q' s₀) * A *
    (rel_index_bound_and_finite_cover 1 (projective_realization_bound q v₀) (projective_realization_bound q' s₀))⁻¹ = bounded_aeval_of_common_denominator c a v S ∧ PlaceSpecialization a ∧ (∃ b ∈ 𝔩, a - b ∈ 𝔢) ∧ ∀ w ∈ U, a * w ∈ U) →
  finite_index_span_condition 𝔥.toSubmodule ((X + 2) ^ c)
def number_field_matrix_descent_1 : Prop := ∀ g M b, matrix_height_and_paired_bounds g M b → ∀ r R₀, b ≤ R₀ → r ≤ R₀ → ∃ e : ℕ, e ≤ PolynomialMatrix_4.E 16 R₀ ∧
  ∀ (T : WittCoordinateLift (g + r)) k (X : ℕ), period_matrix_bound_3 (1 / N.dist_le_of_rare_residue_error g) T → witt_coordinate_height_condition M T k X →
  ∃ (𝔩 : Lie g) (q : ℕ) (v₀ : is_admissible_matrix.is_projective_tensor_power g r ℤ) (U : _), LieWeightReduction 𝔩 (local_component_lifting T) ∧ MatrixSubmoduleGeometry.projective_point_field_condition (finite_place_chordal_distance_properties.optional_place_transition 𝔩) ((X + 2) ^ e) ∧
    MatrixSubmoduleGeometry.projective_point_field_condition (MatrixSubmoduleGeometry.period_endomorphism_algebra (-complex_of_rooted_direction_system (local_component_lifting T))) ((X + 2) ^ e) ∧ 0 < q ∧ q ≤ (X + 2) ^ e ∧ (∀ i j, |v₀ i j| ≤ (X + 2) ^ e) ∧
    finite_index_span_condition U ((X + 2) ^ e) ∧ rational_tensor_subspace_condition (local_component_lifting T) (elliptic_quotient_parameter T) (projective_realization_bound q v₀) U
def number_field_matrix_comparison_1 : Prop := ∀ g M b, matrix_height_and_paired_bounds g M b → ∀ r R₀, b ≤ R₀ → r ≤ R₀ → ∃ c : ℕ, c ≤ PolynomialMatrix_4.E 17 R₀ ∧
  ∀ (T : WittCoordinateLift (g + r)) (k : Equ_100) [NumberField k] y, galois_equivariant_correspondence_growth.TorusCoordinateRealization M T k y →
    ∃ N : ℕ, PolynomialExpressionBound (arithmetic_lie_lift ⊥ T) N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + galois_equivariant_correspondence_growth.ht y + 2) ^ c
end is_admissible_matrix.complex_span_of_rational_vectors
end
