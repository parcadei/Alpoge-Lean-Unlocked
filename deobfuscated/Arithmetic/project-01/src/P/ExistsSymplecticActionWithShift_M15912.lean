import P.EquivariantCoordinateAlgebra_M96394
import P.NormalizedWeightCoordinates_M20087

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth
open Matrix Complex NumberField
open MatrixSubmoduleGeometry (eval_product_coeff_relation exists_integral_adjoint_separator exists_bounded_radical_certificate mixed_monomial_coordinate exists_fraction_of_adjoin_eq PeriodUniformization EvenAutomorphicFunctionConditions DifferentiablePointGerm theta_transformation_law_3 mat_110 FiberDegreeCompatibility Dual)

section
variable {κ : Type} [Fintype κ]
def eval_germ_hom (v : κ → ℂ) (t : ℝ) : Prop := ∃ (K : Equ_100) (_ : NumberField K) (x : κ → K) (s : ℂ), s ≠ 0 ∧ x ≠ 0 ∧
  (∀ i, v i = s * x i) ∧ Height.logHeight x = t * Module.finrank ℚ K
def NaturalScalarFamilyCondition (v : κ → ℂ) : Prop := ∃ t, eval_germ_hom v t
def complex_vector_height (v : κ → ℂ) : ℝ := sInf {t | eval_germ_hom v t}
end
def integral_differential_tensor_lattice : Prop := (∀ (κ : Type) [Fintype κ] (v : κ → ℂ), (∀ t, eval_germ_hom v t → complex_vector_height v = t ∧ 0 ≤ t) ∧
    (NaturalScalarFamilyCondition v ↔ v ≠ 0 ∧ ∀ i j, IsAlgebraic ℚ (v i / v j)) ∧ (∀ σ : ℂ ≃+* ℂ, complex_vector_height (fun i => σ (v i)) = complex_vector_height v) ∧
    ∀ (k : Equ_100) [NumberField k] (y : κ × κ → k), v ≠ 0 → (∀ i, (y i : ℂ) = definable_coordinate_bounds v i) →
      complex_vector_height v ≤ ht y ∧ ht y ≤ Fintype.card κ ^ 2 * complex_vector_height v) ∧
  ∀ (K : Equ_100) [NumberField K] (ι : Type) [Fintype ι] (κ : ι → Type) [∀ i, Fintype (κ i)] (x : ∀ i, κ i → K) (a : ι → ℤ)
    (c : ℝ), (∀ i, x i ≠ 0) → (∀ v : AbsoluteValue K ℝ, ∑ i, a i * Real.log (⨆ j, v (x i j)) ≤ c) →
    (∀ v : AbsoluteValue K ℝ, IsNonarchimedean v → ∑ i, a i * Real.log (⨆ j, v (x i j)) ≤ 0) →
      ∑ i, a i * complex_vector_height (fun j => (x i j : ℂ)) ≤ c

structure EvenHeightInequalities {𝔸 Λ Γ : Type} [AddCommGroup 𝔸] [AddCommGroup Λ] [LinearOrderedCommGroupWithZero Γ]
    (j : Λ →+ 𝔸) (H : ℤ) (K lam : Γ) (φ ψ : 𝔸 → Γ) : Prop where
  one : 1 ≤ K ∧ 1 ≤ lam
  even : ∀ a, φ (-a) = φ a
  riemann_theta_addition : ∀ a b c d y, a + b + c + d + (2 : ℤ) • y = 0 → ∃ m, φ a * φ b * φ c * φ d ≤
    K * (φ (a + y + H • j m) * φ (b + y + H • j m) * φ (c + y + H • j m) * φ (d + y + H • j m))
  le : ∀ a m, φ (a + j m) ≤ ψ a
  ex : ∀ a, ∃ m, φ (a + j m) = ψ a
  up : ψ 0 ≤ lam
  cls : ∀ m, ∃ m', 1 ≤ lam * φ (j (m + (2 : ℤ) • m'))
def monomial_parameter_count_condition : Prop := ∃ e : ℕ, ∀ (𝔸 Λ Γ : Type) [AddCommGroup 𝔸] [AddCommGroup Λ] [LinearOrderedCommGroupWithZero Γ]
  (j : Λ →+ 𝔸) (H : ℤ) (K lam : Γ) (φ ψ : 𝔸 → Γ), EvenHeightInequalities j H K lam φ ψ → (∀ a, ψ a ≠ 0) →
  (∀ P Q, ψ (P + Q) * ψ (P - Q) ≤ (K * lam) ^ e * (ψ P * ψ Q) ^ 2 ∧
    (ψ P * ψ Q) ^ 2 ≤ (K * lam) ^ e * (ψ (P + Q) * ψ (P - Q))) ∧
  (∀ P x (n : ℕ), 0 < n → n • x ∈ j.range → ψ (P + x) ≤ (K * lam) ^ e * ψ P) ∧
  (∀ P (n : ℕ), ψ P ^ n ^ 2 ≤ (K * lam) ^ (e * (n ^ 2 + 1)) * ψ (n • P) ∧
    ψ (n • P) ≤ (K * lam) ^ (e * (n ^ 2 + 1)) * ψ P ^ n ^ 2) ∧
  ∀ (r : ℕ) (p : Fin r → 𝔸) (B : Γ) (m : Fin r → ℤ) (n : ℕ), 1 ≤ B → (∀ i, ψ (p i) ≤ B ∧ 1 ≤ B * ψ (p i)) →
    (∀ i i', i ≠ i' → ψ (p i + p i') ≤ B ∧ 1 ≤ B * ψ (p i + p i')) → ∑ i, |m i| ≤ n →
      ψ (∑ i, m i • p i) ≤ (B * K * lam) ^ (e * (n ^ 2 + 1)) ∧ 1 ≤ (B * K * lam) ^ (e * (n ^ 2 + 1)) * ψ (∑ i, m i • p i)

variable {ι : Type} [Fintype ι] [DecidableEq ι]
def is_algebraic_of_mem_adjoin_1 (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) (N : ℕ) (P : ι → ℝ) (a : ι → Fin N) : ℂ :=
  PeriodUniformization E (exists_fraction_of_adjoin_eq N fun i => ((a i : ℕ) : ℤ)) θ P
def is_compatible_lie_extension : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) J θ g, EvenAutomorphicFunctionConditions E J θ → theta_transformation_law_3 g E θ →
  (∀ P, ∃ c, PeriodUniformization E (mat_110 c) θ P ≠ 0) ∧ ∀ (M : ℕ) (b : ℝ), 4 ∣ M → 0 < M → 1 ≤ b →
    (∀ a a', is_algebraic_of_mem_adjoin_1 E θ M 0 a ≠ 0 → ‖is_algebraic_of_mem_adjoin_1 E θ M 0 a'‖ ≤ b * ‖is_algebraic_of_mem_adjoin_1 E θ M 0 a‖) →
    ∀ P x, ∃ c, ‖θ x‖ ≤ (2 ^ Fintype.card ι * b) ^ 100 * ‖PeriodUniformization E (mat_110 c) θ P‖
def exists_symplectic_action_with_shift : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (M : ℕ), 4 ∣ M → 0 < M → ∃ c : ℝ, ∀ (E : Matrix ι ι ℤ) J θ g,
  EvenAutomorphicFunctionConditions E J θ → theta_transformation_law_3 g E θ → g ≤ Fintype.card ι → NaturalScalarFamilyCondition (is_algebraic_of_mem_adjoin_1 E θ M 0) → ∃ 𝒜 : Submodule ℚ (ι → ℝ),
    (∀ P, P ∈ 𝒜 ↔ NaturalScalarFamilyCondition (is_algebraic_of_mem_adjoin_1 E θ M P)) ∧ (∀ a, mixed_monomial_coordinate a ∈ 𝒜) ∧ ∀ P ∈ 𝒜, (∀ N, 0 < N → M ∣ N → NaturalScalarFamilyCondition (is_algebraic_of_mem_adjoin_1 E θ N P) ∧
      complex_vector_height (is_algebraic_of_mem_adjoin_1 E θ N P) ≤ complex_vector_height (is_algebraic_of_mem_adjoin_1 E θ M P) + c * (complex_vector_height (is_algebraic_of_mem_adjoin_1 E θ M 0) + 1)) ∧ ∀ Q ∈ 𝒜,
      |complex_vector_height (is_algebraic_of_mem_adjoin_1 E θ M (P + Q)) + complex_vector_height (is_algebraic_of_mem_adjoin_1 E θ M (P - Q)) - 2 * complex_vector_height (is_algebraic_of_mem_adjoin_1 E θ M P) - 2 * complex_vector_height (is_algebraic_of_mem_adjoin_1 E θ M Q)| ≤
        c * (complex_vector_height (is_algebraic_of_mem_adjoin_1 E θ M 0) + 1)
def complex_binary_matrix : Prop := ∀ (A : Type) [AddCommGroup A] [Module ℚ A] (h : A → ℝ) (C : ℝ), (∀ x, 0 ≤ h x) →
  (∀ x y, |h (x + y) + h (x - y) - 2 * h x - 2 * h y| ≤ C) → ∃ B : A →ₗ[ℚ] A →ₗ[ℚ] ℝ, (∀ x y, B x y = B y x) ∧
    ∀ x, 0 ≤ B x x ∧ |B x x - h x| ≤ C
def integral_block_form : Prop := ∀ g (A : SiegelGeometry.upper_half_plane_relation g ℤ) (D : ℕ), 0 < D → Aᵀ * J (Fin g) ℤ * A = ((D : ℤ) ^ 2) • J (Fin g) ℤ →
  ∀ τ ∈ SiegelGeometry.exi_130 g, ∀ τ' ∈ SiegelGeometry.exi_130 g, SiegelGeometry.toR (SiegelGeometry.exists_derivation_over_algebraic_extension A) * SiegelGeometry.complex_of_rooted_direction_system τ = SiegelGeometry.complex_of_rooted_direction_system τ' * SiegelGeometry.toR (SiegelGeometry.exists_derivation_over_algebraic_extension A) →
  ∃ (s : ℂ) (n : (SiegelGeometry.power_series_order_ideal g → Fin (2 * D)) → ℤ) (x : (SiegelGeometry.power_series_order_ideal g → Fin (2 * D)) → SiegelGeometry.power_series_order_ideal g → ℤ), s ≠ 0 ∧ ∀ y,
    s * SiegelGeometry.finite_place_chordal_distance_properties.complex_series_value τ' ((D : ℝ)⁻¹ • SiegelGeometry.toR (SiegelGeometry.exists_derivation_over_algebraic_extension A) *ᵥ y) =
      ∑ m, eval_product_coeff_relation (n m / (8 * D ^ 4)) * PeriodUniformization (-J (Fin g) ℤ) (exists_fraction_of_adjoin_eq (2 * D ^ 2) (x m)) (SiegelGeometry.finite_place_chordal_distance_properties.complex_series_value τ) y
def dedekind_model_condition_3 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (𝒜 : Submodule ℚ (ι → ℝ)) (B : 𝒜 →ₗ[ℚ] 𝒜 →ₗ[ℚ] ℝ)
  (f f' : 𝒜 →ₗ[ℚ] 𝒜) (φ φ' : Matrix ι ι ℚ) (Q : Matrix ι ι ℝ), (∀ x y, B x y = B y x) → (∀ x, 0 ≤ B x x) →
  (∀ x, (f x : ι → ℝ) = MatrixSubmoduleGeometry.exists_positive_trace_ratio φ *ᵥ x ∧ (f' x : ι → ℝ) = MatrixSubmoduleGeometry.exists_positive_trace_ratio φ' *ᵥ x) → (∀ x y, B x (f y) = B (f' x) y) →
  Q.PosDef → (MatrixSubmoduleGeometry.exists_positive_trace_ratio φ)ᵀ * Q = Q * MatrixSubmoduleGeometry.exists_positive_trace_ratio φ' → ∀ x, B (f x) (f x) ≤ ((φ' * φ).trace : ℚ) * B x x
def residue_specialization_index : Prop := ∀ g (M : ℕ), 4 ∣ M → 0 < M → ∃ c : ℝ, ∀ τ ∈ SiegelGeometry.exi_130 g, NaturalScalarFamilyCondition (SiegelGeometry.number_field_evaluation_estimate M τ) →
  ∃ (𝒜 : Submodule ℚ (SiegelGeometry.power_series_order_ideal g → ℝ)) (B : 𝒜 →ₗ[ℚ] 𝒜 →ₗ[ℚ] ℝ), (∀ P, P ∈ 𝒜 ↔ NaturalScalarFamilyCondition (definable_exists_of_reindexing M τ P)) ∧ (∀ x y, B x y = B y x) ∧
    (∀ a, ∃ h : mixed_monomial_coordinate a ∈ 𝒜, B ⟨_, h⟩ ⟨_, h⟩ = 0) ∧ ∀ x : 𝒜, 0 ≤ B x x ∧ B x x ≤ complex_vector_height (definable_exists_of_reindexing M τ x) + c * (complex_vector_height (SiegelGeometry.number_field_evaluation_estimate M τ) + 1) ∧
      (∀ N, 0 < N → M ∣ N → NaturalScalarFamilyCondition (definable_exists_of_reindexing N τ x) ∧ complex_vector_height (definable_exists_of_reindexing N τ x) ≤ B x x + c * (complex_vector_height (SiegelGeometry.number_field_evaluation_estimate M τ) + 1)) ∧
      ∀ φ : SiegelGeometry.upper_half_plane_relation g ℤ, SiegelGeometry.complex_of_rooted_direction_system τ * SiegelGeometry.toR (SiegelGeometry.exists_derivation_over_algebraic_extension φ) = SiegelGeometry.toR (SiegelGeometry.exists_derivation_over_algebraic_extension φ) * SiegelGeometry.complex_of_rooted_direction_system τ → ∃ y : 𝒜,
        (y : SiegelGeometry.power_series_order_ideal g → ℝ) = SiegelGeometry.toR (SiegelGeometry.exists_derivation_over_algebraic_extension φ) *ᵥ x ∧ B y y ≤ -((φ * J (Fin g) ℤ * φᵀ * J (Fin g) ℤ).trace : ℝ) * B x x

def scaled_corrections_mem_valuation_subring : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) J (f : (ι → ℝ) → ℂ) (β a : ℝ) (q w : ι → ℝ) (R : ℕ),
  DifferentiablePointGerm E J f → (∀ x, ‖f x‖ ≤ β) → 0 ≤ exists_bounded_radical_certificate E J w → 60 * R * exists_bounded_radical_certificate E J w ≤ 1 →
  (∀ j : ℤ, |a + j| ≤ R → f (q + (a + j) • w) = 0) → ∀ t : ℝ, |t| ≤ R → ‖f (q + t • w)‖ ≤ β * Real.exp (-(R / 2))
def BinaryPolynomial_1 : Prop := ∀ (K : Equ_100) [NumberField K] [IsGalois ℚ K] (G R : Type) [Group G] [Fintype G] [Fintype R]
  (s : G →* (K ≃ₐ[ℚ] K)) (d r : ℕ) (x : Fin r → R → K) (A : Matrix (Fin r) (Fin r) K) (η : ℝ) (γ : G → ℝ),
  Module.finrank ℚ K ≤ d * Nat.card s.range → A.det ≠ 0 → 0 ≤ η →
  (∀ i j (v : AbsoluteValue K ℝ), v (A i j) ≤ ⨆ a, v (x j a)) → (∀ j, complex_vector_height (fun a => (x j a : ℂ)) ≤ η) →
  (∀ σ, ‖(s σ A.det : ℂ)‖ ≤ r ^ r * Real.exp (-γ σ) * ∏ j, ⨆ a, ‖(s σ (x j a) : ℂ)‖) →
    ∑ σ, γ σ ≤ d * Nat.card G * (r * (η + Real.log r))
def theta_transformation_law_1 (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) (N : ℕ) (σ : ℂ → ℂ) (u : Matrix ι ι ℤ) (w : ι → ℝ) (c : ι → ℤ) : Prop :=
  (∀ j : ℤ, ∃ s : ℂ, ∀ a, σ (PeriodUniformization E (exists_fraction_of_adjoin_eq N a) θ (((j : ℝ) / N) • w)) =
    s * PeriodUniformization E (exists_fraction_of_adjoin_eq N (u *ᵥ a)) θ (((j : ℝ) / N) • (w + mixed_monomial_coordinate c))) ∧
  ∀ a b, σ (eval_product_coeff_relation (exists_integral_adjoint_separator E (exists_fraction_of_adjoin_eq N a) (exists_fraction_of_adjoin_eq N b) / 2)) = eval_product_coeff_relation (exists_integral_adjoint_separator E (exists_fraction_of_adjoin_eq N (u *ᵥ a)) (exists_fraction_of_adjoin_eq N (u *ᵥ b)) / 2)
def finite_place_chordal_distance_properties : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ c : ℕ, ∀ (E : Matrix ι ι ℤ) J θ (k : Equ_100) [NumberField k] (η : ℝ)
  (L : AddSubgroup (ι → ℤ)) (N' R : ℕ) (w : ι → ℝ) (y : Fin (4 * R + 3) → ι → ℝ), EvenAutomorphicFunctionConditions E J θ → 0 < N' → 1 ≤ η →
  (∀ a : ι → ℤ, N' • a ∈ L) → (∀ i, Dual E L (y i)) → 60 * R * exists_bounded_radical_certificate E J w ≤ 1 →
  (∀ σ : ℂ ≃+* ℂ, (∀ x ∈ k, σ x = x) → ∀ N, 0 < N → ∃ u, ∃ b ∈ L, theta_transformation_law_1 E θ N σ u w b ∧ ∀ a ∈ L, u *ᵥ a ∈ L) →
  (∀ N, 0 < N → N' ∣ N → ∀ t : ℚ, |t| ≤ R → NaturalScalarFamilyCondition (is_algebraic_of_mem_adjoin_1 E θ N ((t : ℝ) • w)) ∧ complex_vector_height (is_algebraic_of_mem_adjoin_1 E θ N ((t : ℝ) • w)) ≤ η) →
  (∀ P x, ∃ h, ‖θ x‖ ≤ Real.exp η * ‖PeriodUniformization E (mat_110 h) θ P‖) →
  c * Module.finrank ℚ k * (η + Real.log (R + 1)) < R → ∀ n : ℕ, ∃ ξ : Fin _ → ℂ, ξ ≠ 0 ∧ ∀ j : ℤ, |j| ≤ R * 2 ^ n →
    ∀ a ∈ L, ∑ i, ξ i * PeriodUniformization E (y i) θ (((j : ℝ) / 2 ^ n) • w + mixed_monomial_coordinate a) = 0
def height_condition_finitely_generated_subfield : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) J (r : ℕ) (f : Fin r → (ι → ℝ) → ℂ)
  (L : AddSubgroup (ι → ℤ)) (N : ℕ) (w : ι → ℝ) W, 0 < N → (∀ a : ι → ℤ, N • a ∈ L) → (∀ i, DifferentiablePointGerm E J (f i)) →
  IsLeast (FiberDegreeCompatibility J w) W → (∀ n : ℕ, ∃ ξ : Fin r → ℂ, ξ ≠ 0 ∧ ∀ j : ℤ, |j| ≤ 2 ^ n → ∀ a ∈ L,
    ∑ i, ξ i * f i (((j : ℝ) / 2 ^ n) • w + mixed_monomial_coordinate a) = 0) → ∃ ξ : Fin r → ℂ, ξ ≠ 0 ∧ ∀ x ∈ W, ∑ i, ξ i * f i x = 0
def siegel_family_number_field_valuation_condition : Prop := ∀ n : ℕ, ∃ c : ℕ, ∀ (ν : (Fin n → ℤ) → ℝ) (X : ℝ), 1 ≤ X → (∀ a b, ν (a + b) ≤ ν a + ν b) →
  (∀ (t : ℤ) a, ν (t • a) = |(t : ℝ)| * ν a) → (∀ i, ν (Pi.single i 1) ≤ X) → (∀ a, ν a * X < 1 → ν a = 0) →
  ∀ a, ν a = 0 → ∃ q : ℤ, q ≠ 0 ∧ q • a ∈ Submodule.span ℤ {b | ν b = 0 ∧ ∀ i, |(b i : ℝ)| ≤ (X + 1) ^ c}
def small_height_implies_bounded_torsion : Prop := ∃ c : ℕ, ∀ (k : Equ_100) [NumberField k] (x : k), x ≠ 0 →
  Height.logHeight₁ x * (Module.finrank ℚ k + 2) ^ c < 1 → ∃ e : ℕ, 0 < e ∧ e ≤ (Module.finrank ℚ k + 2) ^ c ∧ x ^ e = 1
def number_field_prime_of_power_adjoin : Prop := SiegelGeometry.absolute_value_hypothesis → SiegelGeometry.valuation_reduction_principle → SiegelGeometry.finite_place_chordal_distance_properties.extend_with_witnesses → SiegelGeometry.finite_place_chordal_distance_properties.assemble_complex_blocks → SiegelGeometry.finite_place_chordal_distance_properties.bounded_integral_relation_of_rational → MatrixSubmoduleGeometry.decode_assignment → MatrixSubmoduleGeometry.curve_point_bound_3 → dedekind_extension_condition_13 → integral_differential_tensor_lattice → is_compatible_lie_extension → residue_specialization_index → finite_place_chordal_distance_properties → height_condition_finitely_generated_subfield → number_field_prime_condition

end is_admissible_matrix.galois_equivariant_correspondence_growth
