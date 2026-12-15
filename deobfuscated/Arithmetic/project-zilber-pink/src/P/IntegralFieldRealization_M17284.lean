import P.WittCoordinateLift_M45598

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace
open Matrix IsHypersurfacePresentation MvPolynomial

variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime] (e : RationalMatrixAlgebraConditions D C p) {M : ℕ} (N : ℕ) (a a' : integral_matrix_polynomial_bound.AnalyticLocalSection e.w C e.s M)
  (κ : transform_compatible D.n (EventuallyRingHom p)) {A : Type} [CommRing A] (j : e.W →+* A)
abbrev Bou_100 := MvPolynomial (a.R ⊕ a'.R ⊕ Fin e.s.N × Fin e.s.N) e.W
def val (x : a.R →+* A) (x' : a'.R →+* A) (Γ : transform_compatible e.s.N A) (f : Bou_100 e a a') : A :=
  eval₂ j (Sum.elim x (Sum.elim x' fun i => Γ i.1 i.2)) f
def IndicatorDecomposition (α : transform_compatible D.n ℚ) (y : complex_coordinate_condition D.n ℝ) (x : a.R →+* e.w.V) (x' : a'.R →+* e.w.V) (Γ : transform_compatible e.s.N e.w.V) : Prop :=
  integral_matrix_polynomial_bound.WeightedPullbackData D D (p ^ (2 * N)) α ∧ matrix_congruent_at_level M (skew_adjoint_of_hermitian_contraction p α) κ ∧ ∃ E E', a.power_series_evaluation_condition x y E ∧ a'.power_series_evaluation_condition x' (integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials α y) E' ∧
    (p : ℂ) ^ (2 * N) • (E' * integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses α) = Γ.map e.w.V.subtype * E
def matrix_point_compatibility (x : a.R →+* A) (x' : a'.R →+* A) (Γ : transform_compatible e.s.N A) : Prop :=
  ∀ f, (∀ α y ξ coordinate_values Γ', IndicatorDecomposition e N a a' κ α y ξ coordinate_values Γ' → val e a a' e.ι ξ coordinate_values Γ' f = 0) → val e a a' j x x' Γ f = 0
def WeightReflectionOrbit (α : transform_compatible D.n ℚ) (y : complex_coordinate_condition D.n ℝ) : Prop := ∃ d β β' τ h, Nat.Coprime d p ∧ integral_matrix_polynomial_bound.WeightedPullbackData D D d β ∧ integral_matrix_polynomial_bound.WeightedPullbackData D D d β' ∧
  y = integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials β D.y₀ ∧ integral_matrix_polynomial_bound.Gal_100 e.w e.𝔱 3 h τ ∧ integral_matrix_polynomial_bound.WeightedPullbackData D D (p ^ N) τ ∧ h ∈ Submodule.span ℂ (block_mem_lie_algebra_iff '' (derivation_residue_set e.𝔱 : Set (complex_coordinate_condition D.n ℝ))) ∧
  (∀ x, (∀ y ∈ D.X, D.complex_structure_intertwine y *ᵥ x = 0) → ad D.L ℂ h *ᵥ x = 0) ∧ α * β = β' * (τ * e.δ ^ N)
def subspace_weight (x : a.R →+* A) (x' : a'.R →+* A) (Γ : transform_compatible e.s.N A) : Prop := ∀ (i : ℕ) f, (∀ α y ξ coordinate_values Γ', WeightReflectionOrbit e N α y →
  IndicatorDecomposition e N a a' κ α y ξ coordinate_values Γ' → (p : e.w.V) ^ i ∣ val e a a' e.ι ξ coordinate_values Γ' f) → (p : A) ^ i ∣ val e a a' j x x' Γ f
def bounded_correction_condition (φ : A →+* A) : Prop := comm_ring_condition p A ∧ Lift p φ ∧ φ.comp j = j.comp e.valuation_ring_endomorphism ∧ (Ideal.span {(p : A)}).IsMaximal
def IntegralFieldRealization (x : a.R →+* A) : Prop := ∃ ξ y E, a.power_series_evaluation_condition ξ y E ∧ ∀ c, (∀ i, a.d i c = 0) → ∃ w, e.ι w = ξ c ∧ x c = j w
def transform_compatible_at (φ : A →+* A) (x : a.R →+* A) (G : transform_compatible e.s.N A) : Prop := ∃ φ₀, integral_matrix_polynomial_bound.Lift a φ₀ ∧ ControlledFiberMap p e.H (e.exi_103 a φ₀) φ x G
def twisted_matrix_product {n : ℕ} (φ : A →+* A) (G : transform_compatible n A) : ℕ → transform_compatible n A
  | 0 => 1
  | N + 1 => (twisted_matrix_product φ G N).map φ * G
def LieEndomorphismCompatibility (Γ₀ : transform_compatible e.s.N A) : Prop := ∀ (F : Type) [Field F] [CharZero F] (f : A →+* F),
  ∃ g ∈ growth_subalgebra.G e.H ⊤ (⊤ : Subring F), Γ₀.map f = (p : F) ^ N • g
def laurent_series_compatible {k : Type} [Field k] (ρ : A →+* LaurentSeries k) {R : Type} [CommRing R] (x : R →+* A) : Prop :=
  ∀ f, ρ (x f) ∈ (algebraMap (PowerSeries k) (LaurentSeries k)).range
def universal_derivation_condition (Q : ∀ {M : ℕ} (_ : integral_matrix_polynomial_bound.AnalyticLocalSection e.w C e.s M) (O : Type) [CommRing O], (e.W →+* O) → (O →+* O) → Prop) : Prop :=
  ∀ M, M.Coprime p → ∀ a ∈ e.𝒜 (3 * M), ∀ (O : Type) [CommRing O] j φ, bounded_correction_condition e j φ → Q a O j φ
structure LaurentSeriesSpecialization : Prop where
  exists_extension_of_transcendence_basis : universal_derivation_condition e fun {M} a O _ j φ => ∀ (k : Type) [Field k] [IsAlgClosed k] (ρ : O →+* LaurentSeries k) N x G G' Γ₀,
    Function.Surjective ρ → ρ p = 0 → IntegralFieldRealization e a j x → laurent_series_compatible ρ x → transform_compatible_at e a φ x G → IsUnit (exists_open_root_multiplicity_bound e.H e.μ G) →
    differential_family_bound p e.H e.μ ⊤ G' → IsUnit (exists_open_root_multiplicity_bound e.H e.μ G') → LieEndomorphismCompatibility e N Γ₀ → com_120 φ G G' Γ₀ → ∃ a' ∈ e.𝒜 M, ∃ κ ∈ exists_subgroup_matrix_decomposition D p 3, ∃ x' g G₂, laurent_series_compatible ρ x' ∧ Lie.ProductFieldAutomorphism e.H.L g ∧
      subspace_weight e N a a' κ j x x' (g * (Γ₀.map (φ ^ N : O →+* O) * twisted_matrix_product φ G N)) ∧ transform_compatible_at e a' φ x' G₂ ∧
      com_120 φ (G'.map (φ ^ N : O →+* O)) G₂ g
  exists_universal_support_polynomial : universal_derivation_condition e fun {M} a O _ j φ => ∀ N x G, ∀ a₁ ∈ e.𝒜 M, ∀ a₂ ∈ e.𝒜 M, ∀ κ₁ ∈ exists_subgroup_matrix_decomposition D p 3, ∀ κ₂ ∈ exists_subgroup_matrix_decomposition D p 3,
    ∀ x₁ x₂ Γ (g : transform_compatible e.s.N O), transform_compatible_at e a φ x G → IsUnit (exists_open_root_multiplicity_bound e.H e.μ G) → IsUnit g → subspace_weight e N a a₁ κ₁ j x x₁ Γ →
      subspace_weight e N a a₂ κ₂ j x x₂ (g * Γ) → subspace_weight e 0 a₁ a₂ (κ₂ * κ₁⁻¹) j x₁ x₂ g
  polynomial_criterion_of_basis_eval : universal_derivation_condition e fun {M} a O _ j φ => ∀ N, ∀ a' ∈ e.𝒜 M, ∀ κ ∈ exists_subgroup_matrix_decomposition D p 3, ∀ (φ' : PowerSeries O →+* PowerSeries O) x x' G G' Γ,
    φ' .X = .X ^ p → (∀ c, φ' (.C c) = .C (φ c)) → transform_compatible_at e a φ' x G → transform_compatible_at e a' φ' x' G' → IsUnit (exists_open_root_multiplicity_bound e.H e.μ G) →
    com_120 φ' G G' Γ → RingBifiltration e.H e.μ Γ → subspace_weight e N a a' κ j (PowerSeries.constantCoeff.comp x) (PowerSeries.constantCoeff.comp x')
      (Γ.map PowerSeries.constantCoeff) → subspace_weight e N a a' κ (PowerSeries.C.comp j) x x' Γ
  alg : universal_derivation_condition e fun {M} a O _ j _ => ∀ N, ∀ a' ∈ e.𝒜 M, ∀ κ x x' Γ, matrix_point_compatibility e N a a' κ j x x' Γ →
    (∀ i, IsAlgebraic ↥(x.range ⊔ j.range) (x' (a'.t i))) ∧ ∀ i i', IsAlgebraic ↥(x.range ⊔ j.range) (Γ i i')
  vanishing_of_monomial_relations : ∀ M, M.Coprime p → ∀ a ∈ e.𝒜 (3 * M), ∀ a' ∈ e.𝒜 (3 * M), ∀ N κ ξ coordinate_values Γ, matrix_point_compatibility e N a a' κ e.ι ξ coordinate_values Γ →
    ∃ α y, IndicatorDecomposition e N a a' κ α y ξ coordinate_values Γ
def sized_presentation_condition : Prop := uniform_matrix_algebra_condition fun e _ => LaurentSeriesSpecialization e

end finite_scale_index.RankedValueSpace
