import P.AevalPreservesCongruence_M06732
import P.NormalizedWeightCoordinates_M00909
import P.AnalyticLocalSection_M21610

set_option autoImplicit false
noncomputable section
namespace differential_continuity_condition.local_section_transform_1
open Matrix Complex SiegelGeometry
open differential_continuity_condition.OrthogonalCoordinateConditions (smooth_bilinear_compact_bound con_100 aeval_preserves_congruence subobject_family_relation complex_vector_matrix_condition zmod_linear_independence_condition SmallParameterValuation)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {m g : ℕ} {Q : Matrix (Fin m) (Fin m) ℤ}

abbrev IteratedIdealBounds (m : ℕ) (R : Type) := Matrix (Fin m) (Fin m) R
structure ModularDivisibilityData (Q : IteratedIdealBounds m ℤ) (g : ℕ) where
  c : Fin m → upper_half_plane_relation g ℚ
  sp : ∀ i, PlaceSpecialization (c i)
  cl : ∀ i j, c i * c j + c j * c i = (-2 * Q i j : ℚ) • 1
  pos : 0 < g
  sig : zmod_linear_independence_condition Q
section
variable (R : Type) [Field R] (K : ModularDivisibilityData Q g)
def eventually_bounded_family_relation_of_mem_adjoin (Q : IteratedIdealBounds m ℤ) : IteratedIdealBounds m R := Q.map (Int.cast : ℤ → R)
def integral_matrix_relation {R : Type} [Field R] (Q : IteratedIdealBounds m ℤ) (A : IteratedIdealBounds m R) : Prop := Aᵀ * eventually_bounded_family_relation_of_mem_adjoin R Q + eventually_bounded_family_relation_of_mem_adjoin R Q * A = 0
def ModularDivisibilityData.commuting_span_involution_bound : (Fin m → R) →ₗ[R] upper_half_plane_relation g R := Fintype.linearCombination R fun i => (K.c i).map (Rat.cast : ℚ → R)
def ModularDivisibilityData.lie_representation_of_adjoint_generation (A : IteratedIdealBounds m R) : upper_half_plane_relation g R := (-4 : R)⁻¹ • ∑ j, K.commuting_span_involution_bound R ((A * (eventually_bounded_family_relation_of_mem_adjoin R Q)⁻¹)ᵀ j) * K.commuting_span_involution_bound R (Pi.single j 1)
def ModularDivisibilityData.transfer_derivation_bounds : Lie g := LieSubalgebra.lieSpan ℚ _ {Y | ∃ A, integral_matrix_relation Q A ∧ Y = K.lie_representation_of_adjoint_generation ℚ A}
def ModularDivisibilityData.automorphy_factor_norm_bounds (z : Fin m → ℂ) : upper_half_plane_relation g ℝ :=
  (-2 / (smooth_bilinear_compact_bound Q z (star z)).re) • (K.commuting_span_involution_bound ℝ (fun i => (z i).re) * K.commuting_span_involution_bound ℝ fun i => (z i).im)
def ModularDivisibilityData.lo (z : Fin m → ℂ) : WittCoordinateLift g := (K.commuting_span_involution_bound ℂ z).toBlocks₂₁
def ModularDivisibilityData.translated_coordinate_estimate (z : Fin m → ℂ) : WittCoordinateLift g := (K.commuting_span_involution_bound ℂ z).toBlocks₁₁ * (K.lo z)⁻¹
def ModularDivisibilityData.AlgebraicCoordinateData : Set (Fin m → ℂ) := {z ∈ con_100 Q | ∃ τ ∈ exi_130 g, complex_of_rooted_direction_system τ = K.automorphy_factor_norm_bounds z}
def ModularDivisibilityData.Lift (x : upper_half_plane_relation g ℚ) (h : IteratedIdealBounds m ℤ) (ε : ℚ) : Prop :=
  ∀ v, x * K.commuting_span_involution_bound ℚ v = ε • K.commuting_span_involution_bound ℚ (eventually_bounded_family_relation_of_mem_adjoin ℚ h *ᵥ v) * x
def ModularDivisibilityData.FilteredRationalSection (σ : WittCoordinateLift g → Fin m → ℂ) : Prop := (∀ i, differential_continuity_condition.DifferentiablePointGerm (exi_130 g) fun τ => σ τ i) ∧
  ∀ z ∈ K.AlgebraicCoordinateData, ∃ t : ℂ, t ≠ 0 ∧ σ (K.translated_coordinate_estimate z) = t • z
def ModularDivisibilityData.directional_valuation_bounds (σ : WittCoordinateLift g → Fin m → ℂ) (G : Subgroup (GL (Fin m) ℤ)) (γ : G) (τ : WittCoordinateLift g) : WittCoordinateLift g := K.translated_coordinate_estimate (aeval_preserves_congruence γ.1 (σ τ))
def ModularDivisibilityData.sec_103 (σ : WittCoordinateLift g → Fin m → ℂ) (G : Subgroup (GL (Fin m) ℤ)) (γ : G) (τ : WittCoordinateLift g) : ℂ :=
  (K.lo (aeval_preserves_congruence γ.1 (σ τ))).det / (K.lo (σ τ)).det
end

def alg_of_size_of_invariant_siegel_quot : Prop := ∀ m g (Q : IteratedIdealBounds m ℤ) (K : ModularDivisibilityData Q g), Q.IsSymm ∧ Q.det ≠ 0 ∧ (∀ (R : Type) [Field R] [CharZero R],
    Function.Injective (K.commuting_span_involution_bound R) ∧ (∀ v, PlaceSpecialization (K.commuting_span_involution_bound R v) ∧ ∀ w,
      K.commuting_span_involution_bound R v * K.commuting_span_involution_bound R w + K.commuting_span_involution_bound R w * K.commuting_span_involution_bound R v = (-2 * v ⬝ᵥ eventually_bounded_family_relation_of_mem_adjoin R Q *ᵥ w) • 1 ∧
      (K.commuting_span_involution_bound R v * K.commuting_span_involution_bound R w).trace = -2 * g * v ⬝ᵥ eventually_bounded_family_relation_of_mem_adjoin R Q *ᵥ w ∧ integral_matrix_relation Q ((vecMulVec v w - vecMulVec w v) * eventually_bounded_family_relation_of_mem_adjoin R Q) ∧
      K.commuting_span_involution_bound R v * K.commuting_span_involution_bound R w - K.commuting_span_involution_bound R w * K.commuting_span_involution_bound R v = (-4 : R) • K.lie_representation_of_adjoint_generation R ((vecMulVec v w - vecMulVec w v) * eventually_bounded_family_relation_of_mem_adjoin R Q)) ∧
    IsLinearMap R (K.lie_representation_of_adjoint_generation R) ∧ ∀ A, integral_matrix_relation Q A → PlaceSpecialization (K.lie_representation_of_adjoint_generation R A) ∧
      (∀ v, K.lie_representation_of_adjoint_generation R A * K.commuting_span_involution_bound R v - K.commuting_span_involution_bound R v * K.lie_representation_of_adjoint_generation R A = K.commuting_span_involution_bound R (A *ᵥ v)) ∧
      K.lie_representation_of_adjoint_generation R A ∈ Submodule.span R {Y | ∃ v w, Y = K.commuting_span_involution_bound R v * K.commuting_span_involution_bound R w - K.commuting_span_involution_bound R w * K.commuting_span_involution_bound R v} ∧
      ∀ B, integral_matrix_relation Q B → integral_matrix_relation Q (A * B - B * A) ∧
        K.lie_representation_of_adjoint_generation R (A * B - B * A) = K.lie_representation_of_adjoint_generation R A * K.lie_representation_of_adjoint_generation R B - K.lie_representation_of_adjoint_generation R B * K.lie_representation_of_adjoint_generation R A) ∧
  (∀ Y, Y ∈ K.transfer_derivation_bounds ↔ ∃ A, integral_matrix_relation Q A ∧ Y = K.lie_representation_of_adjoint_generation ℚ A) ∧ (∀ Y, Y ∈ derivation_residue_set K.transfer_derivation_bounds ↔ ∃ A, integral_matrix_relation Q A ∧ Y = K.lie_representation_of_adjoint_generation ℝ A) ∧
  ∀ (𝔨 : LieSubalgebra ℚ (IteratedIdealBounds m ℚ)) (𝔩 : Lie g), (∀ A, integral_matrix_relation Q A → (A ∈ 𝔨 ↔ K.lie_representation_of_adjoint_generation ℚ A ∈ 𝔩)) → ∀ A : IteratedIdealBounds m ℝ, integral_matrix_relation Q A →
    (A ∈ Submodule.span ℝ ((fun A : IteratedIdealBounds m ℚ => A.map (Rat.cast : ℚ → ℝ)) '' (𝔨 : Set (IteratedIdealBounds m ℚ))) ↔ K.lie_representation_of_adjoint_generation ℝ A ∈ derivation_residue_set 𝔩)
def valuation_bound_for_powered_evaluation : Prop := ∀ n (Q : IteratedIdealBounds (n + 2) ℤ), zmod_linear_independence_condition Q → ∀ z₀ ∈ con_100 Q, ∃ (g : ℕ) (K : ModularDivisibilityData Q g),
  ∃ z₁ ∈ connectedComponentIn (con_100 Q) z₀, ∃ τ ∈ exi_130 g, complex_of_rooted_direction_system τ = K.automorphy_factor_norm_bounds z₁ ∧ dyadic_quadratic_valuation_bound K.transfer_derivation_bounds τ = n
def analytic_derivative_condition_10 : Prop := ∀ m g (Q : IteratedIdealBounds m ℤ) (K : ModularDivisibilityData Q g),
  (∀ z ∈ con_100 Q, K.automorphy_factor_norm_bounds z * K.automorphy_factor_norm_bounds z = -1 ∧ PlaceSpecialization (K.automorphy_factor_norm_bounds z) ∧ (∀ t : ℂ, t ≠ 0 → t • z ∈ con_100 Q ∧ K.automorphy_factor_norm_bounds (t • z) = K.automorphy_factor_norm_bounds z) ∧
    ∃ A, integral_matrix_relation Q A ∧ K.automorphy_factor_norm_bounds z = (2 : ℝ) • K.lie_representation_of_adjoint_generation ℝ A ∧ (∀ B, complex_vector_matrix_condition Q z B ↔ B = A) ∧
      ∀ v, K.automorphy_factor_norm_bounds z * K.commuting_span_involution_bound ℝ v * K.automorphy_factor_norm_bounds z = -K.commuting_span_involution_bound ℝ (v + (2 : ℝ) • A *ᵥ A *ᵥ v)) ∧
  (∀ z ∈ K.AlgebraicCoordinateData, K.translated_coordinate_estimate z ∈ exi_130 g ∧ complex_of_rooted_direction_system (K.translated_coordinate_estimate z) = K.automorphy_factor_norm_bounds z ∧ (K.lo z).det ≠ 0 ∧
    2 ^ g * (‖(K.lo z).det‖ * ((K.translated_coordinate_estimate z).map im).det) ^ 2 = (-(smooth_bilinear_compact_bound Q z (star z)).re) ^ g ∧
    ∀ (δ : GermExpressionBound g) (h : GL (Fin m) ℤ), K.Lift (exists_derivation_over_algebraic_extension δ.1) h.1 1 → aeval_preserves_congruence h z ∈ K.AlgebraicCoordinateData ∧ K.translated_coordinate_estimate (aeval_preserves_congruence h z) = arithmeticAction_1 δ.1 (K.translated_coordinate_estimate z) ∧
      (K.lo (aeval_preserves_congruence h z)).det = (den δ.1 (K.translated_coordinate_estimate z)).det ^ 2 * (K.lo z).det) ∧ ∃ σ, K.FilteredRationalSection σ
def eventual_polynomial_data_of_algebraicity : Prop := ∀ m g (Q : IteratedIdealBounds m ℤ) (K : ModularDivisibilityData Q g), ∃ C : ℝ, ∀ z ∈ con_100 Q, smooth_bilinear_compact_bound Q z (star z) = -1 →
  1 + ((K.automorphy_factor_norm_bounds z)ᵀ * K.automorphy_factor_norm_bounds z).trace ≤ C * ‖z‖ ^ 4 ∧ ‖z‖ ^ 2 ≤ C * (1 + ((K.automorphy_factor_norm_bounds z)ᵀ * K.automorphy_factor_norm_bounds z).trace)
def matrix_norm_condition : Prop := ∀ m g (Q : IteratedIdealBounds m ℤ) (K : ModularDivisibilityData Q g), K.translated_coordinate_estimate '' K.AlgebraicCoordinateData = exists_uniform_specialization_bounds K.transfer_derivation_bounds ∧
  ∀ z ∈ K.AlgebraicCoordinateData, connectedComponentIn (con_100 Q) z = K.AlgebraicCoordinateData
def lie_filtration_condition : Prop := ∀ m g (Q : IteratedIdealBounds m ℤ) (K : ModularDivisibilityData Q g) (h : GL (Fin m) ℤ), h.1ᵀ * Q * h.1 = Q →
  ∃ (x : upper_half_plane_relation g ℚ) (ε ν : ℚ), ν ≠ 0 ∧ xᵀ * J (Fin g) ℚ * x = ν • J (Fin g) ℚ ∧ (ε = 1 ∨ ε = -1) ∧ K.Lift x h.1 ε ∧
    (∀ z, K.automorphy_factor_norm_bounds (aeval_preserves_congruence h z) = toR x * K.automorphy_factor_norm_bounds z * (toR x)⁻¹) ∧ ∃ φ : K.transfer_derivation_bounds ≃ₗ⁅ℚ⁆ K.transfer_derivation_bounds, ∀ A, (φ A).1 = x * A.1 * x⁻¹
def SubobjectUltraproduct : Prop := ∀ m g (Q : IteratedIdealBounds m ℤ) (K : ModularDivisibilityData Q g), K.AlgebraicCoordinateData.Nonempty → ∃ F : Finset (GL (Fin m) ℤ), ∀ h, subobject_family_relation Q K.AlgebraicCoordinateData h →
  ∃ h' ∈ F, subobject_family_relation Q K.AlgebraicCoordinateData h' ∧ ∃ δ : GermExpressionBound g, K.Lift (exists_derivation_over_algebraic_extension δ.1) (h * h'⁻¹).1 1
def local_ideal_condition : Prop := ∀ m g (Q : IteratedIdealBounds m ℤ) (K : ModularDivisibilityData Q g) (N : ℕ), 0 < N → ∀ z ∈ K.AlgebraicCoordinateData, ∃ N' : ℕ, 0 < N' ∧ ∀ δ : GermExpressionBound g,
  congruent_at_prime N' δ.1 1 → arithmeticAction_1 δ.1 (K.translated_coordinate_estimate z) ∈ K.translated_coordinate_estimate '' K.AlgebraicCoordinateData → ∃ h : GL (Fin m) ℤ, subobject_family_relation Q K.AlgebraicCoordinateData h ∧
    (∀ i j, (N : ℤ) ∣ (h.1 - 1) i j) ∧ K.Lift (exists_derivation_over_algebraic_extension δ.1) h.1 1
def radius_degree_condition : Prop := ∀ m g (Q : IteratedIdealBounds m ℤ) (K : ModularDivisibilityData Q g) G, OrthogonalCoordinateConditions.matrix_subgroup_condition Q K.AlgebraicCoordinateData G → ∀ z ∈ K.AlgebraicCoordinateData,
  ∃ (G₀ : Subgroup G) (N : ℕ), G₀.Normal ∧ G₀.FiniteIndex ∧ 0 < N ∧ (∀ γ ∈ G₀, ∃ δ : GermExpressionBound g, K.Lift (exists_derivation_over_algebraic_extension δ.1) γ.1.1 1) ∧
    ∀ δ : GermExpressionBound g, congruent_at_prime N δ.1 1 → arithmeticAction_1 δ.1 (K.translated_coordinate_estimate z) ∈ K.translated_coordinate_estimate '' K.AlgebraicCoordinateData → ∃ γ ∈ G₀, K.Lift (exists_derivation_over_algebraic_extension δ.1) γ.1.1 1
def bounded_rational_parameter_existence : Prop := ∀ m g (Q : IteratedIdealBounds m ℤ) (K : ModularDivisibilityData Q g) G σ, OrthogonalCoordinateConditions.matrix_subgroup_condition Q K.AlgebraicCoordinateData G → K.AlgebraicCoordinateData.Nonempty → K.FilteredRationalSection σ →
  ApproximateRootTranslations K.transfer_derivation_bounds (K.directional_valuation_bounds σ G) (K.sec_103 σ G) 2
def polynomial_method_condition_1 : Prop := ∀ m g (Q : IteratedIdealBounds m ℤ) (K : ModularDivisibilityData Q g) (G : Subgroup (GL (Fin m) ℤ)) σ (Λ : Subgroup G) (n : ℕ), (∀ γ ∈ G, subobject_family_relation Q K.AlgebraicCoordinateData γ) → K.FilteredRationalSection σ →
  SmallParameterValuation (exists_uniform_specialization_bounds K.transfer_derivation_bounds) (differential_continuity_condition.filtered_piece_le_homogeneous_image K.transfer_derivation_bounds (K.directional_valuation_bounds σ G) (K.sec_103 σ G) 2 Λ) (differential_continuity_condition.dyadic_derivation_condition K.transfer_derivation_bounds (K.directional_valuation_bounds σ G) Λ)
    (fun τ τ' => ∃ γ ∈ Λ, τ' = K.directional_valuation_bounds σ G γ τ) n →
  SmallParameterValuation K.AlgebraicCoordinateData (OrthogonalCoordinateConditions.filtered_piece_le_homogeneous_image Q K.AlgebraicCoordinateData (Λ.map G.subtype)) (OrthogonalCoordinateConditions.dyadic_derivation_condition Q K.AlgebraicCoordinateData (Λ.map G.subtype)) (OrthogonalCoordinateConditions.Eqv (Λ.map G.subtype)) n
def even_theta_relations_condition_3 : Prop := ∀ (A B : Type) (X : Set A) (Y : Set B) (φ : A → B) 𝓕 𝓖 (S : Set A → Prop) (T : Set B → Prop)
  (R : A → A → Prop) (R' : B → B → Prop) (n : ℕ), φ '' X = Y →
  (∀ f ∈ 𝓕, ∃ f' ∈ 𝓖, ∀ p ∈ X, f p = 0 ↔ f' (φ p) = 0) → (∀ f' ∈ 𝓖, ∃ f ∈ 𝓕, ∀ p ∈ X, f p = 0 ↔ f' (φ p) = 0) →
  (∀ W, S W ↔ ∃ W', T W' ∧ W = X ∩ φ ⁻¹' W') → (∀ p ∈ X, ∀ q, R p q ↔ q ∈ X ∧ R' (φ p) (φ q)) →
  SmallParameterValuation Y 𝓖 T R' n → SmallParameterValuation X 𝓕 S R n

end differential_continuity_condition.local_section_transform_1
