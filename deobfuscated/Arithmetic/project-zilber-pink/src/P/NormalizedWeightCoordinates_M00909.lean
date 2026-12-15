import P.WittCoordinateLift_M04243
import P.Closed_M14332

set_option autoImplicit false
noncomputable section
namespace differential_continuity_condition
open Matrix Complex differential_continuity_condition.OrthogonalCoordinateConditions
open SiegelGeometry (WittCoordinateLift upper_half_plane_relation GermExpressionBound arithmeticAction_1 den is_compatible_complex_structure_1 real_span_of_rational_matrices exists_uniform_specialization_bounds)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def exists_nsmul_mem_lattice_span {A G : Type} [Group G] (a : G → A → A) (Γ : Subgroup G) (W : Set A) : Set A :=
  {τ | ∃ γ ∈ Γ, ∃ τ' ∈ W, τ = a γ τ'}

variable {g : ℕ}

def DifferentiablePointGerm (D : Set (WittCoordinateLift g)) (f : WittCoordinateLift g → ℂ) : Prop :=
  DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => f (Matrix.of τ)) {τ | Matrix.of τ ∈ D}

def NormalizedWeightCoordinates (𝔥 : LieSubalgebra ℚ (upper_half_plane_relation g ℚ)) (u : upper_half_plane_relation g ℝ) : Prop :=
  ∀ A ∈ 𝔥, ∃ B ∈ 𝔥, u * A.map (Rat.cast : ℚ → ℝ) = B.map (Rat.cast : ℚ → ℝ) * u

section
variable (𝔥 : LieSubalgebra ℚ (upper_half_plane_relation g ℚ)) {G : Type} [Group G] (a : G → WittCoordinateLift g → WittCoordinateLift g) (j : G → WittCoordinateLift g → ℂ) (w : ℕ)

def SubmoduleLimitModel (γ : G) (δ : GermExpressionBound g) : Prop := ∀ τ ∈ exists_uniform_specialization_bounds 𝔥, a γ τ = arithmeticAction_1 δ.1 τ ∧ j γ τ = (den δ.1 τ).det ^ w

structure ApproximateRootTranslations : Prop where
  sp : ∀ A ∈ 𝔥, Aᵀ * J (Fin g) ℚ + J (Fin g) ℚ * A = 0
  ne : (exists_uniform_specialization_bounds 𝔥).Nonempty
  pos : 0 < w
  mul : ∀ τ ∈ exists_uniform_specialization_bounds 𝔥, a 1 τ = τ ∧ ∀ γ, a γ τ ∈ exists_uniform_specialization_bounds 𝔥 ∧
    ∀ δ, a (δ * γ) τ = a δ (a γ τ) ∧ j (δ * γ) τ = j δ (a γ τ) * j γ τ
  integral_of_derivation_valuation_bounds : ∀ γ, DifferentiablePointGerm (exists_uniform_specialization_bounds 𝔥) (j γ) ∧ ∀ p q, DifferentiablePointGerm (exists_uniform_specialization_bounds 𝔥) fun τ => a γ τ p q
  rat : ∀ γ, ∃ (φ : 𝔥 ≃ₗ⁅ℚ⁆ 𝔥) (ψ : upper_half_plane_relation g ℝ →ₗ[ℝ] upper_half_plane_relation g ℝ),
    (∀ A : 𝔥, ψ (A.1.map (Rat.cast : ℚ → ℝ)) = (φ A).1.map (Rat.cast : ℚ → ℝ)) ∧
      ∀ τ ∈ exists_uniform_specialization_bounds 𝔥, ∀ Y, is_compatible_complex_structure_1 τ Y → is_compatible_complex_structure_1 (a γ τ) (ψ Y)
  exists_universal_support_polynomial : ∀ γ, ∀ τ ∈ exists_uniform_specialization_bounds 𝔥, ‖j γ τ‖ ^ 2 * ((a γ τ).map im).det ^ w = (τ.map im).det ^ w
  arith : ∃ (G₀ : Subgroup G) (N : ℕ), G₀.Normal ∧ G₀.FiniteIndex ∧ 0 < N ∧ (∀ γ ∈ G₀, ∃ δ, SubmoduleLimitModel 𝔥 a j w γ δ) ∧
    ∀ δ : GermExpressionBound g, (∀ p q, (N : ℤ) ∣ (δ.1 - 1) p q) → NormalizedWeightCoordinates 𝔥 (δ.1.map (Int.cast : ℤ → ℝ)) → ∃ γ ∈ G₀, SubmoduleLimitModel 𝔥 a j w γ δ

structure IsForm_1 (Γ : Subgroup G) (k : ℕ) (f : WittCoordinateLift g → ℂ) : Prop where
  holo : DifferentiablePointGerm (exists_uniform_specialization_bounds 𝔥) f
  inv : ∀ γ ∈ Γ, ∀ τ ∈ exists_uniform_specialization_bounds 𝔥, f (a γ τ) = j γ τ ^ k * f τ
  scaled_span_pow_mul_mem : ∃ (C : ℝ) (n : ℕ), ∀ τ ∈ exists_uniform_specialization_bounds 𝔥, ∀ Y, is_compatible_complex_structure_1 τ Y →
    ‖f τ‖ ^ 2 * (τ.map im).det ^ (w * k) ≤ C * (1 + (Yᵀ * Y).trace) ^ n

def filtered_piece_le_homogeneous_image (Γ : Subgroup G) : Set (WittCoordinateLift g → ℂ) := {f | ∃ k, IsForm_1 𝔥 a j w Γ k f}

def dyadic_derivation_condition (Γ : Subgroup G) (S : Set (WittCoordinateLift g)) : Prop := ∃ 𝔨 ≤ 𝔥, (exists_uniform_specialization_bounds 𝔨).Nonempty ∧ S = exists_nsmul_mem_lattice_span a Γ (exists_uniform_specialization_bounds 𝔨)

end

def Quantitative_1 : Prop := ∀ (g : ℕ) (𝔥 : LieSubalgebra ℚ (upper_half_plane_relation g ℚ)) (G : Type) [Group G] (a : G → WittCoordinateLift g → WittCoordinateLift g)
  (j : G → WittCoordinateLift g → ℂ) (w : ℕ), ApproximateRootTranslations 𝔥 a j w → ∀ τ ∈ exists_uniform_specialization_bounds 𝔥, ∀ Y, is_compatible_complex_structure_1 τ Y →
    SmallParameterValuation (exists_uniform_specialization_bounds 𝔥) (filtered_piece_le_homogeneous_image 𝔥 a j w ⊤) (dyadic_derivation_condition 𝔥 a ⊤) (fun p q => ∃ γ, q = a γ p)
      (Module.finrank ℝ ↥(real_span_of_rational_matrices (𝔥 : Set (upper_half_plane_relation g ℚ)) ⊓
        LinearMap.ker (LinearMap.mulLeft ℝ Y + LinearMap.mulRight ℝ Y)) / 2)

def witt_lift_upper_half_plane_transform (u : upper_half_plane_relation g ℝ) (τ : WittCoordinateLift g) : WittCoordinateLift g := (u.map ofReal).toBlocks₂₁ * τ + (u.map ofReal).toBlocks₂₂
def siegel_transform_1 (u : upper_half_plane_relation g ℝ) (τ : WittCoordinateLift g) : WittCoordinateLift g := ((u.map ofReal).toBlocks₁₁ * τ + (u.map ofReal).toBlocks₁₂) * (witt_lift_upper_half_plane_transform u τ)⁻¹

def siegel_action_translation_condition : Prop := ∀ (g : ℕ) (𝔥 : LieSubalgebra ℚ (upper_half_plane_relation g ℚ)) (Γ : Subgroup (symplecticGroup (Fin g) ℝ)),
  (∀ A ∈ 𝔥, Aᵀ * J (Fin g) ℚ + J (Fin g) ℚ * A = 0) → (exists_uniform_specialization_bounds 𝔥).Nonempty → (∀ u ∈ Γ, NormalizedWeightCoordinates 𝔥 u.1) →
  (∃ F : Finset Γ, ∀ u : Γ, ∃ v ∈ F, ∃ δ : GermExpressionBound g, (u * v⁻¹).1.1 = δ.1.map (Int.cast : ℤ → ℝ)) →
  (∃ N : ℕ, 0 < N ∧ ∀ δ : GermExpressionBound g, (∀ p q, (N : ℤ) ∣ (δ.1 - 1) p q) → NormalizedWeightCoordinates 𝔥 (δ.1.map (Int.cast : ℤ → ℝ)) →
    ∃ u : Γ, u.1.1 = δ.1.map (Int.cast : ℤ → ℝ)) →
  ApproximateRootTranslations 𝔥 (fun u : Γ => siegel_transform_1 u.1.1) (fun u τ => (witt_lift_upper_half_plane_transform u.1.1 τ).det) 1

def matrix_differential_hypothesis_1 : Prop := Quantitative_1 ∧ siegel_action_translation_condition

end differential_continuity_condition
