import Mathlib

noncomputable section
namespace SiegelGeometry
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

abbrev WittCoordinateLift (g : ℕ) := Matrix (Fin g) (Fin g) ℂ
abbrev upper_half_plane_relation (g : ℕ) (R : Type) := Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R
abbrev GermExpressionBound (g : ℕ) := symplecticGroup (Fin g) ℤ

variable {g : ℕ}

def exi_130 (g : ℕ) : Set (WittCoordinateLift g) := {τ | τ.IsSymm ∧ (τ.map im).PosDef}

def den (γ : upper_half_plane_relation g ℤ) (τ : WittCoordinateLift g) : WittCoordinateLift g :=
  (γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ * τ + (γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₂

def arithmeticAction_1 (γ : upper_half_plane_relation g ℤ) (τ : WittCoordinateLift g) : WittCoordinateLift g :=
  ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * τ + (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂) * (den γ τ)⁻¹

structure IsForm_1 (Γ : Subgroup (GermExpressionBound g)) (k : ℕ) (f : WittCoordinateLift g → ℂ) : Prop where
  holo : DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => f (Matrix.of τ)) {τ | Matrix.of τ ∈ exi_130 g}
  inv : ∀ γ ∈ Γ, ∀ τ ∈ exi_130 g, f (arithmeticAction_1 γ.1 τ) = (den γ.1 τ).det ^ k * f τ
  bdd : ∀ (γ : GermExpressionBound g) (c : ℝ), 0 < c → ∃ C : ℝ, ∀ τ ∈ exi_130 g,
    (τ.map im - c • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef →
      ‖f (arithmeticAction_1 γ.1 τ)‖ ≤ C * ‖(den γ.1 τ).det‖ ^ k

def filtered_piece_le_homogeneous_image (Γ : Subgroup (GermExpressionBound g)) : Set (WittCoordinateLift g → ℂ) := {f | ∃ k, IsForm_1 Γ k f}

section
variable (𝓕 : Set (WittCoordinateLift g → ℂ)) (Γ : Subgroup (GermExpressionBound g))

def Closed_1 (W : Set (WittCoordinateLift g)) : Prop := ∃ T ⊆ 𝓕, W = {τ ∈ exi_130 g | ∀ f ∈ T, f τ = 0}

def matrix_domain_condition (W : Set (WittCoordinateLift g)) : Prop :=
  Closed_1 𝓕 W ∧ W.Nonempty ∧ ∀ A B, Closed_1 𝓕 A → Closed_1 𝓕 B → W ⊆ A ∪ B → W ⊆ A ∨ W ⊆ B

def exists_convex_interpolation_data (W : Set (WittCoordinateLift g)) : Set ℕ :=
  {n | ∃ c : Fin (n + 1) → Set (WittCoordinateLift g), StrictMono c ∧ ∀ i, matrix_domain_condition 𝓕 (c i) ∧ c i ⊆ W}

def dim (W : Set (WittCoordinateLift g)) : ℕ := sSup (exists_convex_interpolation_data 𝓕 W)

def is_compatible_complex_structure_1 (τ : WittCoordinateLift g) (J : upper_half_plane_relation g ℝ) : Prop :=
  J.map ofReal * fromRows τ (1 : WittCoordinateLift g) = I • fromRows τ (1 : WittCoordinateLift g)

def real_span_of_rational_matrices (U : Set (upper_half_plane_relation g ℚ)) : Submodule ℝ (upper_half_plane_relation g ℝ) :=
  Submodule.span ℝ ((fun A : upper_half_plane_relation g ℚ => A.map (Rat.cast : ℚ → ℝ)) '' U)

def exists_uniform_specialization_bounds (𝔥 : LieSubalgebra ℚ (upper_half_plane_relation g ℚ)) : Set (WittCoordinateLift g) :=
  {τ ∈ exi_130 g | ∃ J ∈ real_span_of_rational_matrices (𝔥 : Set (upper_half_plane_relation g ℚ)), is_compatible_complex_structure_1 τ J}

def dyadic_derivation_condition (S : Set (WittCoordinateLift g)) : Prop :=
  ∃ 𝔥, (exists_uniform_specialization_bounds 𝔥).Nonempty ∧ S = {τ | ∃ γ ∈ Γ, ∃ τ' ∈ exists_uniform_specialization_bounds 𝔥, τ = arithmeticAction_1 γ.1 τ'}

def local_derivation_defect (W : Set (WittCoordinateLift g)) : ℤ :=
  (sInf {n | ∃ S, dyadic_derivation_condition Γ S ∧ W ⊆ S ∧ dim 𝓕 S = n} : ℕ) - (dim 𝓕 W : ℤ)

def domain_pair_condition (V W : Set (WittCoordinateLift g)) : Prop :=
  matrix_domain_condition 𝓕 W ∧ W ⊆ V ∧
    ∀ W', matrix_domain_condition 𝓕 W' → W ⊂ W' → W' ⊆ V → local_derivation_defect 𝓕 Γ W < local_derivation_defect 𝓕 Γ W'

def coordinate_triple_condition (S V W : Set (WittCoordinateLift g)) : Prop :=
  ∃ T, dyadic_derivation_condition Γ T ∧ T ⊆ S ∧ Maximal (fun Y => matrix_domain_condition 𝓕 Y ∧ Y ⊆ V ∩ T) W ∧
    dim 𝓕 V + dim 𝓕 T < dim 𝓕 W + dim 𝓕 S

def witt_lift_matrix_differential_condition : Prop := ∀ V, matrix_domain_condition 𝓕 V → {W | domain_pair_condition 𝓕 Γ V W}.Finite

def matrix_differential_condition_5 : Prop :=
  ∀ S V, dyadic_derivation_condition Γ S → matrix_domain_condition 𝓕 V → V ⊆ S → ∃ 𝒬 : Set (Set (WittCoordinateLift g)), 𝒬.Finite ∧
    (∀ Q ∈ 𝒬, coordinate_triple_condition 𝓕 Γ S V Q) ∧ ∀ W, coordinate_triple_condition 𝓕 Γ S V W → ∃ Q ∈ 𝒬, W ⊆ Q

def search_procedure_spec : Prop :=
  (∀ τ ∈ exi_130 g, matrix_domain_condition 𝓕 {τ' | ∃ γ ∈ Γ, τ' = arithmeticAction_1 γ.1 τ}) ∧
  (∀ S, dyadic_derivation_condition Γ S → matrix_domain_condition 𝓕 S) ∧
  IsGreatest (exists_convex_interpolation_data 𝓕 (exi_130 g)) (g * (g + 1) / 2) ∧
  ∀ W, matrix_domain_condition 𝓕 W → ∃ S, IsLeast {S | dyadic_derivation_condition Γ S ∧ W ⊆ S} S

end

def matrix_subgroup_condition (Γ : Subgroup (GermExpressionBound g)) : Prop :=
  ∃ N : ℕ, 0 < N ∧ ∀ γ : GermExpressionBound g, (∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j) → γ ∈ Γ

def matrix_differential_hypothesis_1 : Prop :=
  ∀ (g : ℕ) (Γ : Subgroup (GermExpressionBound g)), matrix_subgroup_condition Γ →
    search_procedure_spec (filtered_piece_le_homogeneous_image Γ) Γ ∧ witt_lift_matrix_differential_condition (filtered_piece_le_homogeneous_image Γ) Γ ∧ matrix_differential_condition_5 (filtered_piece_le_homogeneous_image Γ) Γ

def matrix_differential_hypothesis : Prop :=
  ∀ (g : ℕ) (Γ : Subgroup (GermExpressionBound g)), matrix_subgroup_condition Γ → search_procedure_spec (filtered_piece_le_homogeneous_image Γ) Γ ∧
    ∀ V, matrix_domain_condition (filtered_piece_le_homogeneous_image Γ) V → dim (filtered_piece_le_homogeneous_image Γ) V = 1 → {W | domain_pair_condition (filtered_piece_le_homogeneous_image Γ) Γ V W}.Finite

end SiegelGeometry
