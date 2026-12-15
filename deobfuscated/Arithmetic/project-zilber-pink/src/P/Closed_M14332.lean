import Mathlib

set_option autoImplicit false
noncomputable section
namespace differential_continuity_condition.OrthogonalCoordinateConditions

section
variable {A : Type} (X : Set A) (𝓕 : Set (A → ℂ)) (is_subalgebra_orbit_image : Set A → Prop)

def Closed_1 (W : Set A) : Prop := ∃ T ⊆ 𝓕, W = {p ∈ X | ∀ f ∈ T, f p = 0}
def matrix_domain_condition (W : Set A) : Prop :=
  Closed_1 X 𝓕 W ∧ W.Nonempty ∧ ∀ Y Z, Closed_1 X 𝓕 Y → Closed_1 X 𝓕 Z → W ⊆ Y ∪ Z → W ⊆ Y ∨ W ⊆ Z
def exists_convex_interpolation_data (W : Set A) : Set ℕ :=
  {n | ∃ c : Fin (n + 1) → Set A, StrictMono c ∧ ∀ i, matrix_domain_condition X 𝓕 (c i) ∧ c i ⊆ W}
def dim (W : Set A) : ℕ := sSup (exists_convex_interpolation_data X 𝓕 W)
def local_derivation_defect (W : Set A) : ℤ := (sInf {n | ∃ S, is_subalgebra_orbit_image S ∧ W ⊆ S ∧ dim X 𝓕 S = n} : ℕ) - (dim X 𝓕 W : ℤ)
def domain_pair_condition (V W : Set A) : Prop := matrix_domain_condition X 𝓕 W ∧ W ⊆ V ∧
  ∀ W', matrix_domain_condition X 𝓕 W' → W ⊂ W' → W' ⊆ V → local_derivation_defect X 𝓕 is_subalgebra_orbit_image W < local_derivation_defect X 𝓕 is_subalgebra_orbit_image W'
def coordinate_triple_condition (S V W : Set A) : Prop :=
  ∃ T, is_subalgebra_orbit_image T ∧ T ⊆ S ∧ Maximal (fun Y => matrix_domain_condition X 𝓕 Y ∧ Y ⊆ V ∩ T) W ∧
    dim X 𝓕 V + dim X 𝓕 T < dim X 𝓕 W + dim X 𝓕 S
def witt_lift_matrix_differential_condition : Prop := ∀ V, matrix_domain_condition X 𝓕 V → {W | domain_pair_condition X 𝓕 is_subalgebra_orbit_image V W}.Finite
def matrix_differential_condition_5 : Prop :=
  ∀ S V, is_subalgebra_orbit_image S → matrix_domain_condition X 𝓕 V → V ⊆ S → ∃ 𝒬 : Set (Set A), 𝒬.Finite ∧
    (∀ Q ∈ 𝒬, coordinate_triple_condition X 𝓕 is_subalgebra_orbit_image S V Q) ∧ ∀ W, coordinate_triple_condition X 𝓕 is_subalgebra_orbit_image S V W → ∃ Q ∈ 𝒬, W ⊆ Q
def exists_bounded_galois_extension (R : A → A → Prop) (D : Set A) : Set A := {q | ∃ p ∈ D, R p q}
def SmallParameterValuation (R : A → A → Prop) (N : ℕ) : Prop :=
  ((∀ p ∈ X, matrix_domain_condition X 𝓕 (exists_bounded_galois_extension R {p})) ∧ (∀ W, Closed_1 X 𝓕 W → exists_bounded_galois_extension R W = W) ∧
    (∀ S, is_subalgebra_orbit_image S → matrix_domain_condition X 𝓕 S) ∧ IsGreatest (exists_convex_interpolation_data X 𝓕 X) N ∧
    ∀ W, matrix_domain_condition X 𝓕 W → ∃ S, IsLeast {S | is_subalgebra_orbit_image S ∧ W ⊆ S} S) ∧
  witt_lift_matrix_differential_condition X 𝓕 is_subalgebra_orbit_image ∧ matrix_differential_condition_5 X 𝓕 is_subalgebra_orbit_image
end

end differential_continuity_condition.OrthogonalCoordinateConditions
