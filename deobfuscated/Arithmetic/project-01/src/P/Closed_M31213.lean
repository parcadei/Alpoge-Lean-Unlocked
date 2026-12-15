import Mathlib
import P.WittCoordinateLift_M04243

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix
open Matrix Complex SiegelGeometry
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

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

def eval_product_coeff_relation (t : ℂ) : ℂ := exp (2 * Real.pi * I * t)
variable {g n r : ℕ}

abbrev height_parameters_1 (g n : ℕ) := WittCoordinateLift g × (Fin g → ℂ) × (Fin n → ℂ)
def exists_etale_algebra_of_polynomials (g n : ℕ) : Set (height_parameters_1 g n) := {p | p.1 ∈ exi_130 g ∧ ∀ j, p.2.2 j ≠ 0}
def eve_101 (τ : WittCoordinateLift g) (v : Fin g ⊕ Fin g → ℝ) : Fin g → ℂ := fromCols (1 : WittCoordinateLift g) (-τ) *ᵥ fun i => (v i : ℂ)
def transform_period_vector (γ : upper_half_plane_relation g ℤ) (τ : WittCoordinateLift g) (z : Fin g → ℂ) : Fin g → ℂ := ((den γ τ)⁻¹)ᵀ *ᵥ z
def same_subgroup_orbit (Γ : Subgroup (GermExpressionBound g)) (p q : height_parameters_1 g n) : Prop :=
  ∃ γ ∈ Γ, ∃ l : Fin g ⊕ Fin g → ℤ,
    q = (arithmeticAction_1 γ.1 p.1, transform_period_vector γ.1 p.1 (p.2.1 + eve_101 p.1 fun i => (l i : ℝ)), p.2.2)

structure HolomorphicJacobiData (Γ : Subgroup (GermExpressionBound g)) (k m : ℕ) (f : WittCoordinateLift g → (Fin g → ℂ) → ℂ) : Prop where
  holo : DifferentiableOn ℂ (fun p : (Fin g → Fin g → ℂ) × (Fin g → ℂ) => f (Matrix.of p.1) p.2)
    {p | Matrix.of p.1 ∈ exi_130 g}
  inv : ∀ γ ∈ Γ, ∀ τ ∈ exi_130 g, ∀ z, f (arithmeticAction_1 γ.1 τ) (transform_period_vector γ.1 τ z) = (den γ.1 τ).det ^ k *
    eval_product_coeff_relation (m * (z ⬝ᵥ ((den γ.1 τ)⁻¹ * (γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₂₁) *ᵥ z)) * f τ z
  exists_monic_annihilator_of_commute : ∀ τ ∈ exi_130 g, ∀ z, ∀ a b : Fin g → ℤ,
    f τ (z + τ *ᵥ (fun i => (a i : ℂ)) + fun i => (b i : ℂ)) =
      eval_product_coeff_relation (-(m * ((fun i => (a i : ℂ)) ⬝ᵥ (τ *ᵥ (fun i => (a i : ℂ)) + (2 : ℂ) • z)))) * f τ z
  bdd : ∀ (γ : GermExpressionBound g) (c : ℝ), 0 < c → ∃ C : ℝ, ∀ τ ∈ exi_130 g,
    (τ.map im - c • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef → ∀ z : Fin g → ℂ,
      ‖f (arithmeticAction_1 γ.1 τ) z‖ ≤ C * ‖(den γ.1 τ).det‖ ^ k * Real.exp (2 * Real.pi * m *
        ((fun i => (z i).im) ⬝ᵥ ((arithmeticAction_1 γ.1 τ).map im)⁻¹ *ᵥ fun i => (z i).im))

def bounded_germ_family (Γ : Subgroup (GermExpressionBound g)) (n : ℕ) : Set (height_parameters_1 g n → ℂ) :=
  {F | ∃ (k m : ℕ) (s : Finset (Fin n → ℕ)) (f : (Fin n → ℕ) → WittCoordinateLift g → (Fin g → ℂ) → ℂ),
    (∀ α ∈ s, HolomorphicJacobiData Γ k m (f α)) ∧ F = fun p => ∑ α ∈ s, f α p.1 p.2.1 * ∏ j, p.2.2 j ^ α j}

def rational_span (K : Type) [Field K] {ι : Type} (B : Set (ι → ℚ)) : Submodule K (ι → K) :=
  Submodule.span K ((fun b i => (b i : K)) '' B)

def height_orbit_condition (Γ : Subgroup (GermExpressionBound g)) (S : Set (height_parameters_1 g n)) : Prop :=
  ∃ (𝔥 : LieSubalgebra ℚ (upper_half_plane_relation g ℚ)) (B : Submodule ℚ (Fin g ⊕ Fin g → ℚ)) (v₀ : Fin g ⊕ Fin g → ℚ)
    (L : Submodule ℚ (Fin n → ℚ)) (w₀ : Fin n → ℚ), (exists_uniform_specialization_bounds 𝔥).Nonempty ∧ (∀ a ∈ 𝔥, ∀ b ∈ B, a *ᵥ b ∈ B) ∧
      S = exists_bounded_galois_extension (same_subgroup_orbit Γ) {p | p.1 ∈ exists_uniform_specialization_bounds 𝔥 ∧
        (∃ v ∈ rational_span ℝ (B : Set (Fin g ⊕ Fin g → ℚ)), p.2.1 = eve_101 p.1 fun i => (v₀ i : ℝ) + v i) ∧
        ∃ w ∈ rational_span ℂ (L : Set (Fin n → ℚ)), p.2.2 = fun j => eval_product_coeff_relation ((w₀ j : ℂ) + w j)}

def small_parameter_valuation_of_matrix_subgroup : Prop :=
  ∀ (g n : ℕ) (Γ : Subgroup (GermExpressionBound g)), matrix_subgroup_condition Γ →
    SmallParameterValuation (exists_etale_algebra_of_polynomials g n) (bounded_germ_family Γ n) (height_orbit_condition Γ) (same_subgroup_orbit Γ) (g * (g + 1) / 2 + g + n)

def theta_coordinate_value_pow_four_transform (g r : ℕ) : Set (WittCoordinateLift (g + r)) :=
  {T | T.IsSymm ∧ T.submatrix (Fin.castAdd r) (Fin.castAdd r) ∈ exi_130 g}
def low (R : Type) [Zero R] [One R] (g : ℕ) (j : Fin r) : Fin (g + r) ⊕ Fin (g + r) → R :=
  Pi.single (.inl (Fin.natAdd g j)) 1
def laurent_series_compatible (γ : GermExpressionBound (g + r)) : Prop := ∀ j, γ.1 *ᵥ low ℤ g j = low ℤ g j
def idempotent_glue_mul (g : ℕ) (S : WittCoordinateLift r) : WittCoordinateLift (g + r) := reindex finSumFinEquiv finSumFinEquiv (fromBlocks 0 0 0 S)

structure HolomorphicJacobiConditions (Γ : Subgroup (GermExpressionBound (g + r))) (k : ℕ) (μ : Matrix (Fin r) (Fin r) ℚ)
    (f : WittCoordinateLift (g + r) → ℂ) : Prop where
  holo : DifferentiableOn ℂ (fun T : Fin (g + r) → Fin (g + r) → ℂ => f (Matrix.of T))
    {T | Matrix.of T ∈ theta_coordinate_value_pow_four_transform g r}
  inv : ∀ γ ∈ Γ, ∀ T ∈ theta_coordinate_value_pow_four_transform g r, f (arithmeticAction_1 γ.1 T) = (den γ.1 T).det ^ k * f T
  index : ∀ T ∈ theta_coordinate_value_pow_four_transform g r, ∀ S : WittCoordinateLift r, S.IsSymm →
    f (T + idempotent_glue_mul g S) = eval_product_coeff_relation (μ.map (Rat.cast : ℚ → ℂ) * S).trace * f T
  bdd : ∀ γ : GermExpressionBound (g + r), laurent_series_compatible γ → ∀ c : ℝ, 0 < c → ∃ C : ℝ, ∀ T ∈ theta_coordinate_value_pow_four_transform g r,
    (T.map im - c • (1 : Matrix (Fin (g + r)) (Fin (g + r)) ℝ)).PosSemidef →
      ‖f (arithmeticAction_1 γ.1 T)‖ ≤ C * ‖(den γ.1 T).det‖ ^ k

def mixed_shimura_forms_eq (Γ : Subgroup (GermExpressionBound (g + r))) : Set (WittCoordinateLift (g + r) → ℂ) :=
  {F | ∃ (k : ℕ) (s : Finset (Matrix (Fin r) (Fin r) ℚ)) (f : Matrix (Fin r) (Fin r) ℚ → WittCoordinateLift (g + r) → ℂ),
    (∀ μ ∈ s, HolomorphicJacobiConditions Γ k μ (f μ)) ∧ F = ∑ μ ∈ s, f μ}

def period_relation_condition (T : WittCoordinateLift (g + r)) (J : upper_half_plane_relation (g + r) ℂ) : Prop :=
  J * fromRows T (1 : WittCoordinateLift (g + r)) = I • fromRows T (1 : WittCoordinateLift (g + r)) ∧
  (∀ i : Fin g, J *ᵥ star (fun a => fromRows T (1 : WittCoordinateLift (g + r)) a (Fin.castAdd r i)) =
    -I • star (fun a => fromRows T (1 : WittCoordinateLift (g + r)) a (Fin.castAdd r i))) ∧
  ∀ j, J *ᵥ low ℂ g j = -I • low ℂ g j

def witt_coordinate_locus (𝔥 : LieSubalgebra ℚ (upper_half_plane_relation (g + r) ℚ)) : Set (WittCoordinateLift (g + r)) :=
  {T ∈ theta_coordinate_value_pow_four_transform g r | ∃ J ∈ Submodule.span ℂ ((fun A : upper_half_plane_relation (g + r) ℚ => A.map (Rat.cast : ℚ → ℂ)) ''
    (𝔥 : Set (upper_half_plane_relation (g + r) ℚ))), period_relation_condition T J}

def witt_lift_equivalence (Γ : Subgroup (GermExpressionBound (g + r))) (T T' : WittCoordinateLift (g + r)) : Prop := ∃ γ ∈ Γ, T' = arithmeticAction_1 γ.1 T
def witt_orbit_condition_1 (Γ : Subgroup (GermExpressionBound (g + r))) (S : Set (WittCoordinateLift (g + r))) : Prop :=
  ∃ 𝔥, (witt_coordinate_locus 𝔥).Nonempty ∧ S = exists_bounded_galois_extension (witt_lift_equivalence Γ) (witt_coordinate_locus 𝔥)
def germ_subgroup_condition (Γ : Subgroup (GermExpressionBound (g + r))) : Prop :=
  (∀ γ ∈ Γ, laurent_series_compatible γ) ∧ ∃ N : ℕ, 0 < N ∧ ∀ γ : GermExpressionBound (g + r), laurent_series_compatible γ → (∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j) → γ ∈ Γ

def small_parameter_valuation_of_germ_subgroup : Prop :=
  ∀ (g r : ℕ) (Γ : Subgroup (GermExpressionBound (g + r))), germ_subgroup_condition Γ →
    SmallParameterValuation (theta_coordinate_value_pow_four_transform g r) (mixed_shimura_forms_eq Γ) (witt_orbit_condition_1 Γ) (witt_lift_equivalence Γ) ((g + r) * (g + r + 1) / 2)

end is_admissible_matrix
