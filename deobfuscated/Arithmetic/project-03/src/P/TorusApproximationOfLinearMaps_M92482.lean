module
public import P.ThetaCoordinateApply_M16806

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

open scoped ContDiff
open w_arith.AnalyticHypotheses

def residue_character_component (M : ℕ) : ℂ := exp (2 * Real.pi * I / (8 * M ^ 2))

def rational_polynomial_subalgebra (g M : ℕ) : Subalgebra ℚ (polynomial_index_space_1 g) :=
  sInf {S | algebraMap ℂ (polynomial_index_space_1 g) (residue_character_component M) ∈ S ∧ (∀ c, theta_constant M c ∈ S) ∧ (∀ E, rank_index_polynomial M E ∈ S) ∧
    ∀ F ∈ S, ∀ (f : Frame g M) (i : polynomial_grid g),
      combine_polynomial_indices (Function.update (fun s => theta_constant M (f s)) i F) ∈ S}

def rank_data_compatible {M : ℕ} (a b : Der_100 g M) : Prop :=
  ∀ j, (a.1 j : ℕ) % 2 = (b.1 j : ℕ) % 2 ∧ (a.2 j : ℕ) % 2 = (b.2 j : ℕ) % 2

structure SmoothDomainSurjection (g M : ℕ) where
  map : (polynomial_grid g → ℂ) → polynomial_grid g → ℂ
  contDiffOn : ContDiffOn ℂ ∞ map (complex_coordinate_domain g)
  mapsTo : Set.MapsTo map (complex_coordinate_domain g) (complex_coordinate_domain g)
  surjOn : Set.SurjOn map (complex_coordinate_domain g) (complex_coordinate_domain g)
  act : Matrix (Fin g) (Fin g) ℂ → Matrix (Fin g) (Fin g) ℂ
  factor : Matrix (Fin g) (Fin g) ℂ → ℂ
  matrix_symmetry : ∀ x : complex_coordinate_domain g, matrix_of_coordinates (map x) = act (matrix_of_coordinates x.1)
  map_none : ∀ x : complex_coordinate_domain g, map x none = x.1 none * factor (matrix_of_coordinates x.1)
  scalar_ne_zero_of_coord_ne_zero : ∀ τ, Siegel_1 τ → factor τ ≠ 0
  perm : Equiv.Perm (Der_100 g M)
  prod_equiv_1 : Equiv.Perm (Der_100 g 2)
  exponent : Der_100 g M → ℕ
  det_cases_1 : ℕ
  determinant_correction_eq : ℕ
  indexed_residue_compatibility : ∀ a s, characteristic_compatibility a s → characteristic_compatibility (perm a) (prod_equiv_1 s)
  coordinate_compatibility : ∀ a b, rank_data_compatible a b → rank_data_compatible (perm a) (perm b)
  theta_value_eq_phase_mul : ∀ τ, Siegel_1 τ → ∀ a,
    theta_value_at_level M τ a = residue_character_component M ^ exponent a * factor τ * theta_value_at_level M (act τ) (perm a)
  matrix_relation_of_row_factorization : ∀ τ, Siegel_1 τ → ∀ E : Fin g → Der_100 g M,
    theta_matrix_value M τ E = residue_character_component M ^ (determinant_correction_eq + ∑ i, exponent (E i)) * factor τ ^ (g + 2) *
      theta_matrix_value M (act τ) (perm ∘ E)
  pointwise_residue_condition : ∀ x : complex_coordinate_domain g, LinearMap.det (fderiv ℂ map x : (polynomial_grid g → ℂ) →ₗ[ℂ] polynomial_grid g → ℂ) =
    residue_character_component M ^ det_cases_1 * factor (matrix_of_coordinates x.1) ^ (2 * g + 3)

def SmoothDomainSurjection.torus_approximation_of_linear_maps {M : ℕ} (Γ : SmoothDomainSurjection g M) : polynomial_index_space_1 g →ₐ[ℂ] polynomial_index_space_1 g :=
  holomorphic_subalgebra.torus_approximation_of_linear_maps Γ.map Γ.contDiffOn Γ.mapsTo

def complex_matrix_bound_2 (g M : ℕ) (c : ℝ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ → ∃ Γ : SmoothDomainSurjection g M, period_matrix_bound_1 c (Γ.act τ)

def complex_matrix_condition : Prop :=
  ∀ g : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ M : ℕ, 0 < M → 4 ∣ M → complex_matrix_bound_2 g M c

end w_arith.AbelianHeights_1
