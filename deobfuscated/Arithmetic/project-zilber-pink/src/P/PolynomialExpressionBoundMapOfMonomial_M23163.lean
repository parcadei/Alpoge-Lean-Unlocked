module

public import P.NumberFieldCoordinateConditions_M37555

public import P.ExistsInvariantSubspace_M12905

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (projective_cases)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis

open MetricCone Had_100

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p}

def observable_family_value (W : prime_measure_space_2 p) (n : ℕ) {σ : Type} [Fintype σ] (E : σ → characteristic_locus → ZMod (p ^ n)) : W.M.F :=
  prime_power_fiber_scaling_finset_sum Finset.univ fun α => invariant_form_matrix W n (E α)

def polynomial_expression_bound_map_of_monomials {R σ : Type} [CommRing R] [Fintype σ] (a : σ → R) (E : σ → characteristic_locus → R) : characteristic_locus → R :=
  fun ω => ∑ α, a α * E α ω

def linear_combination_digit {n : ℕ} {σ : Type} [Fintype σ] (i : ℕ) (a : σ → ZMod (p ^ n))
    (E : σ → characteristic_locus → ZMod (p ^ n)) : characteristic_locus → ZMod p :=
  polynomial_expression_bound_map_of_monomials (fun α => admissible_ray_of_local_bounds p 0 (a α)) fun α => admissible_ray_of_local_bounds p i ∘ E α

def scaled_pair_sum {n : ℕ} (q y : ReductionCompatible W n) (E₁ E₂ : characteristic_locus → ZMod (p ^ n)) (s : OnePoint (ZMod p)) : W.M.F :=
  q (projective_linear_combination E₁ E₂ s) ⊞₂ y (projective_cases E₁ E₂ s)

def residue_pair_measure (D : CommonMeasureFamily W) (η l : ℝ) (j : ℕ) (E₁ E₂ : characteristic_locus → ZMod (p ^ (j + 1))) : W.M.F :=
  (witt_lift_comparison D η l j).up (j + 1) E₁ ⊞₂ (witt_lift_comparison D η l j).up (j + 1) E₂

def projective_average_term (D : CommonMeasureFamily W) (η l : ℝ) (j : ℕ) (γ : ℝ → ℝ≥0) (C : Finset (OnePoint (ZMod p)))
    (E₁ E₂ : characteristic_locus → ZMod (p ^ (j + 1))) (s : OnePoint (ZMod p)) : W.M.F :=
  real_place_factor p C (fun v => D.indicator_transform_at_six (γ * (1 - window_indicator η l)) (projective_linear_combination (admissible_ray_of_local_bounds p 0 ∘ E₁) (admissible_ray_of_local_bounds p 0 ∘ E₂) v)) s ⊞₂
    real_place_factor p C (fun v => D.indicator_transform_at_six (γ * window_indicator η l) (projective_linear_combination (admissible_ray_of_local_bounds p j ∘ E₁) (admissible_ray_of_local_bounds p j ∘ E₂) v)) s

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
