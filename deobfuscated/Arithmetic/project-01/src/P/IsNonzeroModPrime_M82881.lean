import P.ResidueBasisMatrix_M08135

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 w_arith.AllDegreesForm_1
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations prime_measure_space_2 CommonMeasureFamily Core)

def is_nonzero_mod_prime : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : prime_measure_space_2 p) (n : ℕ) (ζ : IndependentSum W n) (ξ : local_measure_index W n) (κ : ℝ)
    (Z X : characteristic_locus → ZMod (p ^ n)) (L : ZMod (p ^ n) → Sig_100 W.M), SumPullbackCompatibility ζ ξ κ → SumUniformizationConditions ζ ξ →
    siegel_uniformization_1 (fun ω b => binary_residue_family Z X 0 b ω) → (∀ z, level_set_compatibility ζ ξ (binary_residue_family Z X z) false (L z)) →
    signed_level_realization_condition_2 ξ (binary_residue_family Z X 0) L

def is_unit_mod_prime : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : prime_measure_space_2 p) (n : ℕ) (ζ : IndependentSum W n) (ξ : local_measure_index W n)
    (V : Bool → characteristic_locus → ZMod (p ^ n)) (L : ZMod (p ^ n) → Sig_100 W.M), p ≠ 2 → SumUniformizationConditions ζ ξ →
    siegel_uniformization_1 (fun ω b => V b ω) → signed_level_realization_condition_2 ξ V L → signed_level_realization_condition_1 ξ V L

def is_square_mod_prime : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : prime_measure_space_2 p) (m : ℕ) (ζ : IndependentSum W (m + 1)) (ξ : local_measure_index W (m + 1))
    (V : Bool → characteristic_locus → ZMod (p ^ (m + 1))) (L : ZMod (p ^ (m + 1)) → Sig_100 W.M), SumUniformizationConditions ζ ξ →
    siegel_uniformization_1 (fun ω b => V b ω) → signed_level_realization_condition_1 ξ V L → ∀ (z y : witt_vector_ring p) (a : Unit × Fin (m + 1) → ℝ≥0),
      ∃ c : ℝ, ∀ᶠ D in atTop, ∀ x : witt_vector_ring p, (WittVector.frobenius)^[D + m] x = z →
        SquareCornerBounds (unit_action_hom (lie_weight_condition_of_integral_eigenvalues L D x) • ξ V (residue_basis_matrix y) a) (ξ V (residue_basis_matrix (y + z)) a) (c / (p : ℝ) ^ D)

def modular_prime_condition_2 : Prop := even_theta_bound_1 fun {p} _ _ {W} _ S U lam o =>
  ∀ (ξ : local_measure_index W (o + 1)) (ι : ℕ ↪ ℕ) (Ω : Fin_101.{0} (padic_matrix_set_transform p)) (X : EquivariantPrimeFamily o Ω (pri_101 p (recursive_weight_bound U) (recursive_weight_bound U)))
    (φ : Ω.toint_102.Hom W.M.toint_102) (hφ : Fin_101.is_measure_preserving φ), local_index_and_sum_pullback S U lam o ξ →
    (∀ N, weighted_bound_condition N → Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) (X.ζ N) = S.blo_106 (recursive_weight_bound U) lam ι N) →
    siegel_uniformization_1 (fun ω b => binary_residue_family (exists_valuation_comparison_family ι (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p o)) (exists_valuation_comparison_family ι (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p o)) 0 b ω) ∧
    ∀ z, level_set_compatibility (S.exists_simultaneous_valuation_witness (recursive_weight_bound U) (o + 1)) ξ (binary_residue_family (exists_valuation_comparison_family ι (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p o)) (exists_valuation_comparison_family ι (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p o)) z) false
      ((X.energy_gap_le_perturbed_norm_sq z).map hφ)

def prime_residue_bound_2 : Prop := even_theta_bound_1 fun {p} _ _ {W} _ S U lam o =>
  ∀ (ξ : local_measure_index W (o + 1)) (ι : ℕ ↪ ℕ) (Ω : Fin_101.{0} (padic_matrix_set_transform p)) (X : EquivariantPrimeFamily o Ω (pri_101 p (recursive_weight_bound U) (recursive_weight_bound U)))
    (φ : Ω.toint_102.Hom W.M.toint_102) (hφ : Fin_101.is_measure_preserving φ), local_index_and_sum_pullback S U lam o ξ →
    (∀ N, weighted_bound_condition N → Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) (X.ζ N) = S.blo_106 (recursive_weight_bound U) lam ι N) →
    ((X.energy_gap_le_perturbed_norm_sq 0).map hφ).up =
      ξ (binary_residue_family (exists_valuation_comparison_family ι (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p o)) (exists_valuation_comparison_family ι (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p o)) 0) (residue_basis_matrix 0) (Pi.single ((), Fin.last o) 1)

def modular_prime_hypothesis : Prop := even_theta_bound_1 fun {p} _ _ _ _ S U lam m =>
  (∀ o, ∃ coordinate_values, local_index_and_sum_pullback S U lam o coordinate_values) → (witt_test_condition S U lam m fun _ => True) → theta_measure_condition_1 S U lam →
    ∀ ξ, local_index_and_sum_pullback S U lam m ξ → independent_sum_matrix_condition (S.exists_simultaneous_valuation_witness (recursive_weight_bound U) (m + 1)) ξ (pri_101 p (recursive_weight_bound U) (recursive_weight_bound U))

end w_arith.AllDegreesForm_1.ExactFibreBounds
