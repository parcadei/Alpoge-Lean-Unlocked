import P.LastCoordinateIdentity_M25068

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 w_arith.AllDegreesForm_1
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations prime_measure_space_2 CommonMeasureFamily Core)

def modular_subset_condition : Prop := even_theta_bound_1 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ξ : local_measure_index W (m + 1)) (coordinate_values : local_measure_index W (o + 1)) (ι : ℕ ↪ ℕ)
    (coordinate_coefficient_family : characteristic_locus → ZMod (p ^ (m + 1))), local_index_and_sum_pullback S U lam m ξ → local_index_and_sum_pullback S U lam o coordinate_values →
    (fun ω => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1) (coordinate_coefficient_family ω)) = exists_valuation_comparison_family ι (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p o) →
    (∃ I : Finset prime_measure_index, signed_matrix_term p m ι 1 ∉ I ∧ DependsOn coordinate_coefficient_family (I : Set prime_measure_index)) →
    siegel_uniformization_1 (fun ω b => binary_residue_family coordinate_coefficient_family (exists_valuation_comparison_family ι (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m)) 0 b ω) →
    (∃ N : Sig_100 W.M, level_set_compatibility (S.exists_simultaneous_valuation_witness (recursive_weight_bound U) (m + 1)) ξ (binary_residue_family coordinate_coefficient_family (exists_valuation_comparison_family ι (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m)) 0) true N ∧
      N.up = S.blo_106 (recursive_weight_bound U) lam ι (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m)) ∧ N.exi_145 = S.blo_106 (recursive_weight_bound U) lam ι (hyp (1 : fib_100 p m) 1)) ∧
    ∃ N' : Sig_100 W.M, level_set_compatibility (S.exists_simultaneous_valuation_witness (recursive_weight_bound U) (o + 1)) coordinate_values
        (fun b ω => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1) (binary_residue_family coordinate_coefficient_family (exists_valuation_comparison_family ι (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m)) 0 b ω)) false N' ∧
      N'.up = S.blo_106 (recursive_weight_bound U) lam ι (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p o)) ∧ N'.exi_145 = S.blo_106 (recursive_weight_bound U) lam ι (hyp (1 : fib_100 p o) 0)

def modular_truncation_step : Prop := prime_power_residue_action_compatibility → block_witt_lift_support_condition → modular_subset_condition

def modular_cardinality_condition : Prop := even_theta_bound_1 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ) (ho : o < m + 1) (ξ : local_measure_index W (m + 1)) (coordinate_values : local_measure_index W (o + 1)) (ι : ℕ ↪ ℕ)
    (coordinate_coefficient_family : characteristic_locus → ZMod (p ^ (m + 1))) (c : ℕ) (t : padic_matrix_set_transform p), local_index_and_sum_pullback S U lam m ξ → local_index_and_sum_pullback S U lam o coordinate_values →
    (fun ω => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1) (coordinate_coefficient_family ω)) = exists_valuation_comparison_family ι (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p o) →
    (∃ I : Finset prime_measure_index, signed_matrix_term p m ι 1 ∉ I ∧ DependsOn coordinate_coefficient_family (I : Set prime_measure_index)) →
    siegel_uniformization_1 (fun ω b => binary_residue_family coordinate_coefficient_family (exists_valuation_comparison_family ι (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m)) 0 b ω) →
    coordinate_values (fun b ω => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1) (binary_residue_family coordinate_coefficient_family (exists_valuation_comparison_family ι (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m)) 0 b ω))
             (residue_basis_matrix ((p : witt_vector_ring p) ^ c * WittVector.teichmuller p t)) (Pi.single ((), Fin.last o) 1) =
      ξ (binary_residue_family coordinate_coefficient_family (exists_valuation_comparison_family ι (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m)) 0) (residue_basis_matrix ((p : witt_vector_ring p) ^ c * WittVector.teichmuller p t))
        (Pi.single ((), ⟨o, ho⟩) 1)

def modular_family_condition_1 : Prop := prime_measure_square_corner_bounds → last_coordinate_identity → modular_subset_condition → even_theta_residue_shift_bound → modular_cardinality_condition

def modular_parameter_reduction : Prop := modular_cardinality_condition → even_theta_bound_1 fun S U lam m => witt_test_condition S U lam m IndependentDerivationEstimates

end w_arith.AllDegreesForm_1.ExactFibreBounds
