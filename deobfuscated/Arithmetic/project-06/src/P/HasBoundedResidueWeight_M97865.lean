import P.LastCoordinateIdentity_M25068

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 w_arith.AllDegreesForm_1
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations prime_measure_space_2 CommonMeasureFamily Core)

def has_bounded_residue_weight : Prop := even_theta_bound_1 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ι : ℕ ↪ ℕ) (N N' : Sig_100 W.M),
    N.up = S.blo_106 (recursive_weight_bound U) lam ι (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m)) → N.exi_145 = S.blo_106 (recursive_weight_bound U) lam ι (hyp (1 : fib_100 p m) 1) →
    N'.up = S.blo_106 (recursive_weight_bound U) lam ι (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p o)) → N'.exi_145 = S.blo_106 (recursive_weight_bound U) lam ι (hyp (1 : fib_100 p o) 0) →
    Mri_100.Pai_100 (fun b : Bool => if b then N.up else N'.up) (fun b => if b then N.exi_145 else N'.exi_145)

def residue_scale_condition : Prop := even_theta_bound_1 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ι : ℕ ↪ ℕ) (c : ℕ) (coordinate_coefficient_family : characteristic_locus → ZMod (p ^ (m + 1))) (N N' : Sig_100 W.M), c ≤ o →
    (fun ω => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1) (coordinate_coefficient_family ω)) = exists_valuation_comparison_family ι (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p o) →
    siegel_uniformization_1 (fun ω b => binary_residue_family coordinate_coefficient_family (exists_valuation_comparison_family ι (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m)) 0 b ω) →
    N.up = S.blo_106 (recursive_weight_bound U) lam ι (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m)) → N.exi_145 = S.blo_106 (recursive_weight_bound U) lam ι (hyp (1 : fib_100 p m) 1) →
    N'.up = S.blo_106 (recursive_weight_bound U) lam ι (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p o)) → N'.exi_145 = S.blo_106 (recursive_weight_bound U) lam ι (hyp (1 : fib_100 p o) 0) →
    Mri_100.weighted_witt_matrix_condition (N'.up ⊞₂ N.up) (N'.exi_145 ⊞₂ N.exi_145)
      (S.G (recursive_weight_bound U) (o + 1) (o + 1) (fun ω => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1) (coordinate_coefficient_family ω + (p : ZMod (p ^ (m + 1))) ^ c *
        exists_valuation_comparison_family ι (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m) ω)))

def has_residue_weight : Prop := even_theta_bound_1 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ι : ℕ ↪ ℕ) (c : ℕ) (coordinate_coefficient_family : characteristic_locus → ZMod (p ^ (m + 1))) (N' : Sig_100 W.M), c ≤ o →
    (fun ω => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1) (coordinate_coefficient_family ω)) = exists_valuation_comparison_family ι (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p o) →
    siegel_uniformization_1 (fun ω b => binary_residue_family coordinate_coefficient_family (exists_valuation_comparison_family ι (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m)) 0 b ω) →
    N'.up = S.blo_106 (recursive_weight_bound U) lam ι (map_aeval_eq_zero_of_ker_le (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p o)) → N'.exi_145 = S.blo_106 (recursive_weight_bound U) lam ι (hyp (1 : fib_100 p o) 0) →
    ∃ c' : ℝ, ∀ᶠ D in atTop, N'.local_approximation_bound p D c'
      (S.G (recursive_weight_bound U) (o + 1) (o + 1) (fun ω => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1) (coordinate_coefficient_family ω + (p : ZMod (p ^ (m + 1))) ^ c *
        exists_valuation_comparison_family ι (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m) ω)))

end w_arith.AllDegreesForm_1.ExactFibreBounds
