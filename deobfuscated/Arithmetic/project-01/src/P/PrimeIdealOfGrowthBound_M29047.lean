import P.ValuationReductionOfLocalConditions_M44265
import P.GradedFractionGenerators_M34360

set_option autoImplicit false
namespace ProjectiveVarieties_1
open MvPolynomial w_arith w_arith.Hyperbolic_1

theorem prime_ideal_of_growth_bound : binary_growth_bound_condition → differential_measure_predicate → analytic_bound_condition := by
  intro local_orbit_comparison function_subring_on N P u y B k pr h_le_5781 integral_of_derivation_valuation_bounds transfer_invariant_valuation_predicate
  obtain ⟨K, _, _, π, valuation_specialization_of_integral_generator, fr⟩ := AnalyticFieldExtension.field P pr
  obtain ⟨n, ξ, h_loc_4320⟩ := AnalyticFieldExtension.exists_integer_basis_of_coeff_bound fr
  obtain ⟨x, x0, x1, deformed_anticommutator⟩ := AnalyticFieldExtension.lifted_constraint_subspace fr
  obtain ⟨t, Δ, Z, ⟨hd, ⟨Q, hQ, -, exists_monic_division_degree_bound⟩, -⟩, hS⟩ := local_orbit_comparison ℂ K (Option (Fin N)) n ξ (fun o => o.elim (π u)⁻¹ fun i => π (X i))
    ⟨⟨N, x, x0, x1, deformed_anticommutator⟩⟩ h_loc_4320
  choose S hS using hS
  have hd' : Δ = Z.scaled_ball_mean_le_integral := (hd.trans (map_id Δ)).symm
  have hQ' : Q = Z.eqn := (hQ.trans (Polynomial.ext fun i => (Polynomial.coeff_map _ i).trans (map_id _))).symm
  subst hd' hQ'
  obtain ⟨h, h1, h2, h3⟩ := AnalyticFieldExtension.exists_quartic_duplication_matrix fr (W := Z.homogeneous_system_of_integral_extension) (Ω := {x | (∀ f ∈ P, eval x f = 0) ∧ eval x u ≠ 0}) Z.monic ((map_ne_zero_iff _ h_loc_4320.1).2 Z.period_discriminant_ne_zero) exists_monic_division_degree_bound
    (fun z => h_le_5781 ((valuation_specialization_of_integral_generator u).1 z)) (fun i => hS (some i)) (hS none) (fun _ => Iff.rfl) (fun x a b => ⟨fun f m => a f ((valuation_specialization_of_integral_generator f).2 m), b⟩) integral_of_derivation_valuation_bounds
    fun x m => transfer_invariant_valuation_predicate x m.1 m.2
  obtain ⟨e, he⟩ := function_subring_on n Z
  obtain ⟨F, -, hF⟩ := he h (fun U σ s => h1 U σ s.2.1 s.2.2) h2
  obtain ⟨f, g, symmetric_shear_conjugation, H⟩ := h3 F e hF
  exact ⟨f, g, fun m => symmetric_shear_conjugation ((valuation_specialization_of_integral_generator g).2 m), fun z hz => H z fun f a => hz f ((valuation_specialization_of_integral_generator f).1 a)⟩

end ProjectiveVarieties_1
