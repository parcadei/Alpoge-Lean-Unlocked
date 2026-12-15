import P.LieEquationLinearCombination_M45556

noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds
open w_arith.AllDegreesForm_1 Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101
open Ari_102.PrimeLocalAnalysis (weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations)

theorem prime_power_criterion : prime_power_condition_4 := by
  intro p _ _ m A _ _ Z int_109
  have names : PrimeLocalAnalysis.siegel_uniformization_1 fun ω k =>
      exists_valuation_comparison_family (Function.Embedding.refl ℕ) (lie_preservation_equations (split_two_indices A k) : weighted_polynomial_submodule_of_lattice_pairs p m) ω :=
    PrimeLocalAnalysis.ResidueLinearAlgebra.siegel_uniformization_torsion_orbit_sum (Function.Embedding.refl ℕ) (1 : fib_100 p m) (split_two_indices A)
  obtain ⟨g, hg⟩ := PrimeLocalAnalysis.conj' names.1 int_109.1 (PrimeLocalAnalysis.FiniteMeasureModels.uniformizations_equivalent names int_109)
  have ex : ∃ g : configuration_permutation_subgroup, ∀ k, prime_power_lift_condition_reindex g (exists_valuation_comparison_family (Function.Embedding.refl ℕ) (lie_preservation_equations (split_two_indices A k) : weighted_polynomial_submodule_of_lattice_pairs p m)) = Z k :=
    ⟨g, fun k => funext fun ω => congrFun (congrFun hg ω) k⟩
  intro k
  unfold equivariant_action_of_compatibility
  simp only [ex, ↓reduceDIte]
  exact ex.choose_spec k

end w_arith.AllDegreesForm_1.ExactFibreBounds
