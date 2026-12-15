import P.RadicalModuleHypotheses_M20782
import P.FinrankAdjoinLeCardOfGaloisLabels_M86415

set_option autoImplicit false
open MvPolynomial
namespace ProjectiveVarieties_1
open coordinate_norm_bound_1 in
theorem matrix_submodule_condition_22 : matrix_polynomial_derivation_sum_rule := by
  intro s N d A _ G h
  have t : ∀ β, exists_ratio_generators d (analytic_germ_comparison_1 G) β = _ := fun β => sum_vanishes_iff_on_uniqueness_sets G β.1
  refine ⟨fun γ m => ?_, prod_linear_combinations_eq_det_smul G, fun β => ?_, fun γ r => ?_, fun α => ⟨bounded_doubled_coordinates α, (smooth_transition_chain_rule G _).trans (congrArg Matrix.det (Matrix.ext fun j l => ?_))⟩, polynomial_expression_bound_map_of_monomials G, fun _ _ => exists_map_of_cone_preserving G, ac G,
    fun _ _ _ D => bounded_polynomial_projection G D⟩
  · have e := finrank_adjoin_le_card_of_galois_labels G h (((smooth_transition_chain_rule G γ).symm.trans_ne (mem_support_iff.1 m)))
    refine Finset.mem_filter.2 ⟨Finset.mem_finsuppAntidiag.2 ⟨?_, Finset.subset_univ _⟩, e⟩
    rw [Fintype.sum_prod_type]
    simp [e]
  · rw [t]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [show (analytic_germ_comparison_1 G).coeff γ = _ from smooth_transition_chain_rule G γ]
    by_cases z : (smooth_mollifier_commutator_deriv_bound G γ).det = 0
    · rw [z, zero_smul]
      exact zero_mem _
    · rw [exists_spanning_families_of_power_bound]
      refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨bounded_doubled_coordinates fun i => γ.curry (l.succAbove i),
        Finset.mem_finsuppAntidiag.2 ⟨?_, Finset.subset_univ _⟩⟩, t _⟩)
      have e : ∀ i, ∑ x, (bounded_doubled_coordinates fun i => γ.curry (l.succAbove i)) (i, x) = d := fun i =>
        (Finset.sum_congr rfl fun x _ => DFunLike.congr_fun (curry_doubled_coordinates (fun i => γ.curry (l.succAbove i)) i) x).trans (finrank_adjoin_le_card_of_galois_labels G h z _)
      rw [Fintype.sum_prod_type]
      simp [e]
  · rw [smooth_mollifier_commutator_deriv_bound, Matrix.of_apply, curry_doubled_coordinates, Matrix.of_apply]
end ProjectiveVarieties_1
