import P.FieldRangeLeOfRatiosGenerate_M97992
import P.ExistsMonicDivisionDegreeBound_M25418

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.extended_lie_algebra.spanning_family_vanishing_criterion
open finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators.PadicComplexRealization MvPolynomial finite_scale_index.dist_le_of_observable_family_close.T
variable {T : CompatibleLevelOperators} {m : T.PadicComplexRealization} {V : ValuationSubring ℂ} {A : Subgroup T.G} {ι : Type} {F : T.X → ℂ} {j p : ℕ}
open PolynomialMethods.K in
theorem valuation_bound_of_graded_generators_1 {ℱ : ℕ → ℕ} (pol_113 : PolynomialMethods.GradedFractionGenerators ℱ) : PolynomialMethods.M.padic_subfield_certificate_induction ℱ := fun T m R h p hp lt V v k z => by
  obtain ⟨x, n⟩ := not_forall.1 (mt (fun e : ∀ x, T.ev x (m.z k) = 0 => (eq_of_agree_on_eigenvectors fun x => (e x).trans (map_zero (T.ev x)).symm : m.z k = 0)) z)
  have b := h.1
  have : ScaleDominates (coordinate_row_pairing b) (Fintype.card m.κ) 0 := ⟨h.2.1⟩
  have := (HasBoundedRelationComplexity.reindex_bounded_family (s := coordinate_row_pairing b) h.2.2.2.2.2).comp
  have c : PolynomialMethods.smooth_transition_chain_rule ℂ (m.κ → ℂ) ≤ R := by simpa [PolynomialMethods.smooth_transition_chain_rule, PolynomialMethods.WeightedAutomorphyFactor.ι] using h.2.1
  have u : ∀ j, PolynomialMethods.smooth_transition_chain_rule ℂ Unit ≤ j := fun j => by simp [PolynomialMethods.smooth_transition_chain_rule, PolynomialMethods.WeightedAutomorphyFactor.ι]
  obtain ⟨_, ⟨⟨y, rfl⟩, n⟩, r⟩ := (box_parametrization_principle.polynomial_methods_valuation_extension_principle Unit _ _ (PolynomialMethods.NumberFieldPolynomials_5.exi_138 (j := 5) b) (u _) (PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound c)
    (fun _ q => q.2 ∈ Set.range (PolynomialMethods.M.smul_mixed_monomial_inl m) ∧ q.2 k ≠ 0) (quotient_mem_of_not_exceptional (coordinate_row_pairing b) 5) () () _ ⟨⟨x, rfl⟩, n⟩).1
  rw [PolynomialMethods.NumberFieldPolynomials_5.iterate_bound_add] at r
  have xs := box_parametrization_principle.weighted_vanishing_transfer.1 Unit _ _ (PolynomialMethods.NumberFieldPolynomials_5.exi_138 b) (u _) (PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound c) () _ (·.elim) r
  rw [PolynomialMethods.NumberFieldPolynomials_5.iterate_bound_add] at xs
  replace xs : PolynomialMethods.M.sequence_index_bound m (ℱ R) y := PolynomialMethods.M.weight_condition_mono xs pol_113.image_mem_of_dual_frames
  exact ⟨y, xs.field_range_le_of_ratios_generate p hp lt V v, PolynomialMethods.M.valuation_eq_one_of_dependent (xs.exists_bounded_projective_scaling k) n p hp lt V v⟩
end finite_scale_index.extended_lie_algebra.spanning_family_vanishing_criterion
