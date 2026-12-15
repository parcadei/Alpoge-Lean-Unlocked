import P.WeightedIrreducibilityBounds_M55354
import P.ExistsNormalizedGenericPoint_M69033

set_option autoImplicit false
noncomputable section
namespace UniformPoints_1.ValuedPolynomial_4
open MvPolynomial Set
open ValuedFieldExtensions_6 (eval_eq_zero_of_mapped_theta_vanishing)

theorem exists_section_derivative_matrix : UniformPoints_1.polynomial_boundedness := by
  intro k K _ _ _ _ _ σ _ _ z D exists_valuation_comparison_family ι _ ξ top _ tg O o m
  classical
  obtain ⟨q, hq⟩ := exi_109 o m
  have hI : ∀ F ∈ eval_eq_zero_of_mapped_theta_vanishing k ξ, aeval ξ F = 0 := fun F h => h
  obtain ⟨J, blo_104⟩ := tg q fun F h => hq F (by rw [hI F h, map_zero]; exact zero_lt_one)
  choose F hF upper_half_plane_twist using exists_dual_coordinate_expansion (eval_eq_zero_of_mapped_theta_vanishing k ξ) q (range J) fun w h s => blo_104 w h (_root_.funext fun a => s _ ⟨a, rfl⟩)
  obtain ⟨d, hd⟩ : ∃ d : MvPolynomial ι k, d = (Matrix.of fun i l : {i // i ∉ range J} => pderiv l.1 (F i)).det := ⟨_, rfl⟩
  have d1 : aeval q d = 1 := by
    rw [hd, AlgHom.map_det, ← Matrix.det_one (n := {i // i ∉ range J})]
    refine congrArg Matrix.det (Matrix.ext fun i l => (upper_half_plane_twist i l).trans ?_)
    rw [Matrix.one_apply]
  have v1 : O.valuation (aeval ξ d) = 1 := le_antisymm ((O.valuation_le_one_iff _).2 (pm o m d))
    (not_lt.1 fun h => one_ne_zero (d1.symm.trans (hq d h)))
  have prime_condition_of_exponent_one : ∀ i ∉ range J, ∃ G ∈ eval_eq_zero_of_mapped_theta_vanishing k ξ, aeval ξ (pderiv i G) = aeval ξ d ∧ ∀ l ∉ range J, l ≠ i → aeval ξ (pderiv l G) = 0 := fun i n => by
    obtain ⟨G, mG, e⟩ := exists_bounded_coeffs_of_mem_span (eval_eq_zero_of_mapped_theta_vanishing k ξ) hI (fun l : {i // i ∉ range J} => l.1) F hF ⟨i, n⟩
    exact ⟨G, mG, (e ⟨i, n⟩).trans ((if_pos rfl).trans (congrArg _ hd.symm)), fun l n' ne =>
      (e ⟨l, n'⟩).trans (if_neg fun r => ne (congrArg Subtype.val r).symm)⟩
  refine ⟨J, aeval ξ d, ⟨?_, prime_condition_of_exponent_one⟩, v1, UniformBounds_1.ValuedPolynomialExtensions_1.IteratedIdealBounds.transcendence_basis_of_jacobian_ne_zero exists_valuation_comparison_family.2 (derivation_criterion_of_generators exists_valuation_comparison_family.3 top fun δ h i => ?_)⟩
  · rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨d, rfl⟩
  have hr : ∀ l ∈ range J, δ (ξ l) = 0 := by
    rintro _ ⟨a, rfl⟩
    exact h a
  by_cases r : i ∈ range J
  · exact hr i r
  obtain ⟨G, mG, e, e'⟩ := prime_condition_of_exponent_one i r
  refine con_101 δ (hI G mG) i (e.trans_ne fun z => ?_) fun l ne => (em (l ∈ range J)).symm.imp (fun n => e' l n ne) (hr l)
  rw [z, map_zero] at v1
  exact zero_ne_one v1

end UniformPoints_1.ValuedPolynomial_4
