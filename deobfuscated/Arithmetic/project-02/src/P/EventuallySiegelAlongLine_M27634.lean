import P.FrequentlyLineMeetsOpen_M25215
import P.VanishingOnTranscendentalLine_M51574

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

namespace SubmoduleVolume

theorem eventually_siegel_along_line (sl : valued_field_extension_condition_3) (n : ℕ) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X (n + 1))
    (hU : U.radial_contraction_condition) : ∀ᶠ L in exists_finite_coordinates_of_rel_prime n,
    (U.exists_branched_fibers_and_pullback L).radial_contraction_condition ∧ (U.exists_branched_fibers_and_pullback L).finrank_adjoin_le_card_of_galois_labels = U.finrank_adjoin_le_card_of_galois_labels ∧ (∀ f, U.DifferentiablePointGerm f → (U.exists_branched_fibers_and_pullback L).DifferentiablePointGerm f) ∧
    (∀ f, U.is_differentiable_function f → (U.exists_branched_fibers_and_pullback L).is_differentiable_function f) ∧ (∀ B, U.SeparatedBasisData B → (U.exists_branched_fibers_and_pullback L).SeparatedBasisData B) ∧
    (∀ φ, U.IsMeromorphicUnitAtCusp φ → (U.exists_branched_fibers_and_pullback L).IsMeromorphicUnitAtCusp φ) ∧ (U.exists_branched_fibers_and_pullback L).Le U.α (U.exists_branched_fibers_and_pullback L).α ∧ (U.exists_branched_fibers_and_pullback L).Le (U.exists_branched_fibers_and_pullback L).α U.α := by
  induction n with
  | zero =>
    have h0 : U.Le U.α U.α := ⟨0, fun _ _ => (add_zero _).ge⟩
    simp only [exists_finite_coordinates_of_rel_prime, eventually_pure, pullback_identity_flag]
    exact ⟨hU, trivial, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, h0, h0⟩
  | succ n ih =>
    obtain ⟨hae, hs⟩ := sl (n + 1) X U hU
    simp only [exists_finite_coordinates_of_rel_prime, eventually_bind, eventually_map]
    filter_upwards [hae] with a ha
    obtain ⟨s1, s2, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos, det_102, ⟨C, dominates_ackermann_of_graded_generators⟩, ⟨C', inv_seven_mem_valuation_subring⟩⟩ := hs a ha
    filter_upwards [ih (U.slice a) s1] with L ⟨l1, exists_square_decomposition_of_quartic, exi_119, exists_affine_fourth_power_repr, count_le_succ_height_mul_pi, _, ⟨D, height_succ_le_pow_two⟩, ⟨D', base_le_threshold⟩⟩
    rw [← pullback_affine_flag X U a L]
    refine ⟨l1, exists_square_decomposition_of_quartic.trans s2, fun f h => exi_119 f (mul_vec_eq_zero_of_det_ne_zero f h), fun f h => exists_affine_fourth_power_repr f (determinant_product_equations_of_pos f h), fun B h => count_le_succ_height_mul_pi B (det_102 B h),
      fun φ h => Submodule.span_mono (fun B hB => count_le_succ_height_mul_pi B (det_102 B hB)) h, ⟨C + D, fun x hx => ?_⟩,
      ⟨C' + D', fun x hx => ?_⟩⟩
    · linarith [dominates_ackermann_of_graded_generators x hx.1, height_succ_le_pow_two x hx]
    · linarith [inv_seven_mem_valuation_subring x hx.1, base_le_threshold x hx]

end SubmoduleVolume

open SubmoduleVolume in
theorem analytic_differential_estimate_2 : analytic_regularity_condition_2 := fun sl n =>
  ⟨coordinate_filter_ne_bot n, eventually_last_coordinates_normalized n, frequently_line_meets_open n, pullback_identity_flag, pullback_affine_flag, eventually_siegel_along_line sl n⟩

end w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
