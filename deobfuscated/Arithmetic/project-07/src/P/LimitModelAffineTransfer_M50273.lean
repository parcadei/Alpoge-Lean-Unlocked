module

public import P.ExistsSimultaneousResidueApproximation_M93717
public import P.IterateEqOfFiltrationAgreement_M18613

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.global_valuation_bound
open MetricCone weighted_atlas_transform
variable {K : Type} [Field K] {M : Fin_101.{0} K} {I : Type} [Fintype I]

theorem OrthogonalIdempotentDecomposition_1.constant_on_fibers_off_finset (F : OrthogonalIdempotentDecomposition_1 M I) {x h w₀ w w' c' : I → ℤ} {Y : M.Sub Unit} (hY : F.reindexed_fiber_set h Y) {s : Finset ℤ}
    (hs : ∀ k, (-x) k ∈ s) (hc' : ∀ k l, x k = x l → (c' k ≤ c' l ↔ w' k ≤ w' l)) {B B₀ : Set I}
    (H : ∀ k ∉ B, ∀ l, h l = h k → w' l ≤ w' k → w l ≤ w k)
    (H₀ : ∀ k ∉ B₀, ∀ l, h l = h k → w l ≤ w k → w₀ l ≤ w₀ k) :
    Con_101.is_term_conditional_prod (F.transfer_invariant_valuation_predicate (-x) (F.transfer_invariant_valuation_predicate w' Y)) (F.transfer_invariant_valuation_predicate c' (F.transfer_invariant_valuation_predicate (-x) (F.transfer_invariant_valuation_predicate w Y))) ≤ 4 * val (F.E B) +
      2 * (finite_step_measure (fun n => F.E {k | n ≤ (-x) k}) s (F.transfer_invariant_valuation_predicate (-x) (F.transfer_invariant_valuation_predicate w' Y)) -
        finite_step_measure (fun n => F.E {k | n ≤ (-x) k}) s (F.transfer_invariant_valuation_predicate (-x) (F.transfer_invariant_valuation_predicate w₀ Y)) +
        s.card * (4 * val (F.E B)) + s.card * (4 * val (F.E B₀))) := by
  have mab_100 := OrthogonalIdempotentDecomposition_1.transfer_distance_le_four_mul hY H
  have uniformized_family_estimate := OrthogonalIdempotentDecomposition_1.transfer_distance_le_four_mul hY H₀
  have card : (0 : ℝ) ≤ s.card := s.card.cast_nonneg
  have h₁ := (F.controlled_product_transfer_le (-x) _ _).trans mab_100
  have h₂ := F.transfer_step_approximation_error (-x) w' (F.transfer_invariant_valuation_predicate w Y) s hs
  have h₃ := (finite_sum_le_card_mul (fun n => F.E {k | n ≤ (-x) k}) s _ _).trans (mul_le_mul_of_nonneg_left mab_100 card)
  have h₄ := (finite_sum_le_card_mul (fun n => F.E {k | n ≤ (-x) k}) s _ _).trans (mul_le_mul_of_nonneg_left uniformized_family_estimate card)
  have h₅ := F.step_measure_le_transfer w (F.transfer_invariant_valuation_predicate w₀ Y) s fun n => {k | n ≤ (-x) k}
  rw [OrthogonalIdempotentDecomposition_1.transfer_congr (F.fiber_neg_transfer x _) hc', F.finite_step_measure_transfer, F.finite_step_measure_transfer]
  rw [Con_101.controlled_product_with_indicator_comm] at h₁
  linarith [Con_101.symm_rel_triangle (F.transfer_invariant_valuation_predicate (-x) (F.transfer_invariant_valuation_predicate w' Y)) (F.transfer_invariant_valuation_predicate (-x) (F.transfer_invariant_valuation_predicate w' (F.transfer_invariant_valuation_predicate w Y)))
    (F.transfer_invariant_valuation_predicate w' (F.transfer_invariant_valuation_predicate (-x) (F.transfer_invariant_valuation_predicate w Y)))]

variable (K) (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
def backward_orbit (i : ℕ) : ThresholdIndexedPath K :=
  ⟨p ^ i, pow_pos (Fact.out : p.Prime).pos i, iterateFrobeniusEquiv K p i, fun _ => rfl, fun s => by
    rw [sub_pow_char_pow, ← Polynomial.C_pow]; rfl⟩
variable {K}
theorem specialization_frobenius_scaling (f i : ℕ) (s : OnePoint K) :
    (backward_orbit K p i).up 1 ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).coordinate_derivative_of_simple_root (f + i) s) = (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).coordinate_derivative_of_simple_root f s := by
  induction s using OnePoint.rec with
  | infty => rfl
  | coe a =>
    refine congrArg OnePoint.some ?_
    rw [add_comm, Function.iterate_add_apply, Function.iterate_one]
    exact (iterate_frobenius p i _).symm.trans
      (Function.RightInverse.iterate (frobeniusEquiv K p).apply_symm_apply i _)
theorem frobenius_specialization_zero (f : ℕ) : (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).coordinate_derivative_of_simple_root f (0 : K) = (0 : K) :=
  congrArg OnePoint.some (iterate_map_zero _ f)
theorem lift_zero_eq_zero (i : ℕ) : (backward_orbit K p i).up 1 (0 : K) = (0 : K) :=
  congrArg OnePoint.some (iterate_map_zero _ 1)

variable [Infinite K]
theorem matrix_action_at_zero (f i : ℕ) {X : SaturatedSiegelFamilyData M} (hX : X.polynomial_measure_principle) (c : weighted_atlas_transform.CoreHypotheses M) :
    IterateGrowthBounds.iterate_eq_of_filtration_agreement (f + i) (0 : K) c (IterateGrowthBounds.gen (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p) f X hX) = (X.pull (backward_orbit K p i)).matrix_action_value (projective_point_matrix (0 : K)) c := by
  have det : (projective_point_matrix ((0 : K) : OnePoint K)).det ≠ 0 := by rw [det_projective_point_matrix]; exact one_ne_zero
  have hX' : (X.pull (backward_orbit K p i)).polynomial_measure_principle := (X.pull_invariants_and_degree _).2.1.2 hX
  have e : IterateGrowthBounds.gen (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p) f X hX = IterateGrowthBounds.gen (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p) (f + i + 0) _ hX' := IterateGrowthBounds.ext fun s => by
    change X.exi_113 _ = (X.pull (backward_orbit K p i)).exi_113 _
    rw [SaturatedSiegelFamilyData.period_pair_map_eq _ _ _ (one_point_factor_ne_zero _), ← ThresholdIndexedPath.frobenius_projective_coordinates, add_zero, specialization_frobenius_scaling]
  rw [e, IterateGrowthBounds.projective_value_specialization, frobenius_specialization_zero]
  exact SaturatedSiegelFamilyData.matrix_action_shift_invariant det _ c det (one_smul K _).symm _ 0 (by simp [CoreHypotheses.smul]) (by simp [CoreHypotheses.smul])
theorem OrthogonalIdempotentDecomposition_1.limit_model_affine_transfer {F : OrthogonalIdempotentDecomposition_1 M I} {x w : I → ℤ} {R : ℕ} (hx : ∀ k, |x k| ≤ R) (f i : ℕ) {X : SaturatedSiegelFamilyData M}
    (hX : X.polynomial_measure_principle) (hw : ∀ k, 0 ≤ w k ∧ w k < (p ^ i : ℕ)) {c : weighted_atlas_transform.CoreHypotheses M}
    (hc : F.SubmoduleLimitModel c fun k => (p ^ i : ℕ) * x k + w k) : IterateGrowthBounds.iterate_eq_of_filtration_agreement (f + i) (0 : K) c (IterateGrowthBounds.gen (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p) f X hX) =
      F.transfer_invariant_valuation_predicate (-x) (F.transfer_invariant_valuation_predicate w (F.central_projection x R (X.exists_glued_residue_data (projective_point_matrix (0 : K)) _))) := by
  rw [matrix_action_at_zero, OrthogonalIdempotentDecomposition_1.pullback_matrix_action hx X (backward_orbit K p i) _ hw hc, lift_zero_eq_zero]
end Ari_102.PrimeLocalAnalysis.global_valuation_bound
