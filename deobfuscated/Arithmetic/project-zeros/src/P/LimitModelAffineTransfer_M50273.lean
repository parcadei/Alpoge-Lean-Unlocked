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

theorem OrthogonalIdempotentDecomposition_1.constant_on_fibers_off_finset (F : OrthogonalIdempotentDecomposition_1 M I) {x h w₀ w w' c' : I → ℤ} {Y : M.Sub Unit}
    (hY : F.reindexed_fiber_set h Y) {s : Finset ℤ}
    (hs : ∀ k, (-x) k ∈ s) (hc' : ∀ k l, x k = x l → (c' k ≤ c' l ↔ w' k ≤ w' l))
    {B B₀ : Set I}
    (H : ∀ k ∉ B, ∀ l, h l = h k → w' l ≤ w' k → w l ≤ w k)
    (H₀ : ∀ k ∉ B₀, ∀ l, h l = h k → w l ≤ w k → w₀ l ≤ w₀ k) :
    Con_101.is_term_conditional_prod (F.transfer_invariant_valuation_predicate (-x) (F.transfer_invariant_valuation_predicate w' Y)) (F.transfer_invariant_valuation_predicate c' (F.transfer_invariant_valuation_predicate (-x) (F.transfer_invariant_valuation_predicate w Y))) ≤ 4 * val (F.E B) +
      2 * (finite_step_measure (fun n => F.E {k | n ≤ (-x) k}) s (F.transfer_invariant_valuation_predicate (-x) (F.transfer_invariant_valuation_predicate w' Y)) -
        finite_step_measure (fun n => F.E {k | n ≤ (-x) k}) s (F.transfer_invariant_valuation_predicate (-x) (F.transfer_invariant_valuation_predicate w₀ Y)) +
        s.card * (4 * val (F.E B)) + s.card * (4 * val (F.E B₀))) := by
  rw [OrthogonalIdempotentDecomposition_1.transfer_congr (F.fiber_neg_transfer x _) hc']
  rw [F.finite_step_measure_transfer, F.finite_step_measure_transfer]
  refine (Con_101.symm_rel_triangle _ (F.transfer_invariant_valuation_predicate (-x) (F.transfer_invariant_valuation_predicate w' (F.transfer_invariant_valuation_predicate w Y))) _).trans ?_
  have mab_100 := OrthogonalIdempotentDecomposition_1.transfer_distance_le_four_mul hY H
  have r := finite_sum_le_card_mul (fun n => F.E {k | n ≤ (-x) k}) s
  linarith [(F.controlled_product_transfer_le (-x) _ _).trans ((Con_101.controlled_product_with_indicator_comm _ _).trans_le mab_100),
    F.transfer_step_approximation_error _ w' (F.transfer_invariant_valuation_predicate w Y) _ hs,
    r (F.transfer_invariant_valuation_predicate w' (F.transfer_invariant_valuation_predicate w Y)) (F.transfer_invariant_valuation_predicate w' Y), r (F.transfer_invariant_valuation_predicate w (F.transfer_invariant_valuation_predicate w₀ Y)) (F.transfer_invariant_valuation_predicate w Y),
    mul_le_mul_of_nonneg_left mab_100 s.card.cast_nonneg,
    mul_le_mul_of_nonneg_left (OrthogonalIdempotentDecomposition_1.transfer_distance_le_four_mul hY H₀) s.card.cast_nonneg,
    F.step_measure_le_transfer w (F.transfer_invariant_valuation_predicate w₀ Y) s fun n => {k | n ≤ (-x) k}]
variable (K) (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
def backward_orbit (i : ℕ) : ThresholdIndexedPath K :=
  ⟨p ^ i, pow_pos (Fact.out : p.Prime).pos i, iterateFrobeniusEquiv K p i, fun _ => rfl, fun s => by
    rw [sub_pow_char_pow, ← Polynomial.C_pow]; rfl⟩
variable {K}
theorem specialization_frobenius_scaling (f i : ℕ) (s : OnePoint K) :
    (backward_orbit K p i).up 1 ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).coordinate_derivative_of_simple_root (f + i) s) = (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).coordinate_derivative_of_simple_root f s := by
  cases s with
  | infty => rfl
  | coe a =>
    exact congrArg _ (show iterateFrobeniusEquiv K p i ((frobeniusEquiv K p).symm^[f + i] a) =
      (frobeniusEquiv K p).symm^[f] a by
        rw [add_comm f i, Function.iterate_add_apply, iterateFrobeniusEquiv_def,
          iterate_frobeniusEquiv_symm_pow_p_pow])
theorem frobenius_specialization_zero (f : ℕ) : (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).coordinate_derivative_of_simple_root f (0 : K) = (0 : K) :=
  congrArg _ (show (frobeniusEquiv K p).symm^[f] 0 = 0 from Function.iterate_fixed (map_zero _) f)
theorem lift_zero_eq_zero (i : ℕ) : (backward_orbit K p i).up 1 (0 : K) = (0 : K) :=
  by simpa only [frobenius_specialization_zero] using specialization_frobenius_scaling p 0 i ((0 : K) : OnePoint K)
variable [Infinite K]
theorem matrix_action_at_zero (f i : ℕ) {X : SaturatedSiegelFamilyData M} (hX : X.polynomial_measure_principle) (c : weighted_atlas_transform.CoreHypotheses M) :
    IterateGrowthBounds.iterate_eq_of_filtration_agreement (f + i) (0 : K) c (IterateGrowthBounds.gen (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p) f X hX) =
      (X.pull (backward_orbit K p i)).matrix_action_value (projective_point_matrix (0 : K)) c := by
  have hY := (X.pull_invariants_and_degree (backward_orbit K p i)).2.1.2 hX
  have e : IterateGrowthBounds.gen (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p) f X hX = IterateGrowthBounds.gen _ (f + i) _ hY :=
    IterateGrowthBounds.ext fun s => by
      show X.exi_113 (field_range_le_of_ratios_generate _) = (X.pull _).exi_113 (field_range_le_of_ratios_generate _)
      rw [SaturatedSiegelFamilyData.period_pair_map_eq _ _ _ (one_point_factor_ne_zero _), ← ThresholdIndexedPath.frobenius_projective_coordinates, specialization_frobenius_scaling]
  have hc : c.smul ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).q ^ 0) = c := by
    cases c
    simp [weighted_atlas_transform.CoreHypotheses.smul]
  have g := IterateGrowthBounds.projective_value_specialization (Λ := ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p) (f + i) (0 : K) c 0 _ hY
  rw [Nat.add_zero, frobenius_specialization_zero, hc] at g
  exact e ▸ g
theorem OrthogonalIdempotentDecomposition_1.limit_model_affine_transfer {F : OrthogonalIdempotentDecomposition_1 M I} {x w : I → ℤ} {R : ℕ} (hx : ∀ k, |x k| ≤ R) (f i : ℕ)
    {X : SaturatedSiegelFamilyData M} (hX : X.polynomial_measure_principle) (hw : ∀ k, 0 ≤ w k ∧ w k < (p ^ i : ℕ)) {c : weighted_atlas_transform.CoreHypotheses M}
    (hc : F.SubmoduleLimitModel c fun k => (p ^ i : ℕ) * x k + w k) :
    IterateGrowthBounds.iterate_eq_of_filtration_agreement (f + i) (0 : K) c (IterateGrowthBounds.gen (ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p) f X hX) =
      F.transfer_invariant_valuation_predicate (-x) (F.transfer_invariant_valuation_predicate w (F.central_projection x R (X.exists_glued_residue_data (projective_point_matrix (0 : K)) _))) := by
  rw [matrix_action_at_zero, OrthogonalIdempotentDecomposition_1.pullback_matrix_action hx X (backward_orbit K p i) (0 : K) hw hc, lift_zero_eq_zero]
end Ari_102.PrimeLocalAnalysis.global_valuation_bound
