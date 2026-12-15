module

public import P.SubmodulePreorder_M44948
public import P.DerivationEmbeddingInvariance_M21443
public import P.IndependentSumMatrixEstimate_M99878
public import P.AlgebraicIndependentOfAdjoinEqTop_M59505
public import P.FrameDistSqEqIntegral_M53332

@[expose] public section

open Filter Topology
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeReduction_3
open Ari_102 Ari_102.Pri_101

namespace prime_measure_square_corner_bounds
variable {L : Type} [CompleteValuedLattice L]

theorem dist_le_of_near_nonneg_pairing {x y : Mri_100 L} {δ : ℝ} (hδ : 0 ≤ δ) (h : SquareCornerBounds x y δ) : dist x y ≤ δ * √(paired_integrals_eq_diagonal L) :=
  Mri_100.dist_le_of_mutual_shift hδ (fun a => h.1 a) fun a => h.2 a

theorem is_closed_square_corner_bounds (x : Mri_100 L) (δ : ℝ) : IsClosed {z : Mri_100 L | SquareCornerBounds x z δ} := by
  have eq : {z : Mri_100 L | SquareCornerBounds x z δ} = {z | x.represents_ultralimit_scalar_action (-δ) ≤ z} ∩ {z | z ≤ x.represents_ultralimit_scalar_action δ} := by
    ext z
    refine ⟨fun h => ⟨fun a => ?_, fun a => h.2 a⟩, fun h => ⟨fun a => ?_, fun a => h.2 a⟩⟩
    · simpa only [Mri_100.shift_step, sub_neg_eq_add, add_sub_cancel_right] using h.1 (a + δ)
    · simpa only [Mri_100.shift_step, sub_neg_eq_add, sub_add_cancel] using h.1 (a - δ)
  rw [eq]
  exact (Mri_100.is_closed_submodule_le.preimage (continuous_const.prodMk continuous_id)).inter
    (Mri_100.is_closed_submodule_le.preimage (continuous_id.prodMk continuous_const))

theorem tendsto_div_qparam_pow (p : ℕ) [Fact p.Prime] (C : ℝ) :
    Tendsto (fun D : ℕ => C / (p : ℝ) ^ D) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (Fact.out : p.Prime).one_lt))

theorem eq_of_square_corner_bounds (p : ℕ) [Fact p.Prime] {y y' : Mri_100 L} {c : ℝ}
    (h : ∀ᶠ D in atTop, SquareCornerBounds y y' (c / (p : ℝ) ^ D)) : y = y' := by
  have lim := (tendsto_div_qparam_pow p |c|).mul_const √(paired_integrals_eq_diagonal L)
  rw [zero_mul] at lim
  refine dist_le_zero.1 (ge_of_tendsto lim ?_)
  filter_upwards [h] with D hD
  have pos : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) D
  exact dist_le_of_near_nonneg_pairing (div_nonneg (abs_nonneg c) pos.le)
    (hD.mono (div_le_div_of_nonneg_right (le_abs_self c) pos.le))

end prime_measure_square_corner_bounds

open prime_measure_square_corner_bounds in
theorem prime_residue_condition_valid : prime_measure_square_corner_bounds := by
  intro p _ M x
  refine ⟨fun ⟨c, hc⟩ => ?_, fun y y' ⟨c, hy⟩ ⟨c', hy'⟩ => ?_, fun y y' c hm hc h => ?_⟩
  · have pos : ∀ D : ℕ, (0 : ℝ) < (p : ℝ) ^ D := fun D => pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) D
    have analytic_bound_half_ball : CauchySeq x := by
      refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
      obtain ⟨D, hD, small⟩ := (hc.and ((tendsto_div_qparam_pow p |c|).mul_const √(paired_integrals_eq_diagonal (M.Sub Unit))
        |>.eventually (gt_mem_nhds (by rwa [zero_mul])))).exists
      refine ⟨D, fun D' hD' => ?_⟩
      rw [dist_comm]
      exact (dist_le_of_near_nonneg_pairing (div_nonneg (abs_nonneg c) (pos D).le)
        ((hD D' hD').mono (div_le_div_of_nonneg_right (le_abs_self c) (pos D).le))).trans_lt small
    have := Mri_100.exists_field_model_of_saturation (L := M.Sub Unit)
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete analytic_bound_half_ball
    refine ⟨y, c, ?_⟩
    filter_upwards [hc] with D hD
    exact (is_closed_square_corner_bounds (x D) _).mem_of_tendsto hy ((eventually_ge_atTop D).mono hD)
  · refine eq_of_square_corner_bounds p (c := c + c') ?_
    filter_upwards [hy, hy'] with D hD hD'
    simpa only [add_div] using hD.symm.trans hD'
  · have bound := dist_le_of_near_nonneg_pairing hc h
    rwa [show paired_integrals_eq_diagonal (M.Sub Unit) = 1 from hm, Real.sqrt_one, mul_one] at bound

end ExtendedRiemannHypothesis_1.PrimeReduction_3
