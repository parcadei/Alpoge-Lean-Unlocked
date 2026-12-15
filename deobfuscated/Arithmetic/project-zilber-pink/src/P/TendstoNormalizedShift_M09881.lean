module

public import P.ExistsLimitModelOfCoprimeSequences_M33434
import P.PairingSingletonEqIntegral_M11882
import P.EventuallyOneLeScale_M11041
import P.ScaledPairingSubQuadLe_M64188

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.number_field_zeta_condition.NumberFieldApproximationData
open MetricCone Mri_100 ResidueDerivationData
variable {R : UltrafilterScale} {S : ResidueDerivationData R} {x summand_witt_lift z : S.X} {y : ℕ → S.A.M.F} {T : S.IteratedIdealBounds}
theorem point_pair_sub_le (x x' z : S.X) : S.point_pair_value x z - S.point_pair_value x' z ≤ dist x x' * number_field_zeta_condition.isi_100 z :=
  S.valuation_estimate_of_local_coordinates.dist_origin _ z inf_affine_relations_depth_one.1 ▸ S.valuation_estimate_of_local_coordinates.modular_entry_sub_le_dist_mul inf_affine_relations_depth_one.1 x x' (S.valuation_estimate_of_local_coordinates.ν (P₀ R) z)

theorem point_pair_value_smul_left (t : ℝ≥0) (x z : S.X) : S.point_pair_value (t • x) z = t * S.point_pair_value x z :=
  S.valuation_estimate_of_local_coordinates.bound_smul _ t x _ inf_affine_relations_depth_one.1

theorem tendsto_normalized_shift {b : ℕ → ℝ} {β : ℝ} (h : ∀ i, |b i - β * S.lam i| ≤ 1) :
    Tendsto (fun i => b i / S.lam i) (R.U : Filter ℕ) (𝓝 β) := by
  refine (zero_add β ▸ (RealScaleEstimates.tendsto_div_scale_of_bounded S (.of_forall h)).add_const β).congr' ?_
  filter_upwards [RealScaleEstimates.eventually_one_le_scale_1 S] with i hi
  field_simp [(by linarith : (0 : ℝ) < S.lam i).ne']; ring

theorem term_height_lower_bound (h : S.SmallRangeSequence y) {ϱ : ℝ} (h_loc_1054 : 0 < ϱ) (word : ∀ i, S.A.GeneratedSublattice (T i))
    (le : ∀ i, ϱ * S.lam i * -S.d.deg (T i) ≤ S.d.D (y i)) :
    S.IsTerm T ∧ -(ϱ * S.coefficient_bound_of_algebraic_independence T) ≤ S.ht y := by
  obtain ⟨C, hC⟩ := h.height.bound
  have ev := (RealScaleEstimates.eventually_one_le_scale_1 S).and (RealScaleEstimates.eventually_one_le_scale R)
  have tm : S.IsTerm T := ⟨word, C / ϱ, by
    filter_upwards [hC, ev] with i hi ⟨hl, blo_104⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (a := (S.lam i : ℝ) ^ 2 * R.J i)
      (by positivity), neg_le, div_mul_eq_mul_div, le_div_iff₀ h_loc_1054] at *
    nlinarith [(le i).trans ((le_abs_self _).trans hi)]⟩
  refine ⟨tm, le_of_tendsto_of_tendsto (tm.tendsto_normalized_degree.const_mul ϱ).neg h.tendsto_height_and_nonneg.1 ?_⟩
  filter_upwards [ev] with i ⟨hl, blo_104⟩
  rw [le_div_iff₀ (by positivity)]
  convert le i using 1; field_simp [(by linarith : (0 : ℝ) < S.lam i).ne']

theorem rounded_step_is_term {a j : ℕ → ℤ} {k : ℕ → ℕ} {ϱ : ℝ≥0}
    (hm : S.SubmoduleLimitModel (fun i => ring_complexity_filtration_1 (a i) (k i) (y i)) summand_witt_lift.1)
    (hj : ∀ i, a i < j i ∧ j i ≤ a i + k i) (hk : ∀ i, |(k i : ℝ) - ϱ * S.lam i| ≤ 1)
    (tm : S.IsTerm fun i => (y i).step (j i)) :
    dist summand_witt_lift (ϱ • S.is_algebraic_of_mem_adjoin_1 fun i => (y i).step (j i)) ≤
      ϱ * √(val (S.exists_multiple_of_eigenvalue_mem fun i => (y i).step (a i)) -
        val (S.exists_multiple_of_eigenvalue_mem fun i => (y i).step (a i + k i))) := by
  have wed_100 := ((S.exists_adic_ultraproduct_field.tendsto_val_of_error_tendsto_zero fun i => (y i).step (a i)).sub
    (S.exists_adic_ultraproduct_field.tendsto_val_of_error_tendsto_zero fun i => (y i).step (a i + k i : ℝ))).sqrt
  have lim := ((tendsto_normalized_shift hk).mul wed_100).add (RealScaleEstimates.tendsto_div_scale_of_bounded S (c := 1)
    (.of_forall fun _ => abs_one.le))
  refine le_of_tendsto_of_tendsto (tendsto_scaled_dist_2 hm tm.submodule_limit_of_lift ϱ) (by rwa [add_zero] at lim) ?_
  filter_upwards [RealScaleEstimates.eventually_one_le_scale_1 S] with i hl
  have hb := step_distance_le (a i) (k i) (y i) (RealScaleEstimates.pairing_singleton_eq_integral _) (j := j i)
    (by exact_mod_cast (hj i).1) (by rw [NNReal.coe_natCast]; exact_mod_cast (hj i).2)
    (ϱ * S.lam i)
  simp only [ideal_bound_term, Mri_100.scalar_action_preserves_valuation (RealScaleEstimates.pairing_singleton_eq_integral _), Mri_100.filtration_value_smul, smul_smul] at hb ⊢
  push_cast at hb ⊢; rw [div_mul_eq_mul_div, ← add_div]
  gcongr; linarith [hk i]

end Ari_102.number_field_zeta_condition.NumberFieldApproximationData
