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
  (S.valuation_estimate_of_local_coordinates.modular_entry_sub_le_dist_mul inf_affine_relations_depth_one.1 x x' _).trans_eq (congrArg _ (S.valuation_estimate_of_local_coordinates.dist_origin _ z inf_affine_relations_depth_one.1))

theorem point_pair_value_smul_left (t : ℝ≥0) (x z : S.X) : S.point_pair_value (t • x) z = t * S.point_pair_value x z := S.valuation_estimate_of_local_coordinates.bound_smul _ t x _ inf_affine_relations_depth_one.1

theorem tendsto_normalized_shift {b : ℕ → ℝ} {β : ℝ} (h : ∀ i, |b i - β * S.lam i| ≤ 1) :
    Tendsto (fun i => b i / S.lam i) (R.U : Filter ℕ) (𝓝 β) := by
  have lim := (RealScaleEstimates.tendsto_div_scale_of_bounded S (.of_forall h)).add_const β
  rw [zero_add] at lim
  refine lim.congr' (S.eventually_one_le_scale_1.mono fun i hi => ?_)
  field_simp
  ring

theorem term_height_lower_bound (h : S.SmallRangeSequence y) {ϱ : ℝ} (h_loc_1054 : 0 < ϱ) (word : ∀ i, S.A.GeneratedSublattice (T i))
    (le : ∀ i, ϱ * S.lam i * -S.d.deg (T i) ≤ S.d.D (y i)) : S.IsTerm T ∧ -(ϱ * S.coefficient_bound_of_algebraic_independence T) ≤ S.ht y := by
  have quot : ∀ᶠ i in (R.U : Filter ℕ), 0 < S.lam i * R.J i ∧ -(ϱ * (S.d.deg (T i) / (S.lam i * R.J i))) ≤
      S.d.D (y i) / ((S.lam i : ℝ) ^ 2 * R.J i) := by
    filter_upwards [S.eventually_one_le_scale_1, RealScaleEstimates.eventually_one_le_scale R] with i h₁ h₂
    refine ⟨by positivity, le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (le i) (by positivity))⟩
    field_simp
  have tm : S.IsTerm T := by
    refine ⟨word, (S.ht y + 1) / ϱ, ?_⟩
    filter_upwards [quot, (SmallRangeSequence.tendsto_height_and_nonneg h).1.eventually_le_const (lt_add_one _)] with i ⟨pos, hi⟩ bound
    rw [← neg_mul, ← le_div_iff₀ pos, neg_le, le_div_iff₀ h_loc_1054]
    linarith
  exact ⟨tm, le_of_tendsto_of_tendsto (tm.tendsto_normalized_degree.const_mul ϱ).neg (SmallRangeSequence.tendsto_height_and_nonneg h).1
    (quot.mono fun _ => And.right)⟩

theorem rounded_step_is_term {a j : ℕ → ℤ} {k : ℕ → ℕ} {ϱ : ℝ≥0} (hm : S.SubmoduleLimitModel (fun i => ring_complexity_filtration_1 (a i) (k i) (y i)) summand_witt_lift.1)
    (hj : ∀ i, a i < j i ∧ j i ≤ a i + k i) (hk : ∀ i, |(k i : ℝ) - ϱ * S.lam i| ≤ 1)
    (tm : S.IsTerm fun i => (y i).step (j i)) :
    dist summand_witt_lift (ϱ • S.is_algebraic_of_mem_adjoin_1 fun i => (y i).step (j i)) ≤
      ϱ * √(val (S.exists_multiple_of_eigenvalue_mem fun i => (y i).step (a i)) - val (S.exists_multiple_of_eigenvalue_mem fun i => (y i).step (a i + k i))) := by
  have bound := ((tendsto_normalized_shift hk).mul ((S.exists_adic_ultraproduct_field.tendsto_val_of_error_tendsto_zero fun i => (y i).step (a i)).sub
    (S.exists_adic_ultraproduct_field.tendsto_val_of_error_tendsto_zero fun i => (y i).step (a i + k i))).sqrt).add
    (RealScaleEstimates.tendsto_div_scale_of_bounded S (f := fun _ => 1) (c := 1) (.of_forall fun _ => by simp))
  rw [add_zero] at bound
  refine le_of_tendsto_of_tendsto' (tendsto_scaled_dist_2 hm tm.submodule_limit_of_lift ϱ) bound fun i => ?_
  rw [ideal_bound_term, scalar_action_preserves_valuation (RealScaleEstimates.pairing_singleton_eq_integral S.A), ← filtration_value_smul, ← mul_smul, div_mul_eq_mul_div, ← add_div]
  refine div_le_div_of_nonneg_right ((step_distance_le _ _ _ (RealScaleEstimates.pairing_singleton_eq_integral S.A) ?_ ?_ _).trans
    (add_le_add le_rfl (hk i))) (Nat.cast_nonneg _)
  · exact_mod_cast (hj i).1
  · rw [NNReal.coe_natCast]
    exact_mod_cast (hj i).2

end Ari_102.number_field_zeta_condition.NumberFieldApproximationData
