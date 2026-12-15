module

public import P.MatrixBoundsOfEntrywiseApprox_M56830
import P.PrimeIdealExtensionStep_M55885
import P.EventuallyOneLeScale_M11041

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace Ari_102.number_field_zeta_condition.PrimeResidues_4
variable {R : UltrafilterScale} {S : ResidueDerivationData R} {k : ℕ} {x z : S.X} {u h w : S.local_approximation_bound} {δ μ : ℕ × Nat.Primes → ℝ} {tendsto_coeff_sum_smul m : ℝ}

private theorem valuation_ratio_limit (hk : 0 < k) (hx : S.CompatibleValuationFamily x u) (hz : S.CompatibleValuationFamily z w)
    (mab_100 : ∀ᶠ p in R.prime_scale_filter, dist (u p) (h p) ≤ δ p)
    (hδ : Tendsto (fun p => δ p / S.lam p.1) R.prime_scale_filter (𝓝 (k * tendsto_coeff_sum_smul)))
    (hμ : Tendsto (fun p => μ p / (S.lam p.1 : ℝ) ^ 2) R.prime_scale_filter (𝓝 m))
    (norm : ∀ᶠ p in R.prime_scale_filter, MetricCone.isi_100 (h p) ≤ k * MetricCone.isi_100 (w p)) {ε : ℝ}
    (c2 : ∀ᶠ p in R.prime_scale_filter, k * MetricCone.isi_100 (w p) ^ 2 - μ p - ε * (S.lam p.1 : ℝ) ^ 2 ≤ MetricCone.matrix_family_bilinear_form (h p) (w p)) :
    k * isi_100 z ^ 2 - (m + ε) - k * tendsto_coeff_sum_smul * isi_100 z ≤ matrix_family_bilinear_form x z ∧ dist ((k : ℝ≥0)⁻¹ • x) z ≤ tendsto_coeff_sum_smul + √(2 * (m + ε) / k) := by
  have theta_addition_condition_of_plane_curve : ∀ᶠ p in R.prime_scale_filter, (0 : ℝ) < S.lam p.1 ∧
      k * MetricCone.isi_100 (w p) ^ 2 - (μ p + ε * (S.lam p.1 : ℝ) ^ 2) - δ p * MetricCone.isi_100 (w p) ≤ MetricCone.matrix_family_bilinear_form (u p) (w p) ∧
      dist ((k : ℝ≥0)⁻¹ • u p) (w p) ≤ δ p / k + √(2 * (μ p + ε * (S.lam p.1 : ℝ) ^ 2) / k) := by
    filter_upwards [mab_100, norm, c2, R.tendsto_fst_ultrafilter.eventually (RealScaleEstimates.eventually_one_le_scale_1 S)] with p mab_100 norm c2 one
    exact ⟨by linarith, cone_distance_bound_of_pairing hk norm rfl (by rwa [← sub_sub]) mab_100⟩
  constructor
  · refine le_of_tendsto_of_tendsto ((((hz.tendsto_scaled_values_of_submodule_limit.pow 2).const_mul (k : ℝ)).sub (hμ.add_const ε)).sub
      (hδ.mul hz.tendsto_scaled_values_of_submodule_limit)) (hx.tendsto_bilinear_form_1 hz) (theta_addition_condition_of_plane_curve.mono fun p ⟨pos, prod, _⟩ => ?_)
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right prod (sq_nonneg _))
    field_simp
  · have bound := (hδ.div_const k).add (((hμ.add_const ε).const_mul 2).div_const k).sqrt
    rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hk.ne')] at bound
    refine le_of_tendsto_of_tendsto ((hx.smul _).tendsto_dist_lift hz) bound (theta_addition_condition_of_plane_curve.mono fun p ⟨pos, _, field_tower_derivation_property_of_uniformity⟩ => ?_)
    refine (div_le_div_of_nonneg_right field_tower_derivation_property_of_uniformity pos.le).trans (le_of_eq ?_)
    have root : 2 * (μ p / (S.lam p.1 : ℝ) ^ 2 + ε) / k =
        2 * (μ p + ε * (S.lam p.1 : ℝ) ^ 2) / k / (S.lam p.1 : ℝ) ^ 2 := by field_simp
    simp only [root]
    rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq pos.le, add_div, div_right_comm]

theorem exists_bounded_tensor_extension (hk : 0 < k) (hx : S.CompatibleValuationFamily x u) (hz : S.CompatibleValuationFamily z w) (mab_100 : ∀ᶠ p in R.prime_scale_filter, dist (u p) (h p) ≤ δ p)
    (hδ : Tendsto (fun p => δ p / S.lam p.1) R.prime_scale_filter (𝓝 (k * tendsto_coeff_sum_smul)))
    (hμ : Tendsto (fun p => μ p / (S.lam p.1 : ℝ) ^ 2) R.prime_scale_filter (𝓝 m))
    (norm : ∀ᶠ p in R.prime_scale_filter, MetricCone.isi_100 (h p) ≤ k * MetricCone.isi_100 (w p))
    (c2 : ∀ ε > 0, ∀ᶠ p in R.prime_scale_filter,
      k * MetricCone.isi_100 (w p) ^ 2 - μ p - ε * (S.lam p.1 : ℝ) ^ 2 ≤ MetricCone.matrix_family_bilinear_form (h p) (w p)) :
    k * isi_100 z ^ 2 - m - k * tendsto_coeff_sum_smul * isi_100 z ≤ matrix_family_bilinear_form x z ∧ dist ((k : ℝ≥0)⁻¹ • x) z ≤ tendsto_coeff_sum_smul + √(2 * m / k) := by
  have all := fun ε hε => valuation_ratio_limit hk hx hz mab_100 hδ hμ norm (c2 ε hε)
  refine ⟨le_of_forall_pos_le_add fun ε hε => by linarith [(all ε hε).1], ?_⟩
  have cont : Tendsto (fun ε : ℝ => tendsto_coeff_sum_smul + √(2 * (m + ε) / k)) (𝓝 0) (𝓝 (tendsto_coeff_sum_smul + √(2 * m / k))) :=
    (by fun_prop : Continuous fun ε : ℝ => tendsto_coeff_sum_smul + √(2 * (m + ε) / k)).tendsto' 0 _ (by rw [add_zero])
  exact ge_of_tendsto (cont.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    (eventually_nhdsWithin_of_forall fun ε hε => (all ε hε).2)

theorem tendsto_scaled_residue_pairing (S : ResidueDerivationData R) (a : Fin R.n → ℝ≥0) :
    Tendsto (fun p : ℕ × Nat.Primes => paired_integrals_eq_diagonal R.n (S.valuation_specialization_of_integral_generator p.1) a / (S.lam p.1 : ℝ) ^ 2) R.prime_scale_filter (𝓝 (paired_integrals_eq_diagonal R.n S.κ a)) := by
  simp only [paired_integrals_eq_diagonal, Finset.sum_div, mul_div_assoc]
  exact tendsto_finsetSum _ fun j _ => (S.limit_value.comp R.tendsto_fst_ultrafilter).const_mul _

end Ari_102.number_field_zeta_condition.PrimeResidues_4
