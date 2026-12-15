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
  have pos : ∀ᶠ p in R.prime_scale_filter, (0 : ℝ) < S.lam p.1 :=
    ((RealScaleEstimates.tendsto_lambda_at_top_1 S).comp R.tendsto_fst_ultrafilter).eventually_gt_atTop 0
  have nhds_within_eq_of_generation_bounds := hz.tendsto_scaled_values_of_submodule_limit
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  constructor
  ·
    have low := ((((nhds_within_eq_of_generation_bounds.pow 2).const_mul (k : ℝ)).sub (hμ.add_const ε)).sub (nhds_within_eq_of_generation_bounds.mul hδ))
    have key : ∀ᶠ p in R.prime_scale_filter, (k : ℝ) * (MetricCone.isi_100 (w p) / S.lam p.1) ^ 2 - (μ p / (S.lam p.1 : ℝ) ^ 2 + ε) -
        MetricCone.isi_100 (w p) / S.lam p.1 * (δ p / S.lam p.1) ≤ MetricCone.matrix_family_bilinear_form (u p) (w p) / (S.lam p.1 : ℝ) ^ 2 := by
      filter_upwards [pos, mab_100, c2] with p hp hn hc
      have exists_eval_growth_lipschitz := MetricCone.pairing_sub_le_dist_mul_norm (w p) (h p) (u p)
      rw [MetricCone.matrix_family_pairing_comm (w p), MetricCone.matrix_family_pairing_comm (w p), dist_comm] at exists_eval_growth_lipschitz
      have h_loc_6396 := mul_le_mul_of_nonneg_left hn (MetricCone.matrix_norm_nonneg (w p))
      have e : (k : ℝ) * (MetricCone.isi_100 (w p) / S.lam p.1) ^ 2 - (μ p / (S.lam p.1 : ℝ) ^ 2 + ε) -
          MetricCone.isi_100 (w p) / S.lam p.1 * (δ p / S.lam p.1) =
          (k * MetricCone.isi_100 (w p) ^ 2 - μ p - ε * (S.lam p.1 : ℝ) ^ 2 - MetricCone.isi_100 (w p) * δ p) / (S.lam p.1 : ℝ) ^ 2 := by
        field_simp
        ring
      rw [e]
      exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
    have := le_of_tendsto_of_tendsto low (hx.tendsto_bilinear_form_1 hz) key
    linarith
  ·
    have inv : (((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = (k : ℝ)⁻¹ := by push_cast; rfl
    have high := (hδ.const_mul (k : ℝ)⁻¹).add (((hμ.add_const ε).const_mul 2).div_const (k : ℝ)).sqrt
    rw [← mul_assoc, inv_mul_cancel₀ hk'.ne', one_mul] at high
    refine le_of_tendsto_of_tendsto ((hx.smul _).tendsto_dist_lift hz) high ?_
    filter_upwards [pos, mab_100, c2, norm] with p hp hn hc hh
    have d1 : dist ((k : ℝ≥0)⁻¹ • u p) ((k : ℝ≥0)⁻¹ • h p) ≤ (k : ℝ)⁻¹ * δ p := by
      rw [MetricCone.dist_smul_smul, inv]
      exact mul_le_mul_of_nonneg_left hn (inv_nonneg.2 hk'.le)
    have sq : dist ((k : ℝ≥0)⁻¹ • h p) (w p) ^ 2 ≤ 2 * (μ p + ε * (S.lam p.1 : ℝ) ^ 2) / k := by
      rw [MetricCone.dist_sq_eq_symm_integral, MetricCone.gauss_valuation_smul, MetricCone.bilinear_form_smul_left, inv, le_div_iff₀ hk']
      have h0 := MetricCone.matrix_norm_nonneg (h p)
      have hsq : MetricCone.isi_100 (h p) ^ 2 ≤ (k * MetricCone.isi_100 (w p)) ^ 2 := pow_le_pow_left₀ h0 hh 2
      have e : ((k : ℝ)⁻¹ * MetricCone.isi_100 (h p)) ^ 2 * k = MetricCone.isi_100 (h p) ^ 2 / k := by field_simp
      have e' : (k : ℝ)⁻¹ * MetricCone.matrix_family_bilinear_form (h p) (w p) * k = MetricCone.matrix_family_bilinear_form (h p) (w p) := by field_simp
      have : MetricCone.isi_100 (h p) ^ 2 / k ≤ k * MetricCone.isi_100 (w p) ^ 2 := by
        rw [div_le_iff₀ hk']
        nlinarith
      nlinarith
    have d2 := (le_abs_self _).trans (Real.abs_le_sqrt sq)
    have exi_200 := (dist_triangle _ ((k : ℝ≥0)⁻¹ • h p) (w p)).trans (add_le_add d1 d2)
    have e : √(2 * (μ p + ε * (S.lam p.1 : ℝ) ^ 2) / k) / S.lam p.1 =
        √(2 * (μ p / (S.lam p.1 : ℝ) ^ 2 + ε) / k) := by
      rw [← Real.sqrt_sq hp.le, ← Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hp.le]
      congr 1
      field_simp
    rw [← e, mul_div_assoc', ← add_div]
    exact div_le_div_of_nonneg_right exi_200 hp.le

theorem exists_bounded_tensor_extension (hk : 0 < k) (hx : S.CompatibleValuationFamily x u) (hz : S.CompatibleValuationFamily z w) (mab_100 : ∀ᶠ p in R.prime_scale_filter, dist (u p) (h p) ≤ δ p)
    (hδ : Tendsto (fun p => δ p / S.lam p.1) R.prime_scale_filter (𝓝 (k * tendsto_coeff_sum_smul)))
    (hμ : Tendsto (fun p => μ p / (S.lam p.1 : ℝ) ^ 2) R.prime_scale_filter (𝓝 m))
    (norm : ∀ᶠ p in R.prime_scale_filter, MetricCone.isi_100 (h p) ≤ k * MetricCone.isi_100 (w p))
    (c2 : ∀ ε > 0, ∀ᶠ p in R.prime_scale_filter,
      k * MetricCone.isi_100 (w p) ^ 2 - μ p - ε * (S.lam p.1 : ℝ) ^ 2 ≤ MetricCone.matrix_family_bilinear_form (h p) (w p)) :
    k * isi_100 z ^ 2 - m - k * tendsto_coeff_sum_smul * isi_100 z ≤ matrix_family_bilinear_form x z ∧ dist ((k : ℝ≥0)⁻¹ • x) z ≤ tendsto_coeff_sum_smul + √(2 * m / k) := by
  refine ⟨le_of_forall_pos_le_add fun ε hε => ?_, ?_⟩
  · have := (valuation_ratio_limit hk hx hz mab_100 hδ hμ norm (c2 ε hε)).1
    linarith
  · have lim : Tendsto (fun ε : ℝ => tendsto_coeff_sum_smul + √(2 * (m + ε) / k)) (𝓝[>] 0) (𝓝 (tendsto_coeff_sum_smul + √(2 * m / k))) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds ?_
      have c : Continuous fun ε : ℝ => tendsto_coeff_sum_smul + √(2 * (m + ε) / k) := by fun_prop
      simpa using c.tendsto 0
    exact ge_of_tendsto lim (eventually_nhdsWithin_of_forall fun ε hε =>
      (valuation_ratio_limit hk hx hz mab_100 hδ hμ norm (c2 ε hε)).2)

theorem tendsto_scaled_residue_pairing (S : ResidueDerivationData R) (a : Fin R.n → ℝ≥0) :
    Tendsto (fun p : ℕ × Nat.Primes => paired_integrals_eq_diagonal R.n (S.valuation_specialization_of_integral_generator p.1) a / (S.lam p.1 : ℝ) ^ 2) R.prime_scale_filter (𝓝 (paired_integrals_eq_diagonal R.n S.κ a)) := by
  have lim := S.limit_value.comp R.tendsto_fst_ultrafilter
  refine (tendsto_finsetSum _ fun j _ => lim.const_mul ((a j : ℝ) * ((j : ℕ) + 1))).congr fun p => ?_
  simp only [paired_integrals_eq_diagonal, Finset.sum_div, Function.comp_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

end Ari_102.number_field_zeta_condition.PrimeResidues_4
