module

public import P.ContDiffClmApplyOfContDiff_M70919

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.LocalIntegration_2.Spec
open MetricCone Had_100 EquivariantVectorCovectorFamily IntervalIntegralPositivity
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M}
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {X : EquivariantVectorCovectorFamily a} {lo : ℝ} (S : Spec X lo) (hlo : 0 < lo)
instance : IsFiniteMeasure S.n := S.fin
include hlo

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] S in
theorem le_mul_of_difference_bound : lo ≤ p * lo := le_mul_of_one_le_left hlo.le (by exact_mod_cast (Fact.out : p.Prime).one_le)
theorem small_range_inverse : SmallRangeSequence S.n fun x => x⁻¹ :=
  .bounded_size_of_computable_majorant measurable_inv lo⁻¹ (S.supp.mono fun _ hx =>
    ⟨inv_nonneg.2 (hlo.le.trans hx.1), inv_anti₀ hlo hx.1⟩)

theorem pairing_difference_half_bound {δ t : ℝ} (ht : t ∈ Icc lo (p * lo)) {ψ} (hψ : SmallRangeSequence S.n ψ)
    (hs : ∀ᵐ x ∂S.n, ψ x ≠ 0 → x ∈ Ioc (t - δ) t) :
    compatible_submonoid X (S.J.I fun x => x⁻¹) (S.J.I ψ) - (has_line_deriv_at_pairing X (S.J.I ψ) - has_line_deriv_at_pairing (S.J.I fun x => x⁻¹) (S.J.I ψ)) / 2 ≤
      (lo ^ 2)⁻¹ * δ * ∫ x, ψ x ∂S.n := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have exc_101 : 0 < t := hlo.trans_le ht.1
  have hz := S.small_range_inverse hlo
  let c : ℝ≥0 := (p * t).toNNReal⁻¹
  have hc : (c : ℝ) = (p * t)⁻¹ := by simp only [c, NNReal.coe_inv, Real.coe_toNNReal _ (mul_pos hp exc_101).le]
  have hr := (power_series_small_range (n := S.n) (p := p) t).smul c
  have h_ne_zero_640 : (fun x => c * con_101 p t x) ≤ᵐ[S.n] fun x => x⁻¹ := S.supp.mono fun x hx => by
    have hx0 := hlo.trans_le hx.1
    simp only [con_101, hc]
    split_ifs with h
    · rw [mul_inv_rev, inv_mul_cancel_right₀ hp.ne']
      exact inv_anti₀ hx0 h
    · rw [mul_one]
      exact inv_anti₀ hx0 (hx.2.trans (mul_le_mul_of_nonneg_left ht.1 hp.le))
  have hle := (S.upper t ht.1).smul c
  rw [EquivariantVectorCovectorFamily.smul_smul_1, inv_mul_cancel₀ (Real.toNNReal_pos.2 (mul_pos hp exc_101)).ne', EquivariantVectorCovectorFamily.one_smul_family] at hle
  obtain ⟨D, hD⟩ := hle.congr (eqv_symm (S.J.frame_smul_equiv c (power_series_small_range t) hr (.of_forall fun _ => rfl))) (valuation_transfer_equiv_refl X)
  have hC := S.J.integral_relation_of_ae_add hr (hz.fg_adjoin_and_is_transcendence_basis hr h_ne_zero_640) hz (.of_forall fun x => by ring)
  have h := pairing_difference_identity hD hC (S.base hz).symm (S.J.compat hr hψ) (S.base hψ).symm (S.J.compat hz hψ)
  rw [S.J.matrix_family_bilinear_form (hz.fg_adjoin_and_is_transcendence_basis hr h_ne_zero_640) hψ] at h
  refine (sub_le_iff_le_add'.2 h).trans ?_
  rw [← integral_const_mul]
  refine integral_mono_ae ((hz.fg_adjoin_and_is_transcendence_basis hr h_ne_zero_640).int_101 hψ) (hψ.integrable_comp_measurable.const_mul _) ?_
  filter_upwards [hs, S.supp, hψ.2] with x h₁ h₂ h₃
  by_cases h0 : ψ x = 0
  · simp [h0]
  refine mul_le_mul_of_nonneg_right ?_ h₃
  obtain ⟨h₄, h₅⟩ := h₁ h0
  have hx0 := hlo.trans_le h₂.1
  rw [con_101, ite_eq_left h₅, hc, mul_inv_rev, inv_mul_cancel_right₀ hp.ne', inv_sub_inv hx0.ne' exc_101.ne',
    inv_mul_eq_div]
  refine div_le_div₀ (by linarith) (by linarith) (by positivity) ?_
  rw [sq]
  exact mul_le_mul h₂.1 ht.1 hlo.le hx0.le

theorem inverse_preserves_integral_unimodularity : Le (S.J.I fun x => x⁻¹) X := by
  have hz := S.small_range_inverse hlo
  refine le_of_pairing_gap (S.base hz) (sub_nonpos.1 (global_bound_of_local_subadditive (le_mul_of_difference_bound hlo) one_pos S.supp
    (fun ψ => compatible_submonoid X (S.J.I fun x => x⁻¹) (S.J.I ψ) - (has_line_deriv_at_pairing X (S.J.I ψ) - has_line_deriv_at_pairing (S.J.I fun x => x⁻¹) (S.J.I ψ)) / 2)
    (fun φ ψ χ hφ hψ hχ h => ?_) (fun δ _ t ht ψ hψ hs => S.pairing_difference_half_bound hlo ht hψ hs) hz))
  have hs := S.J.integral_relation_of_ae_add hφ hψ hχ (.of_forall h)
  have h₁ := compatible_submonoid_subadditive_1 hs X (S.J.I fun x => x⁻¹)
  have h₂ := line_derivative_pairing_add hs (S.base hφ) (S.base hψ)
  have h₃ := line_derivative_pairing_add hs (S.J.compat hφ hz) (S.J.compat hψ hz)
  linarith

omit hlo in
theorem scaled_pairing_le_theta {s : ℝ} (h0 : 0 ≤ s) (hs : s ≤ p * lo) {W} (hX : theta_transformation_law X W) (h : theta_transformation_law (S.J.I (con_101 p s)) W) :
    s * has_line_deriv_at_pairing X W ≤ has_line_deriv_at_pairing (S.J.I (con_101 p s)) W := by
  have := (S.lower s hs).pairing_le_of_theta_law (theta_transformation_smul_left hX _) h
  rwa [line_deriv_pairing_smul_left, Real.coe_toNNReal _ h0] at this

theorem inverse_pairing_difference_le {δ t : ℝ} (hδ : δ ∈ Ioo 0 (lo / 2)) (ht : t ∈ Icc lo (p * lo)) {ψ} (hψ : SmallRangeSequence S.n ψ)
    (hs : ∀ᵐ x ∂S.n, ψ x ≠ 0 → x ∈ Ioc (t - δ) t) :
    has_line_deriv_at_pairing X (S.J.I ψ) - has_line_deriv_at_pairing (S.J.I fun x => x⁻¹) (S.J.I ψ) ≤ (lo / 2 * lo)⁻¹ * δ * ∫ x, ψ x ∂S.n := by
  have hz := S.small_range_inverse hlo
  have hs0 : lo / 2 < t - δ := by linarith [hδ.2, ht.1]
  have hs1 : 0 < t - δ := by linarith
  have h₁ := S.scaled_pairing_le_theta hs1.le (by linarith [hδ.1, ht.2]) (S.base hψ).symm (S.J.compat (power_series_small_range _) hψ)
  rw [← le_inv_mul_iff₀ hs1, S.J.matrix_family_bilinear_form (power_series_small_range _) hψ, ← integral_const_mul] at h₁
  have i₁ := ((power_series_small_range (n := S.n) (p := p) (t - δ)).int_101 hψ).const_mul (t - δ)⁻¹
  refine (sub_le_sub_right h₁ _).trans ?_
  rw [S.J.matrix_family_bilinear_form hz hψ, ← integral_sub i₁ (hz.int_101 hψ), ← integral_const_mul]
  refine integral_mono_ae (i₁.sub (hz.int_101 hψ)) (hψ.integrable_comp_measurable.const_mul _) ?_
  filter_upwards [hs, S.supp, hψ.2] with x h₁ h₂ h₃
  by_cases h0 : ψ x = 0
  · simp [h0]
  obtain ⟨h₄, h₅⟩ := h₁ h0
  have hx0 := hlo.trans_le h₂.1
  rw [con_101, ite_eq_right h₄.not_ge, one_mul, ← sub_mul]
  refine mul_le_mul_of_nonneg_right ?_ h₃
  rw [inv_sub_inv hs1.ne' hx0.ne', inv_mul_eq_div]
  exact div_le_div₀ hδ.1.le (by linarith) (by positivity) (mul_le_mul hs0.le h₂.1 hlo.le hs1.le)

theorem inversion_equivalence : Eqv (S.J.I fun x => x⁻¹) X := by
  have hz := S.small_range_inverse hlo
  have a₁ : SmallRangeSequence S.n fun _ => 1 := .const zero_le_one
  have h₁ := global_bound_of_local_subadditive (le_mul_of_difference_bound hlo) (half_pos hlo) S.supp
    (fun ψ => has_line_deriv_at_pairing X (S.J.I ψ) - has_line_deriv_at_pairing (S.J.I fun x => x⁻¹) (S.J.I ψ)) (fun φ ψ χ hφ hψ hχ h => by
      have hs := S.J.integral_relation_of_ae_add hφ hψ hχ (.of_forall h)
      have h₂ := line_derivative_pairing_add hs (S.base hφ) (S.base hψ)
      have h₃ := line_derivative_pairing_add hs (S.J.compat hφ hz) (S.J.compat hψ hz)
      linarith) (fun δ hδ t ht ψ hψ hs => S.inverse_pairing_difference_le hlo hδ ht hψ hs) a₁
  obtain ⟨O, hO⟩ := S.inverse_preserves_integral_unimodularity hlo
  have h_loc_24491 : ∀ {ψ}, SmallRangeSequence S.n ψ → theta_transformation_law O (S.J.I ψ) := fun hψ => hO.theta_law_of_scalar_retraction_1 (S.J.compat hz hψ) (S.base hψ).symm
  have h₂ := hO.has_line_deriv_at_pairing (S.J.compat hz a₁) (h_loc_24491 a₁)
  have h₃ := S.scaled_pairing_le_theta (half_pos hlo).le ((half_le_self hlo.le).trans (le_mul_of_difference_bound hlo)) (theta_law_of_scalar_retraction hO)
    (h_loc_24491 (power_series_small_range _)).symm
  have h₄ : Eqv (S.J.I (con_101 p (lo / 2))) (S.J.I fun _ => 1) := S.J.map_sub_sum_zsmul a₁ (power_series_small_range _) (S.supp.mono fun x hx => by
    rw [con_101, ite_eq_right ((half_lt_self hlo).trans_le hx.1).not_ge])
  rw [pairing_congr h₄ (valuation_transfer_equiv_refl O), pairing_comm_1 (S.J.I _) O] at h₃
  have h₅ : has_line_deriv_at_pairing X O ≤ 0 := by
    by_contra h
    linarith [mul_pos (half_pos hlo) (not_le.1 h)]
  have h₆ := hO.has_line_deriv_at_pairing hO.1 (theta_transformation_refl O)
  have h₇ := equiv_zero_of_nonpos_pairing (h_loc_24491 hz) (by linarith [hO.1.line_derivative_pairing_nonnegative])
  exact scalar_retraction_unique_up_to_equiv (scalar_retraction_zero (theta_transformation_refl _)) (scalar_retraction_family_congr hO (valuation_transfer_equiv_refl _) h₇ (valuation_transfer_equiv_refl _))

end Ari_102.PrimeLocalAnalysis.LocalIntegration_2.Spec
