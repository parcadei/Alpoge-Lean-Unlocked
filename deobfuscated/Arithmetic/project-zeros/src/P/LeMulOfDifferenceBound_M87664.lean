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
theorem le_mul_of_difference_bound : lo ≤ p * lo :=
  le_mul_of_one_le_left hlo.le (by exact_mod_cast (Fact.out : p.Prime).one_le)

theorem small_range_inverse : SmallRangeSequence S.n fun x => x⁻¹ := by
  refine .bounded_size_of_computable_majorant measurable_inv lo⁻¹ ?_
  filter_upwards [S.supp] with x hx
  exact ⟨inv_nonneg.2 (hlo.trans_le hx.1).le, inv_anti₀ hlo hx.1⟩

theorem pairing_difference_half_bound {δ t : ℝ} (ht : t ∈ Icc lo (p * lo)) {ψ} (hψ : SmallRangeSequence S.n ψ)
    (hs : ∀ᵐ x ∂S.n, ψ x ≠ 0 → x ∈ Ioc (t - δ) t) :
    compatible_submonoid X (S.J.I fun x => x⁻¹) (S.J.I ψ) - (has_line_deriv_at_pairing X (S.J.I ψ) - has_line_deriv_at_pairing (S.J.I fun x => x⁻¹) (S.J.I ψ)) / 2
      ≤ (lo ^ 2)⁻¹ * δ * ∫ x, ψ x ∂S.n := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have exc_101 := hlo.trans_le ht.1
  set c : ℝ≥0 := (p * t).toNNReal⁻¹
  have hc : (c : ℝ) = (p * t)⁻¹ := by simp [c, (mul_pos hp exc_101).le]
  have exists_ad_nilpotent_eigenvector_of_row_pairings : (p * t)⁻¹ * p = t⁻¹ := by field_simp
  have subring_mem_of_generators := (power_series_small_range (n := S.n) (p := p) t).smul c
  have level_integer_value := small_range_inverse S hlo
  have complex_structure_intertwine := level_integer_value.fg_adjoin_and_is_transcendence_basis subring_mem_of_generators (by
    filter_upwards [S.supp] with x hx
    have hx0 := hlo.trans_le hx.1
    simp only [hc, con_101]
    split_ifs with h
    · rw [exists_ad_nilpotent_eigenvector_of_row_pairings]; exact inv_anti₀ hx0 h
    · rw [mul_one]; exact inv_anti₀ hx0 (hx.2.trans (by nlinarith [ht.1])))
  obtain ⟨D, hD⟩ : Le (S.J.I fun x => c * con_101 p t x) X := by
    refine ((S.upper t ht.1).smul c).congr
      (eqv_symm (S.J.frame_smul_equiv c (power_series_small_range t) subring_mem_of_generators (.of_forall fun _ => rfl))) ?_
    simpa only [EquivariantVectorCovectorFamily.smul_smul_1, c, EquivariantVectorCovectorFamily.one_smul_family,
      inv_mul_cancel₀ (by simp [mul_pos hp exc_101] : (p * t).toNNReal ≠ 0)] using valuation_transfer_equiv_refl X
  have key := pairing_difference_identity hD (S.J.integral_relation_of_ae_add subring_mem_of_generators complex_structure_intertwine level_integer_value (.of_forall fun x => by ring)) (S.base level_integer_value).symm
    (S.J.compat subring_mem_of_generators hψ) (S.base hψ).symm (S.J.compat level_integer_value hψ)
  rw [S.J.matrix_family_bilinear_form complex_structure_intertwine hψ] at key
  have hI := integral_mono_ae (complex_structure_intertwine.int_101 hψ) (hψ.integrable_comp_measurable.const_mul ((lo ^ 2)⁻¹ * δ)) (by
    filter_upwards [S.supp, hs, hψ.2] with x hx hxs hx0
    rcases eq_or_ne (ψ x) 0 with h | h
    · simp [h]
    obtain ⟨h1, h2⟩ := hxs h
    have hx' := hlo.trans_le hx.1
    refine mul_le_mul_of_nonneg_right ?_ hx0
    simp only [hc, con_101, h2, ↓reduceIte]
    rw [exists_ad_nilpotent_eigenvector_of_row_pairings, inv_sub_inv hx'.ne' exc_101.ne', div_le_iff₀ (by positivity)]
    have h4 : 1 ≤ (lo ^ 2)⁻¹ * (x * t) := by
      rw [← div_eq_inv_mul, one_le_div (by positivity)]; nlinarith [hx.1, ht.1]
    nlinarith [mul_le_mul_of_nonneg_left h4 (show 0 ≤ δ by linarith)])
  rw [integral_const_mul] at hI
  linarith

theorem inverse_preserves_integral_unimodularity : Le (S.J.I fun x => x⁻¹) X := by
  have level_integer_value := small_range_inverse S hlo
  have hF := global_bound_of_local_subadditive (le_mul_of_difference_bound hlo) one_pos S.supp
    (fun φ => compatible_submonoid X (S.J.I fun x => x⁻¹) (S.J.I φ) -
      (has_line_deriv_at_pairing X (S.J.I φ) - has_line_deriv_at_pairing (S.J.I fun x => x⁻¹) (S.J.I φ)) / 2)
    (fun φ ψ χ hφ hψ hχ h => by
      have hs := S.J.integral_relation_of_ae_add hφ hψ hχ (.of_forall h)
      linarith [compatible_submonoid_subadditive_1 hs X (S.J.I fun x => x⁻¹), line_derivative_pairing_add hs (S.base hφ) (S.base hψ),
        line_derivative_pairing_add hs (S.J.compat hφ level_integer_value) (S.J.compat hψ level_integer_value)])
    (fun δ _ t ht φ hφ hs => pairing_difference_half_bound S hlo ht hφ hs) level_integer_value
  beta_reduce at hF
  exact le_of_pairing_gap (S.base level_integer_value) (by linarith)

omit hlo in
theorem scaled_pairing_le_theta {s : ℝ} (h0 : 0 ≤ s) (hs : s ≤ p * lo) {W} (hX : theta_transformation_law X W)
    (h : theta_transformation_law (S.J.I (con_101 p s)) W) :
    s * has_line_deriv_at_pairing X W ≤ has_line_deriv_at_pairing (S.J.I (con_101 p s)) W := by
  have := (S.lower s hs).pairing_le_of_theta_law (theta_transformation_smul_left hX _) h
  rwa [line_deriv_pairing_smul_left, Real.coe_toNNReal _ h0] at this

theorem inverse_pairing_difference_le {δ t : ℝ} (hδ : δ ∈ Ioo 0 (lo / 2)) (ht : t ∈ Icc lo (p * lo)) {ψ}
    (hψ : SmallRangeSequence S.n ψ) (hs : ∀ᵐ x ∂S.n, ψ x ≠ 0 → x ∈ Ioc (t - δ) t) :
    has_line_deriv_at_pairing X (S.J.I ψ) - has_line_deriv_at_pairing (S.J.I fun x => x⁻¹) (S.J.I ψ) ≤ (lo / 2 * lo)⁻¹ * δ * ∫ x, ψ x ∂S.n := by
  have hs0 : lo / 2 < t - δ := by linarith [ht.1, hδ.2]
  have subring_mem_of_generators := power_series_small_range (n := S.n) (p := p) (t - δ)
  have level_integer_value := small_range_inverse S hlo
  have h1 := scaled_pairing_le_theta S (by linarith) (by linarith [ht.2, hδ.1])
    (S.base hψ).symm (S.J.compat subring_mem_of_generators hψ)
  have e1 : ∫ x, con_101 p (t - δ) x * ψ x ∂S.n = ∫ x, ψ x ∂S.n := integral_congr_ae (by
    filter_upwards [hs] with x hx
    rcases eq_or_ne (ψ x) 0 with h | h
    · simp [h]
    · simp [con_101, not_le.2 (hx h).1])
  rw [S.J.matrix_family_bilinear_form subring_mem_of_generators hψ, e1] at h1
  have h2 := (le_inv_mul_iff₀ (by linarith)).2 h1
  have hI := integral_mono_ae ((hψ.integrable_comp_measurable.const_mul (t - δ)⁻¹).sub (level_integer_value.int_101 hψ))
    (hψ.integrable_comp_measurable.const_mul ((lo / 2 * lo)⁻¹ * δ)) (by
    filter_upwards [S.supp, hs, hψ.2] with x hx hxs hx0
    rcases eq_or_ne (ψ x) 0 with h | h
    · simp [h]
    obtain ⟨h3, h4⟩ := hxs h
    have hx' := hlo.trans_le hx.1
    rw [Pi.sub_apply, ← sub_mul]
    refine mul_le_mul_of_nonneg_right ?_ hx0
    rw [inv_sub_inv (by linarith) hx'.ne', div_le_iff₀ (by nlinarith)]
    have h5 : 1 ≤ (lo / 2 * lo)⁻¹ * ((t - δ) * x) := by
      rw [← div_eq_inv_mul, one_le_div (by positivity)]; nlinarith [hx.1]
    nlinarith [mul_le_mul_of_nonneg_left h5 hδ.1.le])
  simp only [Pi.sub_apply] at hI
  rw [integral_sub (hψ.integrable_comp_measurable.const_mul _) (level_integer_value.int_101 hψ), integral_const_mul,
    integral_const_mul] at hI
  rw [S.J.matrix_family_bilinear_form level_integer_value hψ]
  linarith

theorem inversion_equivalence : Eqv (S.J.I fun x => x⁻¹) X := by
  have level_integer_value := small_range_inverse S hlo
  have h2 : (0 : ℝ) < lo / 2 := by linarith
  have subring_mem_of_generators := power_series_small_range (n := S.n) (p := p) (lo / 2)
  obtain ⟨O, hO⟩ := inverse_preserves_integral_unimodularity S hlo
  have hF := global_bound_of_local_subadditive (le_mul_of_difference_bound hlo) h2 S.supp
    (fun φ => has_line_deriv_at_pairing X (S.J.I φ) - has_line_deriv_at_pairing (S.J.I fun x => x⁻¹) (S.J.I φ))
    (fun φ ψ χ hφ hψ hχ h => by
      have hs := S.J.integral_relation_of_ae_add hφ hψ hχ (.of_forall h)
      linarith [line_derivative_pairing_add hs (S.base hφ) (S.base hψ),
        line_derivative_pairing_add hs (S.J.compat hφ level_integer_value) (S.J.compat hψ level_integer_value)])
    (fun δ hδ t ht φ hφ hs => inverse_pairing_difference_le S hlo hδ ht hφ hs) subring_mem_of_generators
  beta_reduce at hF
  have h_loc_8148 := S.J.compat level_integer_value subring_mem_of_generators
  have h_loc_12228 := hO.theta_law_of_scalar_retraction_1 h_loc_8148 (S.base subring_mem_of_generators).symm
  have h_loc_3497 := theta_law_of_scalar_retraction hO
  have h1 := scaled_pairing_le_theta S h2.le (by linarith [le_mul_of_difference_bound (p := p) hlo]) h_loc_3497 h_loc_12228.symm
  have h4 : has_line_deriv_at_pairing X O ≤ 0 := by nlinarith [hO.has_line_deriv_at_pairing h_loc_8148 h_loc_12228, pairing_comm_1 (S.J.I (con_101 p (lo / 2))) O]
  refine equivalent_of_pairing_bound (S.base level_integer_value) ?_
  linarith [hO.has_line_deriv_at_pairing (S.base level_integer_value) h_loc_3497.symm, hO.has_line_deriv_at_pairing (theta_transformation_refl (S.J.I fun x => x⁻¹)) hO.1.symm,
    hO.has_line_deriv_at_pairing hO.1 (theta_transformation_refl O),
    hO.1.line_derivative_pairing_nonnegative, pairing_comm_1 (S.J.I fun x => x⁻¹) X, pairing_comm_1 O (S.J.I fun x => x⁻¹), pairing_comm_1 O X]

end Ari_102.PrimeLocalAnalysis.LocalIntegration_2.Spec
