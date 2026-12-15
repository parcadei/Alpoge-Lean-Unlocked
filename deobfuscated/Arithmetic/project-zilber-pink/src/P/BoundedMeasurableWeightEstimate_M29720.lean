module
public import P.ErrorTransformIntegralIdentity_M76730
public import P.UniformizationProjectiveTransform_M86831

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

theorem bounded_measurable_weight_estimate {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} (c : Core W) (D : CommonMeasureFamily c.W') {k : ℕ}
    (hk : 3 ≤ k) (hkp : k ≤ p) {f : ℝ → ℝ≥0} (hf : measurable_bounded_on_fundamental_interval p f) {l δ : ℝ} (hl : 1 ≤ l) (hδ : 0 ≤ δ)
    (hfl : ∀ μ, (f μ : ℝ) ≤ l) (hfμ : ∀ μ, 0 ≤ μ → (f μ : ℝ) ≤ μ)
    (hsupp : ∀ μ, f μ ≠ 0 → μ ∈ Set.Icc 1 (2 * l)) (hf2 : ∫ μ, (f μ : ℝ) ^ 2 ∂rea_101 p ≤ 4 * l ^ 2)
    (h_loc_18716 : 4 * k * l * √(Real.log p) / p ≤ 1) {e₁ e₂ : characteristic_locus → ZMod p} (he : siegel_uniformization_1 (exi_114 e₁ e₂))
    (z : Fin k → W.M.F) (E' : weighted_atlas_transform.Data_1 W.M k) (hz : E'.z = z)
    (hg : ∀ v, E'.g v = cast_int_matrix _ !![1, ((v : ℕ) : ℤ); 0, 1])
    (bounded_specialize_integer_variables : ∀ v : Fin k, dist (z v) (c.exi_102 (D.indicator_transform_at_six f fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω)) ≤ δ)
    (Q : ℤ) (h : ℤ → W.M.F) (hQ : dist (h Q) ((E'.h W.mass).exi_113 ((Q : padic_matrix_set_transform p), 1)) ≤ 1)
    (wed_100 : ∀ v : Fin k, dist (h (-((v : ℕ) : ℤ))) ((E'.h W.mass).exi_113 (((-((v : ℕ) : ℤ) : ℤ) : padic_matrix_set_transform p), 1)) ≤ 1) :
    (∀ s ∈ insert Q ((Finset.univ : Finset (Fin k)).image fun v : Fin k => -((v : ℕ) : ℤ)),
      dist (h s) ((k : ℝ≥0) • c.exi_102 (D.indicator_transform_at_six (error_bound_transform k f) (fun ω => e₁ ω + (s : ZMod p) * e₂ ω) ⊞₂
        D.indicator_transform_at_six (f - error_bound_transform k f) e₂)) ≤ k * δ + 2) ∧
    ∑ v : Fin k, matrix_family_bilinear_form (z v) (h (-((v : ℕ) : ℤ))) - isi_100 (h Q) ^ 2 ≤
      k * (∫ μ in Set.Ico (1 : ℝ) p, (2 * (error_bound_transform k f μ : ℝ) - f μ)) + 20 * (k : ℝ) ^ 2 * (δ + 2) * (l + δ + 2) := by
  classical
  have hp3 : 3 ≤ p := le_trans hk hkp
  have val_151 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hf' : measurable_bounded_on_fundamental_interval p (error_bound_transform k f) := MeasuredLinearIndependence.measurable_bounded_error_transform k hf
  have hr : measurable_bounded_on_fundamental_interval p (f - error_bound_transform k f) := MeasuredLinearIndependence.measurable_bounded_sub_error_transform k hf
  have hm : D.m = rea_101 p := D.measure_eq_real_line hp3
  have h_loc_17868 : ∀ v : Fin k, (fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω) =
      fun ω => e₁ ω + (((-((v : ℕ) : ℤ)) : ℤ) : ZMod p) * e₂ ω := by
    intro v
    funext ω
    push_cast
    ring
  have h_loc_19040 : ∀ s : ℤ, dist ((E'.h W.mass).exi_113 ((s : padic_matrix_set_transform p), 1))
      ((k : ℝ≥0) • c.exi_102 (D.indicator_transform_at_six (error_bound_transform k f) (fun ω => e₁ ω + (s : ZMod p) * e₂ ω) ⊞₂
        D.indicator_transform_at_six (f - error_bound_transform k f) e₂)) ≤ k * δ + 1 := by
    intro s
    have h1 := matrix_transform_relation c hkp E' hg s fun v => D.indicator_transform_at_six f fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω
    rw [hz] at h1
    have hsum : ∑ v : Fin k, dist (z v) (c.exi_102 (D.indicator_transform_at_six f fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω)) ≤
        k * δ := by
      calc _ ≤ ∑ _v : Fin k, δ := Finset.sum_le_sum fun v _ => bounded_specialize_integer_variables v
        _ = k * δ := by simp
    have h_mem_277 : ∀ μ ∈ Set.Ico (1 : ℝ) p, (f μ : ℝ) ≤ μ := fun μ hμ => hfμ μ (by linarith [hμ.1])
    have h_mem_1289 : ∀ μ ∈ Set.Ico (1 : ℝ) p, 2 * l < μ → f μ = 0 := by
      intro μ _ hμ
      by_contra eva_108
      linarith [(hsupp μ eva_108).2]
    have h2 := supported_indicator_estimate D hk hkp hf h_mem_277 (show (0 : ℝ) ≤ 2 * l by linarith) h_mem_1289 he s
    have h3 : 2 * (k : ℝ) * (2 * l) * √(Real.log p) / p ≤ 1 := by
      have : 2 * (k : ℝ) * (2 * l) * √(Real.log p) / p = 4 * k * l * √(Real.log p) / p := by ring
      linarith
    have h4 : dist (c.exi_102 (int_109 p (polynomial_point_condition.prime_ideal_extension_step k)
          (fun v => D.indicator_transform_at_six f fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω) s))
        ((k : ℝ≥0) • c.exi_102 (D.indicator_transform_at_six (error_bound_transform k f) (fun ω => e₁ ω + (s : ZMod p) * e₂ ω) ⊞₂
          D.indicator_transform_at_six (f - error_bound_transform k f) e₂)) ≤ 1 := by
      rw [← c.map_nnreal_smul, c.coordinate_map_isometry.dist_eq]
      linarith
    linarith [dist_triangle ((E'.h W.mass).exi_113 ((s : padic_matrix_set_transform p), 1)) (c.exi_102 (int_109 p (polynomial_point_condition.prime_ideal_extension_step k)
          (fun v => D.indicator_transform_at_six f fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω) s))
        ((k : ℝ≥0) • c.exi_102 (D.indicator_transform_at_six (error_bound_transform k f) (fun ω => e₁ ω + (s : ZMod p) * e₂ ω) ⊞₂
          D.indicator_transform_at_six (f - error_bound_transform k f) e₂))]
  have h_loc_8553 : ∀ s ∈ insert Q ((Finset.univ : Finset (Fin k)).image fun v : Fin k => -((v : ℕ) : ℤ)),
      dist (h s) ((k : ℝ≥0) • c.exi_102 (D.indicator_transform_at_six (error_bound_transform k f) (fun ω => e₁ ω + (s : ZMod p) * e₂ ω) ⊞₂
        D.indicator_transform_at_six (f - error_bound_transform k f) e₂)) ≤ k * δ + 2 := by
    intro s hs
    rcases Finset.mem_insert.1 hs with h_le_313 | hs
    · rw [h_le_313]
      linarith [dist_triangle (h Q) ((E'.h W.mass).exi_113 ((Q : padic_matrix_set_transform p), 1))
        ((k : ℝ≥0) • c.exi_102 (D.indicator_transform_at_six (error_bound_transform k f) (fun ω => e₁ ω + (Q : ZMod p) * e₂ ω) ⊞₂
          D.indicator_transform_at_six (f - error_bound_transform k f) e₂)), h_loc_19040 Q]
    · obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hs
      linarith [wed_100 v, h_loc_19040 (-((v : ℕ) : ℤ)), dist_triangle (h (-((v : ℕ) : ℤ)))
        ((E'.h W.mass).exi_113 (((-((v : ℕ) : ℤ) : ℤ) : padic_matrix_set_transform p), 1))
        ((k : ℝ≥0) • c.exi_102 (D.indicator_transform_at_six (error_bound_transform k f) (fun ω => e₁ ω + (((-((v : ℕ) : ℤ)) : ℤ) : ZMod p) * e₂ ω) ⊞₂
          D.indicator_transform_at_six (f - error_bound_transform k f) e₂))]
  refine ⟨h_loc_8553, ?_⟩
  obtain ⟨T, h_arg_14208⟩ : ∃ T : ℤ → c.W'.M.F, ∀ s : ℤ,
      T s = D.indicator_transform_at_six (error_bound_transform k f) (fun ω => e₁ ω + (s : ZMod p) * e₂ ω) ⊞₂ D.indicator_transform_at_six (f - error_bound_transform k f) e₂ :=
    ⟨_, fun _ => rfl⟩
  simp only [← h_arg_14208] at h_loc_8553
  have hint : ∀ g : ℝ → ℝ≥0, Measurable g → (∀ μ, g μ ≤ f μ) →
      Integrable (fun μ => (g μ : ℝ) ^ 2) (rea_101 p) := by
    intro g hgm hgf
    refine Integrable.mono' (integrable_const (l ^ 2)) (hgm.coe_nnreal_real.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun μ => ?_)
    have h1 : (g μ : ℝ) ≤ f μ := by exact_mod_cast hgf μ
    have h0 : (0 : ℝ) ≤ g μ := (g μ).2
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    nlinarith [hfl μ]
  have ist_101 := hint _ hf'.1 (MeasuredLinearIndependence.profile_truncation_le k f)
  have ite_101 := hint _ hr.1 fun μ => (tsub_le_self : f μ - error_bound_transform k f μ ≤ f μ)
  have hsq : ∫ μ, (error_bound_transform k f μ : ℝ) ^ 2 ∂rea_101 p + ∫ μ, ((f - error_bound_transform k f) μ : ℝ) ^ 2 ∂rea_101 p ≤ 4 * l ^ 2 := by
    rw [← integral_add ist_101 ite_101]
    refine le_trans (integral_mono (ist_101.add ite_101) (hint f hf.1 fun _ => le_rfl) fun μ => ?_) hf2
    have lie_bracket_eq_zero_of_ne := MeasuredLinearIndependence.profile_truncation_le k f μ
    have h0 : (0 : ℝ) ≤ error_bound_transform k f μ := (error_bound_transform k f μ).2
    have h1 : (error_bound_transform k f μ : ℝ) ≤ f μ := by exact_mod_cast lie_bracket_eq_zero_of_ne
    simp only [Pi.add_apply, Pi.sub_apply, NNReal.coe_sub lie_bracket_eq_zero_of_ne]
    nlinarith
  have h_loc_2660 : ∀ s : ℤ, isi_100 (T s) ^ 2 =
      ∫ μ, (error_bound_transform k f μ : ℝ) ^ 2 ∂rea_101 p + ∫ μ, ((f - error_bound_transform k f) μ : ℝ) ^ 2 ∂rea_101 p := by
    intro s
    rw [h_arg_14208, PrimeMass.indicator_shear_add D he (s : ZMod p) hf' hr, hm]
  have h_le_4595 : ∀ s : ℤ, isi_100 (T s) ≤ 2 * l := by
    intro s
    have := h_loc_2660 s
    nlinarith [matrix_norm_nonneg (T s)]
  have h_le_6745 : ∀ v : Fin k, isi_100 (c.exi_102 (D.indicator_transform_at_six f fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω)) ≤ 2 * l := by
    intro v
    rw [(c.preserves_pairing_and_invariant _ 0).2, h_loc_17868 v]
    have key : isi_100 (D.indicator_transform_at_six f fun ω => e₁ ω + (((-((v : ℕ) : ℤ)) : ℤ) : ZMod p) * e₂ ω) ^ 2 ≤ 4 * l ^ 2 := by
      rw [← pairing_self_eq_norm_sq, D.independent_sum_matrix_estimate hf hf (PrimeMass.uniformization_projective_transform he ((((-((v : ℕ) : ℤ)) : ℤ) : ZMod p))).exists_level_three_translate, hm]
      calc ∫ μ, ((f μ : ℝ) * f μ) ∂rea_101 p = ∫ μ, (f μ : ℝ) ^ 2 ∂rea_101 p := by simp only [sq]
        _ ≤ 4 * l ^ 2 := hf2
    nlinarith [matrix_norm_nonneg (D.indicator_transform_at_six f fun ω => e₁ ω + (((-((v : ℕ) : ℤ)) : ℤ) : ZMod p) * e₂ ω)]
  have h_loc_13199 : ∀ v : Fin k, matrix_family_bilinear_form (c.exi_102 (D.indicator_transform_at_six f fun ω => e₁ ω - ((v : ℕ) : ZMod p) * e₂ ω))
      ((k : ℝ≥0) • c.exi_102 (T (-((v : ℕ) : ℤ)))) = k * ∫ μ, ((f μ : ℝ) * error_bound_transform k f μ) ∂rea_101 p := by
    intro v
    rw [matrix_family_bilinear_form_smul_right, (c.preserves_pairing_and_invariant _ _).1, h_loc_17868 v, h_arg_14208, PrimeMass.indicator_shear_pairing D he _ hf hf' hr, hm,
      NNReal.coe_natCast]
  have h_loc_24771 : isi_100 ((k : ℝ≥0) • c.exi_102 (T Q)) ^ 2 =
      (k : ℝ) ^ 2 * (∫ μ, (error_bound_transform k f μ : ℝ) ^ 2 ∂rea_101 p + ∫ μ, ((f - error_bound_transform k f) μ : ℝ) ^ 2 ∂rea_101 p) := by
    rw [gauss_valuation_smul, (c.preserves_pairing_and_invariant _ 0).2, mul_pow, h_loc_2660, NNReal.coe_natCast]
  have h_loc_15212 : ∀ s : ℤ, isi_100 ((k : ℝ≥0) • c.exi_102 (T s)) ≤ k * (2 * l) := by
    intro s
    rw [gauss_valuation_smul, (c.preserves_pairing_and_invariant _ 0).2, NNReal.coe_natCast]
    exact mul_le_mul_of_nonneg_left (h_le_4595 s) (by positivity)
  have gen : ∀ (adjoint_conjugate_bracket_coordinates hh X Y : W.M.F) (I : ℝ), matrix_family_bilinear_form X Y = I → dist adjoint_conjugate_bracket_coordinates X ≤ δ → dist hh Y ≤ k * δ + 2 →
      isi_100 X ≤ 2 * l → isi_100 Y ≤ k * (2 * l) →
      matrix_family_bilinear_form adjoint_conjugate_bracket_coordinates hh ≤ I + ((2 * l + δ) * (k * δ + 2) + k * (2 * l) * δ) := by
    intro adjoint_conjugate_bracket_coordinates hh X Y I hI h_loc_16777 h_le_5879 h_le_4228 h_loc_11504
    have e1 := pairing_sub_le_dist_mul_norm adjoint_conjugate_bracket_coordinates hh Y
    have e2 := pairing_sub_le_dist_mul_norm Y adjoint_conjugate_bracket_coordinates X
    rw [matrix_family_pairing_comm Y adjoint_conjugate_bracket_coordinates, matrix_family_pairing_comm Y X] at e2
    have hnz : isi_100 adjoint_conjugate_bracket_coordinates ≤ 2 * l + δ := by
      have : isi_100 adjoint_conjugate_bracket_coordinates ≤ isi_100 X + dist adjoint_conjugate_bracket_coordinates X := by
        unfold isi_100
        linarith [dist_triangle adjoint_conjugate_bracket_coordinates X 0]
      linarith
    have p1 : isi_100 adjoint_conjugate_bracket_coordinates * dist hh Y ≤ (2 * l + δ) * (k * δ + 2) :=
      mul_le_mul hnz h_le_5879 dist_nonneg (by linarith)
    have p2 : isi_100 Y * dist adjoint_conjugate_bracket_coordinates X ≤ k * (2 * l) * δ :=
      mul_le_mul h_loc_11504 h_loc_16777 dist_nonneg (by positivity)
    linarith
  have exists_field_endomorphism_of_stable_prime : ∀ hh Y : W.M.F, dist hh Y ≤ k * δ + 2 → isi_100 Y ≤ k * (2 * l) →
      isi_100 Y ^ 2 - isi_100 hh ^ 2 ≤ 2 * (k * δ + 2) * (k * (2 * l)) := by
    intro hh Y h_le_5879 h_loc_11504
    have ha := matrix_norm_nonneg Y
    have hb := matrix_norm_nonneg hh
    have ht : isi_100 Y - isi_100 hh ≤ k * δ + 2 := by
      have : isi_100 Y ≤ isi_100 hh + dist Y hh := by
        unfold isi_100
        linarith [dist_triangle Y hh 0]
      rw [dist_comm] at this
      linarith
    have bracket_quadratic_form_le := mul_le_mul_of_nonneg_left ht ha
    have definable_formula_exists_arrays := mul_le_mul_of_nonneg_left h_loc_11504 (by positivity : (0 : ℝ) ≤ 2 * (k * δ + 2))
    nlinarith [sq_nonneg (isi_100 Y - isi_100 hh)]
  have h_loc_10001 : ∀ v : Fin k, -((v : ℕ) : ℤ) ∈
      insert Q ((Finset.univ : Finset (Fin k)).image fun v : Fin k => -((v : ℕ) : ℤ)) :=
    fun v => Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ v))
  have h_loc_8207 : ∑ v : Fin k, matrix_family_bilinear_form (z v) (h (-((v : ℕ) : ℤ))) ≤
      ∑ _v : Fin k, (k * ∫ μ, ((f μ : ℝ) * error_bound_transform k f μ) ∂rea_101 p +
        ((2 * l + δ) * (k * δ + 2) + k * (2 * l) * δ)) :=
    Finset.sum_le_sum fun v _ =>
      gen _ _ _ _ _ (h_loc_13199 v) (bounded_specialize_integer_variables v) (h_loc_8553 _ (h_loc_10001 v)) (h_le_6745 v) (h_loc_15212 _)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h_loc_8207
  have h_loc_10099 := exists_field_endomorphism_of_stable_prime (h Q) _ (h_loc_8553 Q (Finset.mem_insert_self _ _)) (h_loc_15212 Q)
  rw [h_loc_24771] at h_loc_10099
  have h_loc_3952 := error_transform_integral_identity k hf
  have hnum : (k : ℝ) * ((2 * l + δ) * (k * δ + 2) + k * (2 * l) * δ) + 2 * (k * δ + 2) * (k * (2 * l)) ≤
      20 * (k : ℝ) ^ 2 * (δ + 2) * (l + δ + 2) := by
    have hA : (k : ℝ) * δ + 2 ≤ k * (δ + 2) := by nlinarith
    have bracket_quadratic_form_le : (k : ℝ) * (2 * l + δ) * (k * δ + 2) ≤ k * (2 * l + δ) * (k * (δ + 2)) :=
      mul_le_mul_of_nonneg_left hA (by positivity)
    have definable_formula_exists_arrays : (k * δ + 2) * (2 * (k * (2 * l))) ≤ (k * (δ + 2)) * (2 * (k * (2 * l))) :=
      mul_le_mul_of_nonneg_right hA (by positivity)
    have eva_104 : (2 * l + δ) * (δ + 2) + 2 * l * δ + 4 * l * (δ + 2) ≤ 20 * (δ + 2) * (l + δ + 2) := by
      nlinarith
    have definable_exists_finite_coefficient_data := mul_le_mul_of_nonneg_left eva_104 (sq_nonneg (k : ℝ))
    nlinarith
  linarith

end com_125
