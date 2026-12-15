module

public import P.CombineResidueCoordinatesSpec_M58629
public import P.ResidueCellEstimate_M85243
public import P.RationalUltrascale_M24752
public import P.LocalExponentSumSubCorrection_M52190
public import P.PrimeUltrascaleBounds_M93821
public import P.ExistsMeasureScaleThreshold_M71258
public import P.InvariantPairIntegerShift_M42987
public import P.ExistsUniformWeightPowerBound_M38826
public import P.EventuallyNormSubFderivLeSecondVariabl_M94378

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm.ResidueMeasures_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.BlockNormalForm

theorem exists_residue_scale_threshold_1 (hS : galois_field_measure_condition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_arg_11590 σ : Type} [Fintype Pl] [Fintype h_arg_11590] [Fintype σ] [DecidableEq σ] (e : endpoint_order_condition Pl h_arg_11590 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimeUltrascaleBounds c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.InvariantPairApproximation sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
      ∀ Z : characteristic_locus → Box N, siegel_uniformization_1 Z →
        |isi_100 ((box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) u N).Y Z) ^ 2 - stage_measure_bound sc.n st| ≤ (sc.T ^ c₁)⁻¹ := by
  obtain ⟨valuation_det_le_of_span, hb⟩ := exists_measure_scale_threshold_1 hS (c₁ + 2)
  refine ⟨max valuation_det_le_of_span (c₁ + 4), ?_⟩
  intro c hc w sc g hR hG Pl h_arg_11590 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC J u hu Z int_109
  have hT : 100 ≤ sc.T := sc.hundred_le_thirtieth_power
  have adj_101 : 0 < sc.T := by linarith
  have he0 : 0 < sc.e := sc.ramification_index_pos
  set t : ℝ := (sc.T ^ c₁)⁻¹ with ht
  have exc_101 : 0 < t := by positivity
  have hee : sc.e * sc.T ^ 4 ≤ t := by
    have h1 : sc.e ≤ (sc.T ^ c)⁻¹ := hR.1.1
    have h2 : sc.T ^ (c₁ + 4) ≤ sc.T ^ c := pow_le_pow_right₀ (by linarith) (by omega)
    have h3 : (sc.T ^ c)⁻¹ ≤ (sc.T ^ (c₁ + 4))⁻¹ := inv_anti₀ (by positivity) h2
    have h5 : (sc.T ^ (c₁ + 4))⁻¹ * sc.T ^ 4 = t := by rw [ht, pow_add]; field_simp
    calc sc.e * sc.T ^ 4 ≤ (sc.T ^ (c₁ + 4))⁻¹ * sc.T ^ 4 :=
          mul_le_mul_of_nonneg_right (h1.trans h3) (by positivity)
      _ = t := h5
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have h_loc_25005 : (Fintype.card σ : ℝ) ≤ sc.T := by
    refine hC.card_le.trans ?_
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
      _ = sc.T := Real.rpow_one _
  obtain ⟨B', hB', h_mem_481⟩ := exists_independent_subset_rank_bound (Box Q) int_109.1
  have hP : siegel_uniformization_1 (exi_114 B' Z) := uniform_pair_iff.2 ⟨hB', int_109, h_mem_481⟩
  have hd := hb c (le_of_max_le_left hc) w sc g hR hG e st m l L q₀ N Q H hC J u hu B' Z hP
  set h := (siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) u).Y (fun o => combine_residue_families_1 (B' o) (Z o)) with hh
  set cc := (box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) u N).Y Z with hcc
  set F := witt_lift_matrix_condition w.A.toNormalizedMeasureAction B' with hF
  have hV : siegel_uniformization_1 (fun o => combine_residue_families_1 (B' o) (Z o)) :=
    FiniteIndexData.uniformization_comp_1 combine_residue_coordinates_spec (exi_114 B' Z) hP
  have h_loc_11213 := MeasuredFamilySize.invariant_pair_integer_shift e J u _ hV
  have hcF : matrix_family_bilinear_form cc F = 0 := (bilinear_pair_of_indep h_mem_481.symm ((box_siegel_family_1 e (fun α => (J α).toEquivariantApproximation.toInv_100) u N).fix Z int_109)).2
  have nor_101 : isi_100 (cc ⊞₂ F) ^ 2 = isi_100 cc ^ 2 + isi_100 F ^ 2 := by rw [norm_add_sq_1, hcF]; ring
  have h_loc_110 : isi_100 (h ⊞₂ F) ^ 2 = isi_100 h ^ 2 + isi_100 F ^ 2 + 2 * matrix_family_bilinear_form h F := norm_add_sq_1 h F
  have h_loc_24427 : matrix_family_bilinear_form F (cc ⊞₂ F) = isi_100 F ^ 2 := by
    have h1 := dist_sq_eq_symm_integral F (cc ⊞₂ F)
    have h2 : dist F (cc ⊞₂ F) = isi_100 cc := by rw [binary_sum_comm]; exact dist_add_right_1 F cc
    rw [h2, nor_101] at h1; linarith
  have h_loc_13769 : matrix_family_bilinear_form F (h ⊞₂ F) = isi_100 F ^ 2 + matrix_family_bilinear_form h F := by
    have h1 := dist_sq_eq_symm_integral F (h ⊞₂ F)
    have h2 : dist F (h ⊞₂ F) = isi_100 h := by rw [binary_sum_comm]; exact dist_add_right_1 F h
    rw [h2, h_loc_110] at h1; linarith
  have dimension_eq_1 : isi_100 F ^ 2 ≤ sc.T ^ 2 := by
    rw [hF, local_value_sq_eq hB'.1, siegel_uniformization_1.H hB', Fintype.card_pi]
    simp only [ZMod.card]
    push_cast
    rw [Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α)))]
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => hC.pointwise_pos α
      _ = Fintype.card σ * (sc.T / 100) := by simp
      _ ≤ sc.T * (sc.T / 100) := by gcongr
      _ ≤ sc.T ^ 2 := by nlinarith
  have eq_zero_of_rat_mul_integral : 0 ≤ isi_100 F := matrix_norm_nonneg F
  have h_loc_21738 : isi_100 F ≤ sc.T := by nlinarith
  have h_loc_3952 : ∀ α, profile_comparison sc.n (st α) (st α) ≤ 5 * sc.T := by
    intro α
    obtain ⟨E, hE, -⟩ := exists_independent_subset_rank_bound (ZMod (Q α)) int_109.1
    have h1 := (J α).abs_sq_sub_profile_le w hE
    have h2 := (J α).exists_uniform_weight_power_bound w hE
    have h3 : isi_100 ((J α).Y E) ^ 2 ≤ 4 * sc.T := by
      have h5 := pow_le_pow_left₀ (matrix_norm_nonneg _) h2 2
      rw [mul_pow, Real.sq_sqrt adj_101.le] at h5
      linarith
    have h4 : 100 * sc.e * sc.T ≤ sc.T := by
      have : sc.e * sc.T ^ 4 ≤ 1 := hee.trans (by rw [ht]; exact inv_le_one_of_one_le₀ (one_le_pow₀ pol_110))
      have integral_base_eq : 100 ≤ sc.T ^ 4 := le_trans hT (le_self_pow₀ pol_110 (by norm_num))
      have h_loc_18083 : 100 * sc.e ≤ 1 := by nlinarith
      nlinarith
    have := (abs_le.1 h1).1
    linarith
  have hS : stage_measure_bound sc.n st ≤ 5 * sc.T ^ 2 := by
    unfold stage_measure_bound
    calc ∑ α, profile_comparison sc.n (st α) (st α) ≤ ∑ _α : σ, 5 * sc.T := Finset.sum_le_sum fun α _ => h_loc_3952 α
      _ = Fintype.card σ * (5 * sc.T) := by simp
      _ ≤ sc.T * (5 * sc.T) := by gcongr
      _ = 5 * sc.T ^ 2 := by ring
  have number_field_polynomial_4 : (Fintype.card σ : ℝ) * (100 * sc.e * sc.T) ≤ t / 100 := by
    have h1 : (Fintype.card σ : ℝ) * (100 * sc.e * sc.T) ≤ sc.T * (100 * sc.e * sc.T) := by gcongr
    have h2 : sc.T * (100 * sc.e * sc.T) * sc.T ^ 2 ≤ 100 * t := by
      have : sc.T * (100 * sc.e * sc.T) * sc.T ^ 2 = 100 * (sc.e * sc.T ^ 4) := by ring
      rw [this]; linarith
    have h3 : 100 * 100 ≤ sc.T ^ 2 := by rw [sq]; exact mul_le_mul hT hT (by norm_num) (by linarith)
    have h0 : 0 ≤ sc.T * (100 * sc.e * sc.T) := by positivity
    have h4 := mul_le_mul_of_nonneg_left h3 h0
    linarith
  set o : ℝ := (sc.T ^ (c₁ + 2))⁻¹ with ho
  have h_le_8337 : o * sc.T ^ 2 = t := by
    rw [ho, ht, pow_add]; field_simp
  have h_le_1001 : 0 ≤ o := by positivity
  have hip : |matrix_family_bilinear_form h F| ≤ isi_100 F * o := by
    have h1 := pairing_sub_profile_bound F (h ⊞₂ F) (cc ⊞₂ F)
    rw [h_loc_13769, h_loc_24427] at h1
    have h2 : isi_100 F * dist (h ⊞₂ F) (cc ⊞₂ F) ≤ isi_100 F * o := mul_le_mul_of_nonneg_left hd eq_zero_of_rat_mul_integral
    simp only [add_sub_cancel_left] at h1
    exact h1.trans h2
  have hab : |isi_100 (h ⊞₂ F) - isi_100 (cc ⊞₂ F)| ≤ o :=
    (abs_dist_sub_le (h ⊞₂ F) (cc ⊞₂ F) 0).trans hd
  have hy := abs_le.1 h_loc_11213
  have h_loc_12072 := abs_le.1 hip
  have analytic_polynomial_condition_of_special_linear : 0 ≤ isi_100 (h ⊞₂ F) := matrix_norm_nonneg _
  have ha0 : 0 ≤ isi_100 (cc ⊞₂ F) := matrix_norm_nonneg _
  have h_le_1058 : o ≤ 1 := by rw [ho]; exact inv_le_one_of_one_le₀ (one_le_pow₀ pol_110)
  have h_mem_2364 : isi_100 (h ⊞₂ F) ≤ 3 * sc.T := by
    have mem_base_of_mem_dvr_localizations : t ≤ 1 := by rw [ht]; exact inv_le_one_of_one_le₀ (one_le_pow₀ pol_110)
    have hpo : isi_100 F * o ≤ sc.T := by
      have := mul_le_mul h_loc_21738 h_le_1058 h_le_1001 (by linarith)
      linarith
    have h_loc_10516 : sc.T ≤ sc.T ^ 2 := le_self_pow₀ pol_110 (by norm_num)
    have : isi_100 (h ⊞₂ F) ^ 2 ≤ (3 * sc.T) ^ 2 := by
      rw [h_loc_110]
      have : (3 * sc.T) ^ 2 = 9 * sc.T ^ 2 := by ring
      rw [this]
      linarith [hy.2, h_loc_12072.2]
    exact (sq_le_sq₀ analytic_polynomial_condition_of_special_linear (by positivity)).1 this
  have h_loc_8588 := abs_le.1 hab
  have hsq : |isi_100 (cc ⊞₂ F) ^ 2 - isi_100 (h ⊞₂ F) ^ 2| ≤ o * (7 * sc.T) := by
    rw [show isi_100 (cc ⊞₂ F) ^ 2 - isi_100 (h ⊞₂ F) ^ 2 =
      (isi_100 (cc ⊞₂ F) - isi_100 (h ⊞₂ F)) * (isi_100 (cc ⊞₂ F) + isi_100 (h ⊞₂ F)) by ring, abs_mul]
    have h1 : |isi_100 (cc ⊞₂ F) - isi_100 (h ⊞₂ F)| ≤ o := by rw [abs_sub_comm]; exact hab
    have h2 : |isi_100 (cc ⊞₂ F) + isi_100 (h ⊞₂ F)| ≤ 7 * sc.T := by
      rw [abs_of_nonneg (by positivity)]; linarith [h_loc_8588.2, h_mem_2364, h_le_1058]
    exact mul_le_mul h1 h2 (abs_nonneg _) h_le_1001
  have h_loc_17512 := abs_le.1 hsq
  have hlo_102 : isi_100 cc ^ 2 - stage_measure_bound sc.n st =
      (isi_100 (cc ⊞₂ F) ^ 2 - isi_100 (h ⊞₂ F) ^ 2) + 2 * matrix_family_bilinear_form h F + (isi_100 h ^ 2 - stage_measure_bound sc.n st) := by
    rw [nor_101, h_loc_110]; ring
  have h_le_273 : o * (9 * sc.T) ≤ t * 9 / 100 := by
    have h1 : o * sc.T * 100 ≤ o * sc.T * sc.T := mul_le_mul_of_nonneg_left hT (by positivity)
    have h2 : o * sc.T * sc.T = t := by rw [← h_le_8337]; ring
    have h3 : o * (9 * sc.T) = 9 * (o * sc.T) := by ring
    linarith
  have hpo : isi_100 F * o ≤ sc.T * o := mul_le_mul_of_nonneg_right h_loc_21738 h_le_1001
  rw [abs_le, hlo_102]
  constructor <;> linarith [h_loc_17512.1, h_loc_17512.2, h_loc_12072.1, h_loc_12072.2, hy.1, hy.2]

end ExtendedRiemannHypothesis_1.BlockNormalForm.ResidueMeasures_1
