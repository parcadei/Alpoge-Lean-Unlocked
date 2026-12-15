import Mathlib
import P.CubicSplittingHeightData_M33870
import P.ExistsAevalCompatibleSpecialization_M00242
import P.RealPlaceFactor_M01772
import P.ThetaSeriesLatticeTerm_M92631
import P.SummableAbsNormNegRpow_M86112
import P.ExistsCountableSubfieldContaining_M85741
import P.ThetaTermPlaceExpansion_M36828
import P.ContinuousOnWeightedTheta_M81346
import P.SummableThetaIntegrals_M30315

namespace Deduction_1

namespace graded_family_bound_2

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private theorem phase_mul_self (x : ℝ) : complex_phase_2 x * complex_phase_2 x = 1 := by
  unfold complex_phase_2; split_ifs <;> norm_num

private theorem real_place_product_mul_self_1 (A : Finset {v : InfinitePlace K // v.IsReal}) (x : K) :
    real_place_product A x * real_place_product A x = 1 := by
  unfold real_place_product
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun v _ ↦ phase_mul_self _

private theorem phase_mul_eq_abs (x : ℝ) : complex_phase_2 x * (x : ℂ) = ((|x| : ℝ) : ℂ) := by
  unfold complex_phase_2
  split_ifs with h
  · simp [abs_of_pos h]
  · rw [abs_of_nonpos (not_lt.mp h)]; push_cast; ring

private theorem real_place_factor_re (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ) :
    real_place_factor_2 K A (s.re : ℂ) = (((real_place_factor_2 K A s).re : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [real_place_factor_2]

private theorem norm_theta_term_eq_phase_mul (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ) (a : K)
    (t : ℝ) (ht : 0 < t) (y : logSpace K) :
    ((‖(t : ℂ) ^ (real_place_factor_2 K A s - 1) *
        (split_index_polynomial A y * theta_series_lattice_term A a (fun v ↦ t * log_place_coordinate y v))‖ : ℝ) : ℂ) =
      real_place_product A a * ((t : ℂ) ^ (real_place_factor_2 K A (s.re : ℂ) - 1) *
        (split_index_polynomial A y * theta_series_lattice_term A a (fun v ↦ t * log_place_coordinate y v))) := by
  have h1 : real_place_factor_2 K A (s.re : ℂ) - 1 = (((real_place_factor_2 K A s).re - 1 : ℝ) : ℂ) := by
    rw [real_place_factor_re]; push_cast; ring
  rw [h1, ← Complex.ofReal_cpow ht.le]
  simp only [split_index_polynomial, theta_series_lattice_term, norm_mul, norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_real,
    Complex.norm_exp, norm_prod, Complex.sub_re, Complex.one_re]
  have h2 : real_place_product A a * ∏ v ∈ A, ((embedding_of_isReal v.2 a : ℝ) : ℂ) =
      ((∏ v ∈ A, |embedding_of_isReal v.2 a| : ℝ) : ℂ) := by
    unfold real_place_product; rw [← Finset.prod_mul_distrib]; push_cast
    exact Finset.prod_congr rfl fun v _ ↦ phase_mul_eq_abs _
  rw [show ∀ (sg T U P E : ℂ), sg * (T * (U * (P * E))) = T * (U * ((sg * P) * E)) from
    fun _ _ _ _ _ ↦ by ring, h2]
  simp only [Real.norm_eq_abs, Real.abs_exp, Complex.neg_re, Complex.ofReal_re]
  push_cast
  ring

section
open scoped Classical

private theorem lintegral_theta_term_norm (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ)
    (hs : 0 < s.re) (a : K) (ha : a ≠ 0) :
    ∫⁻ p : ℝ × logSpace K, ‖(p.1 : ℂ) ^ (real_place_factor_2 K A s - 1) *
        (split_index_polynomial A p.2 * theta_series_lattice_term A a (fun v ↦ p.1 * log_place_coordinate p.2 v))‖ₑ
        ∂((volume.restrict (Set.Ioi 0)).prod volume) =
      ‖((Module.finrank ℚ K * 2 ^ rank K : ℝ) : ℂ)⁻¹ * real_place_factor_3 A (s.re : ℂ)‖ₑ *
        ENNReal.ofReal ((|Algebra.norm ℚ a| : ℝ) ^ (-s.re)) := by
  have hI := (theta_term_place_expansion A s hs a ha).1
  have h_loc_723 := (theta_term_place_expansion A (s.re : ℂ) (by simpa using hs) a ha).2
  rw [← ofReal_integral_norm_eq_lintegral_enorm hI]
  have hμ : (volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure (logSpace K)) =
      (volume.prod volume).restrict (Set.Ioi 0 ×ˢ Set.univ) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hae : ∀ᵐ p : ℝ × logSpace K ∂((volume.restrict (Set.Ioi 0)).prod volume),
      ((‖(p.1 : ℂ) ^ (real_place_factor_2 K A s - 1) *
        (split_index_polynomial A p.2 * theta_series_lattice_term A a (fun v ↦ p.1 * log_place_coordinate p.2 v))‖ : ℝ) : ℂ) =
      real_place_product A a * ((p.1 : ℂ) ^ (real_place_factor_2 K A (s.re : ℂ) - 1) *
        (split_index_polynomial A p.2 * theta_series_lattice_term A a (fun v ↦ p.1 * log_place_coordinate p.2 v))) := by
    rw [hμ]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)] with p hp
    exact norm_theta_term_eq_phase_mul A s a p.1 hp.1 p.2
  have hc : ((∫ p : ℝ × logSpace K, ‖(p.1 : ℂ) ^ (real_place_factor_2 K A s - 1) *
        (split_index_polynomial A p.2 * theta_series_lattice_term A a (fun v ↦ p.1 * log_place_coordinate p.2 v))‖
        ∂((volume.restrict (Set.Ioi 0)).prod volume) : ℝ) : ℂ) =
      ((Module.finrank ℚ K * 2 ^ rank K : ℝ) : ℂ)⁻¹ * real_place_factor_3 A (s.re : ℂ) *
        ((|Algebra.norm ℚ a| : ℝ) : ℂ) ^ (-(s.re : ℂ)) := by
    rw [← integral_complex_ofReal, integral_congr_ae hae, integral_const_mul, h_loc_723]
    linear_combination (((Module.finrank ℚ K * 2 ^ rank K : ℝ) : ℂ)⁻¹ * real_place_factor_3 A (s.re : ℂ) *
        ((|Algebra.norm ℚ a| : ℝ) : ℂ) ^ (-(s.re : ℂ))) * real_place_product_mul_self_1 A a
  have hnn : 0 ≤ ∫ p : ℝ × logSpace K, ‖(p.1 : ℂ) ^ (real_place_factor_2 K A s - 1) *
        (split_index_polynomial A p.2 * theta_series_lattice_term A a (fun v ↦ p.1 * log_place_coordinate p.2 v))‖
        ∂((volume.restrict (Set.Ioi 0)).prod volume) := integral_nonneg fun _ ↦ norm_nonneg _
  rw [← abs_of_nonneg hnn, ← Real.norm_eq_abs, ← Complex.norm_real, hc, ofReal_norm, enorm_mul,
    ← Complex.ofReal_neg, ← Complex.ofReal_cpow (abs_nonneg _)]
  congr 1
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]

end

private theorem measurable_theta_product (A : Finset {v : InfinitePlace K // v.IsReal}) (b : K) :
    Continuous (fun p : ℝ × logSpace K ↦
      split_index_polynomial A p.2 * theta_series_lattice_term A b (fun v ↦ p.1 * log_place_coordinate p.2 v)) := by
  have hl := continuous_log_place_coordinate (K := K)
  unfold split_index_polynomial theta_series_lattice_term log_place_coordinate
  fun_prop

private theorem theta_series_expansion (A : Finset {v : InfinitePlace K // v.IsReal}) (c : ℂ) (b : K) :
    Measurable (fun p : ℝ × logSpace K ↦ (p.1 : ℂ) ^ c *
      (split_index_polynomial A p.2 * theta_series_lattice_term A b (fun v ↦ p.1 * log_place_coordinate p.2 v))) :=
  ((Complex.measurable_ofReal.comp measurable_fst).pow_const c).mul
    (measurable_theta_product A b).measurable

private instance countable_number_field_1 : Countable K :=
  (Module.finBasis ℚ K).equivFun.injective.countable

private theorem ne_zero_of_mem_fundamental_cone (x : K) (hx : mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K) :
    x ≠ 0 := by
  rintro rfl
  have := mixedEmbedding.fundamentalCone.norm_pos_of_mem hx
  simp at this

theorem unit_equivariant_sum_formula (S : FractionalIdeal (𝓞 K)⁰ K) (hS : S ≠ 0) (w : K → ℂ)
    (B : ℝ) (hw : ∀ a, ‖w a‖ ≤ B) (A : Finset {v : InfinitePlace K // v.IsReal})
    (hunit : ∀ (ε : (𝓞 K)ˣ), ∀ a ∈ S, w ((ε : K) * a) * real_place_product A ((ε : 𝓞 K) : K) = w a)
    (s : ℂ) (hs : 1 < s.re) :
    MellinConvergent (fun t ↦ weighted_archimedean_sum (S : Set K) w A t - real_place_factor_1 K w A) (real_place_factor_2 K A s) ∧
    mellin (fun t ↦ weighted_archimedean_sum (S : Set K) w A t - real_place_factor_1 K w A) (real_place_factor_2 K A s) =
      ((Module.finrank ℚ K * 2 ^ rank K : ℝ) : ℂ)⁻¹ * real_place_factor_3 A s *
        weighted_dirichlet_series (S : Set K) (fun a ↦ w a * real_place_product A a) s := by
  classical
  have hs0 : 0 < s.re := by linarith
  set G : K → ℝ × logSpace K → ℂ := fun b p ↦ w b * ((p.1 : ℂ) ^ (real_place_factor_2 K A s - 1) *
    (split_index_polynomial A p.2 * theta_series_lattice_term A b (fun v ↦ p.1 * log_place_coordinate p.2 v))) with h_loc_7129
  have h_measurable_43 : ∀ b, Measurable (G b) := fun b ↦ measurable_const.mul (theta_series_expansion A _ b)
  have hinv : ∀ (ε : (𝓞 K)ˣ), ∀ a ∈ S, ∀ p : ℝ × logSpace K,
      G ((ε : K) * a) p = G a (p.1, p.2 + logEmbedding K (Additive.ofMul ε)) := by
    intro ε a ha p
    simp only [h_loc_7129]
    rw [unit_translate_polynomial, ← hunit ε a ha]
    ring
  have coefficient_linear_map_3 : ∀ a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K},
      ∫⁻ p, ‖G a p‖ₑ ∂((volume.restrict (Set.Ioi 0)).prod volume) =
        ‖w a‖ₑ * (‖((Module.finrank ℚ K * 2 ^ rank K : ℝ) : ℂ)⁻¹ * real_place_factor_3 A (s.re : ℂ)‖ₑ *
          ENNReal.ofReal ((|Algebra.norm ℚ (a : K)| : ℝ) ^ (-s.re))) := by
    intro a
    simp only [h_loc_7129, enorm_mul]
    rw [lintegral_const_mul' _ _ enorm_ne_top]
    simp only [← enorm_mul]
    rw [lintegral_theta_term_norm A s hs0 a (ne_zero_of_mem_fundamental_cone _ a.2.2)]
  have hfin : ∑' a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K},
      ∫⁻ p, ‖G a p‖ₑ ∂((volume.restrict (Set.Ioi 0)).prod volume) ≠ ⊤ := by
    simp only [coefficient_linear_map_3]
    refine ne_top_of_le_ne_top (b := ∑' a : {x : K // x ∈ (S : Set K) ∧
        mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K}, ENNReal.ofReal B *
        (‖((Module.finrank ℚ K * 2 ^ rank K : ℝ) : ℂ)⁻¹ * real_place_factor_3 A (s.re : ℂ)‖ₑ *
          ENNReal.ofReal ((|Algebra.norm ℚ (a : K)| : ℝ) ^ (-s.re)))) ?_ ?_
    · rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
        ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
          (summable_norm_fundamental_cone S hS s.re hs)]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top enorm_ne_top
        ENNReal.ofReal_ne_top)
    · refine ENNReal.tsum_le_tsum fun a ↦ ?_
      gcongr
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hw _)
  obtain ⟨hsum, hU⟩ := integral_unit_orbit (volume.restrict (Set.Ioi 0)) S G
    (fun b ↦ (h_measurable_43 b).aestronglyMeasurable) hinv hfin
  have hU' := lintegral_unit_orbit (volume.restrict (Set.Ioi 0)) S (fun b p ↦ ‖G b p‖ₑ)
    (fun b ↦ (h_measurable_43 b).enorm) (fun ε a ha p ↦ by simp only [hinv ε a ha p])
  have hμ : ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume : Measure (logSpace K))).restrict
      (Set.univ ×ˢ log_space_region K) =
      (volume.restrict (Set.Ioi 0)).prod (volume.restrict (log_space_region K)) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [hμ] at hU hU'
  have h_finite_40 : ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫⁻ p, ‖G b p‖ₑ
      ∂((volume.restrict (Set.Ioi 0)).prod (volume.restrict (log_space_region K))) ≠ ⊤ := by
    rw [hU']; exact hfin
  have pol_110 := integral_tsum (μ := (volume.restrict (Set.Ioi 0)).prod (volume.restrict (log_space_region K)))
    (fun b : {b : K // b ∈ S ∧ b ≠ 0} ↦ (h_measurable_43 b).aestronglyMeasurable) h_finite_40
  have hInt : ∀ b : {b : K // b ∈ S ∧ b ≠ 0}, Integrable (G b)
      ((volume.restrict (Set.Ioi 0)).prod (volume.restrict (log_space_region K))) := fun b ↦
    ⟨(h_measurable_43 b).aestronglyMeasurable, lt_of_le_of_lt (ENNReal.le_tsum (f := fun b : {b : K // b ∈ S ∧ b ≠ 0} ↦ ∫⁻ p, ‖G b p‖ₑ
      ∂((volume.restrict (Set.Ioi 0)).prod (volume.restrict (log_space_region K)))) b)
      (lt_top_iff_ne_top.mpr h_finite_40)⟩
  have polynomial_relation_iff : ∀ b : {b : K // b ∈ S ∧ b ≠ 0},
      ∫ p, G b p ∂((volume.restrict (Set.Ioi 0)).prod (volume.restrict (log_space_region K))) =
        ∫ t, ∫ y, G b (t, y) ∂(volume.restrict (log_space_region K)) ∂(volume.restrict (Set.Ioi 0)) :=
    fun b ↦ integral_prod _ (hInt b)
  have hgm : ∀ b : {b : K // b ∈ S ∧ b ≠ 0}, AEStronglyMeasurable
      (fun t ↦ ∫ y, G b (t, y) ∂(volume.restrict (log_space_region K))) (volume.restrict (Set.Ioi 0)) :=
    fun b ↦ (h_measurable_43 b).aestronglyMeasurable.integral_prod_right'
  have h_loc_226 : ∀ b : {b : K // b ∈ S ∧ b ≠ 0},
      ∫⁻ p, ‖G b p‖ₑ ∂((volume.restrict (Set.Ioi 0)).prod (volume.restrict (log_space_region K))) =
        ∫⁻ t, ∫⁻ y, ‖G b (t, y)‖ₑ ∂(volume.restrict (log_space_region K)) ∂(volume.restrict (Set.Ioi 0)) :=
    fun b ↦ lintegral_prod _ (h_measurable_43 b).enorm.aemeasurable
  have h_loc_1820 : ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫⁻ t,
      ‖∫ y, G b (t, y) ∂(volume.restrict (log_space_region K))‖ₑ ∂(volume.restrict (Set.Ioi 0)) ≠ ⊤ :=
    ne_top_of_le_ne_top h_finite_40 (ENNReal.tsum_le_tsum fun b ↦ by
      rw [h_loc_226]; exact lintegral_mono fun t ↦ enorm_integral_le_lintegral_enorm _)
  have combined_bound_eq := integral_tsum hgm h_loc_1820
  have h_loc_1126 : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), ∑' b : {b : K // b ∈ S ∧ b ≠ 0},
      ∫⁻ y, ‖G b (t, y)‖ₑ ∂(volume.restrict (log_space_region K)) < ⊤ := by
    refine ae_lt_top (Measurable.tsum fun b ↦ (h_measurable_43 b).enorm.lintegral_prod_right') ?_
    rw [lintegral_tsum (f := fun (b : {b : K // b ∈ S ∧ b ≠ 0}) t ↦
      ∫⁻ y, ‖G b (t, y)‖ₑ ∂(volume.restrict (log_space_region K)))
      fun b ↦ ((h_measurable_43 b).enorm.lintegral_prod_right').aemeasurable]
    simp only [← h_loc_226]
    exact h_finite_40
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ᵐ (t : ℝ) ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      (t : ℂ) ^ (real_place_factor_2 K A s - 1) • (weighted_archimedean_sum (S : Set K) w A t - real_place_factor_1 K w A) =
        ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫ y, G b (t, y) ∂(volume.restrict (log_space_region K)) := by
    filter_upwards [h_loc_1126, ae_restrict_mem measurableSet_Ioi] with t mem_base_of_mem_dvr_localizations height_pair_one
    have ht : (0 : ℝ) < t := height_pair_one
    have hc : (t : ℂ) ^ (real_place_factor_2 K A s - 1) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]
      exact fun h ↦ (by exact_mod_cast ht.ne' : (t : ℂ) ≠ 0) h.1
    have continuous_matrix_eq : ∀ (b : K) (y : logSpace K), G b (t, y) = (t : ℂ) ^ (real_place_factor_2 K A s - 1) *
        (w b * (split_index_polynomial A y * theta_series_lattice_term A b (fun v ↦ t * log_place_coordinate y v))) := fun b y ↦ by
      simp only [h_loc_7129]; ring
    have e : ∀ b : {b : K // b ∈ S ∧ b ≠ 0}, ∫⁻ y, ‖G b (t, y)‖ₑ ∂(volume.restrict (log_space_region K)) =
        ‖(t : ℂ) ^ (real_place_factor_2 K A s - 1)‖ₑ * ∫⁻ y in log_space_region K,
          ‖w b * (split_index_polynomial A y * theta_series_lattice_term A (b : K) (fun v ↦ t * log_place_coordinate y v))‖ₑ := fun b ↦ by
      rw [← lintegral_const_mul' _ _ enorm_ne_top]
      exact lintegral_congr fun y ↦ by rw [continuous_matrix_eq, enorm_mul]
    have hfint : ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫⁻ y in log_space_region K,
        ‖w b * (split_index_polynomial A y * theta_series_lattice_term A (b : K) (fun v ↦ t * log_place_coordinate y v))‖ₑ ≠ ⊤ := by
      intro htop
      rw [tsum_congr e, ENNReal.tsum_mul_left, htop, ENNReal.mul_top (enorm_ne_zero.mpr hc)] at mem_base_of_mem_dvr_localizations
      exact lt_irrefl _ mem_base_of_mem_dvr_localizations
    rw [summable_theta_integrals S hS w B hw A t ht hfint, smul_eq_mul, ← tsum_mul_left]
    refine tsum_congr fun b ↦ ?_
    simp only [continuous_matrix_eq]
    exact (integral_const_mul _ _).symm
  have h_loc_15121 : mellin (fun t ↦ weighted_archimedean_sum (S : Set K) w A t - real_place_factor_1 K w A) (real_place_factor_2 K A s) =
      ∫ t, ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫ y, G b (t, y) ∂(volume.restrict (log_space_region K))
        ∂(volume.restrict (Set.Ioi 0)) := integral_congr_ae exists_ad_nilpotent_eigenvector_of_row_pairings
  refine ⟨?_, ?_⟩
  · have hcont : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (real_place_factor_2 K A s - 1) •
        (weighted_archimedean_sum (S : Set K) w A t - real_place_factor_1 K w A)) (Set.Ioi 0) :=
      ContinuousOn.smul (fun t ht ↦ (continuousAt_ofReal_cpow_const t _
        (Or.inr (ne_of_gt ht))).continuousWithinAt)
        ((continuous_on_weighted_theta S hS w B hw A).sub continuousOn_const)
    refine ⟨hcont.aestronglyMeasurable measurableSet_Ioi, ?_⟩
    calc ∫⁻ (t : ℝ), ‖(t : ℂ) ^ (real_place_factor_2 K A s - 1) • (weighted_archimedean_sum (S : Set K) w A t - real_place_factor_1 K w A)‖ₑ
          ∂(volume.restrict (Set.Ioi 0))
        = ∫⁻ t, ‖∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫ y, G b (t, y) ∂(volume.restrict (log_space_region K))‖ₑ
          ∂(volume.restrict (Set.Ioi 0)) := lintegral_congr_ae (exists_ad_nilpotent_eigenvector_of_row_pairings.mono fun t h ↦ by dsimp only; rw [h])
      _ ≤ ∫⁻ t, ∑' b : {b : K // b ∈ S ∧ b ≠ 0},
          ‖∫ y, G b (t, y) ∂(volume.restrict (log_space_region K))‖ₑ ∂(volume.restrict (Set.Ioi 0)) :=
          lintegral_mono fun t ↦ enorm_tsum_le_tsum_enorm
      _ = ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, ∫⁻ t,
          ‖∫ y, G b (t, y) ∂(volume.restrict (log_space_region K))‖ₑ ∂(volume.restrict (Set.Ioi 0)) :=
          lintegral_tsum fun b ↦ (hgm b).enorm
      _ < ⊤ := lt_top_iff_ne_top.mpr h_loc_1820
  · rw [h_loc_15121, combined_bound_eq]
    simp only [← polynomial_relation_iff]
    rw [← pol_110, hU]
    have h_le_2568 : ∀ a : {x : K // x ∈ (S : Set K) ∧
        mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K},
        ∫ p, G a p ∂((volume.restrict (Set.Ioi 0)).prod volume) =
          ((Module.finrank ℚ K * 2 ^ rank K : ℝ) : ℂ)⁻¹ * real_place_factor_3 A s *
            ((w a * real_place_product A a) * ((|Algebra.norm ℚ (a : K)| : ℝ) : ℂ) ^ (-s)) := fun a ↦ by
      simp only [h_loc_7129]
      rw [integral_const_mul, (theta_term_place_expansion A s hs0 a (ne_zero_of_mem_fundamental_cone _ a.2.2)).2]
      ring
    rw [tsum_congr h_le_2568, tsum_mul_left]
    rfl


end graded_family_bound_2

end Deduction_1
