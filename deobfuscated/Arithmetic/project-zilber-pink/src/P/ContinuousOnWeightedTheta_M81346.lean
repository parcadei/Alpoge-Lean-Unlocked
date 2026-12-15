import Mathlib
import P.CubicSplittingHeightData_M33870
import P.ExistsAevalCompatibleSpecialization_M00242
import P.RealPlaceFactor_M01772
import P.ThetaSeriesLatticeTerm_M92631
import P.ThetaSeriesTermNormBound_M23078
import P.LogPlaceCoordinateOfNe_M47694
import P.SpecializationEqThetaTsum_M64632

namespace Deduction_1

namespace graded_family_bound_2

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical in
private lemma measurable_set_log_region (K : Type*) [Field K] [NumberField K] :
    MeasurableSet (log_space_region K) := by
  unfold log_space_region
  exact ZSpan.fundamentalDomain_measurableSet _

open scoped Classical in
private lemma volume_log_region_lt_top_1 (K : Type*) [Field K] [NumberField K] :
    volume (log_space_region K) < ⊤ := by
  unfold log_space_region
  exact (ZSpan.fundamentalDomain_isBounded _).measure_lt_top

private lemma continuous_split_index_polynomial (A : Finset {v : InfinitePlace K // v.IsReal}) :
    Continuous fun y : logSpace K ↦ split_index_polynomial A y :=
  Complex.continuous_ofReal.comp
    (continuous_finsetProd _ fun v _ ↦ Real.continuous_exp.comp ((continuous_log_place_coordinate v.1).div_const 2))

private lemma continuous_theta_series_term (A : Finset {v : InfinitePlace K // v.IsReal}) (a : K) :
    Continuous fun p : ℝ × logSpace K ↦ theta_series_lattice_term A a (fun v ↦ p.1 * log_place_coordinate p.2 v) := by
  simp only [theta_series_lattice_term, log_place_coordinate]
  exact continuous_const.mul (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
    (continuous_const.mul (continuous_finsetSum _ fun v _ ↦ (continuous_const.mul
      (continuous_fst.mul (Real.continuous_exp.comp ((continuous_log_place_coordinate v).comp continuous_snd)))).mul
        continuous_const))).neg))

private lemma norm_split_polynomial_le (A : Finset {v : InfinitePlace K // v.IsReal}) (R : ℝ)
    (y : logSpace K) (hy : ∀ v, |log_place_coordinate_1 y v| ≤ R) :
    ‖split_index_polynomial A y‖ ≤ Real.exp (R / 2) ^ A.card := by
  rw [split_index_polynomial, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Finset.prod_pos fun _ _ ↦ Real.exp_pos _), ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun v _ ↦
    Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hy v.1)).2])

private lemma norm_weighted_theta_term_le (A : Finset {v : InfinitePlace K // v.IsReal}) (w : K → ℂ) (B : ℝ)
    (hw : ∀ a, ‖w a‖ ≤ B) (a : K) (δ : ℝ) (Y : InfinitePlace K → ℝ) (hY : ∀ v, δ ≤ Y v) :
    ‖w a * theta_series_lattice_term A a Y‖ ≤ B * ‖theta_series_lattice_term A a (fun _ ↦ δ)‖ := by
  rw [norm_mul]
  exact mul_le_mul (hw a) (norm_theta_term_antitone A a _ _ hY) (norm_nonneg _)
    ((norm_nonneg _).trans (hw a))

private lemma weighted_theta_series_bound (S : FractionalIdeal (𝓞 K)⁰ K) (hS : S ≠ 0) (w : K → ℂ)
    (B : ℝ) (hw : ∀ a, ‖w a‖ ≤ B) (A : Finset {v : InfinitePlace K // v.IsReal}) (δ : ℝ)
    (hδ : 0 < δ) (Y : InfinitePlace K → ℝ) (hY : ∀ v, δ ≤ Y v) :
    Summable fun a : (S : Set K) ↦ ‖w a * theta_series_lattice_term A (a : K) Y‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun a ↦ norm_weighted_theta_term_le A w B hw a δ Y hY)
    ((theta_series_term_norm_bound S hS A _ fun _ ↦ hδ).mul_left B)

private lemma specialization_norm_bound (S : FractionalIdeal (𝓞 K)⁰ K) (hS : S ≠ 0) (w : K → ℂ)
    (B : ℝ) (hw : ∀ a, ‖w a‖ ≤ B) (A : Finset {v : InfinitePlace K // v.IsReal}) (δ : ℝ)
    (hδ : 0 < δ) (Y : InfinitePlace K → ℝ) (hY : ∀ v, δ ≤ Y v) :
    ‖exists_aeval_compatible_specialization (S : Set K) w A Y‖ ≤ B * ∑' a : (S : Set K), ‖theta_series_lattice_term A (a : K) (fun _ ↦ δ)‖ := by
  rw [specialization_eq_theta_tsum, ← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm (weighted_theta_series_bound S hS w B hw A δ hδ Y hY)).trans
    (Summable.tsum_le_tsum (fun a ↦ norm_weighted_theta_term_le A w B hw a δ Y hY)
      (weighted_theta_series_bound S hS w B hw A δ hδ Y hY)
      ((theta_series_term_norm_bound S hS A _ fun _ ↦ hδ).mul_left B))

private lemma split_log_integrand_bound (S : FractionalIdeal (𝓞 K)⁰ K) (hS : S ≠ 0) (w : K → ℂ)
    (B : ℝ) (hw : ∀ a, ‖w a‖ ≤ B) (A : Finset {v : InfinitePlace K // v.IsReal}) (δ : ℝ)
    (hδ : 0 < δ) :
    ContinuousOn (fun p : ℝ × logSpace K ↦
        split_index_polynomial A p.2 * exists_aeval_compatible_specialization (S : Set K) w A (fun v ↦ p.1 * log_place_coordinate p.2 v))
      {p | ∀ v, δ ≤ p.1 * log_place_coordinate p.2 v} := by
  refine ((continuous_split_index_polynomial A).comp continuous_snd).continuousOn.mul ?_
  simp_rw [specialization_eq_theta_tsum]
  refine continuousOn_tsum (u := fun a : (S : Set K) ↦ B * ‖theta_series_lattice_term A (a : K) (fun _ ↦ δ)‖)
    (fun a ↦ (continuous_const.mul (continuous_theta_series_term A (a : K))).continuousOn)
    ((theta_series_term_norm_bound S hS A _ fun _ ↦ hδ).mul_left B) ?_
  intro a p hp
  exact norm_weighted_theta_term_le A w B hw a δ _ hp

private lemma empty_theta_zero_term (w : K → ℂ) (y : logSpace K)
    (Y : InfinitePlace K → ℝ) :
    split_index_polynomial (∅ : Finset {v : InfinitePlace K // v.IsReal}) y * (w 0 * theta_series_lattice_term ∅ 0 Y) = w 0 := by
  simp [split_index_polynomial, theta_series_lattice_term]

private lemma nonempty_theta_zero_term (w : K → ℂ) (A : Finset {v : InfinitePlace K // v.IsReal})
    (hA : A ≠ ∅) (y : logSpace K) (Y : InfinitePlace K → ℝ) :
    split_index_polynomial A y * (w 0 * theta_series_lattice_term A 0 Y) = 0 := by
  obtain ⟨v, wed_100⟩ := Finset.nonempty_iff_ne_empty.mpr hA
  have h0 : (∏ v ∈ A, ((embedding_of_isReal v.2 (0 : K) : ℝ) : ℂ)) = 0 :=
    Finset.prod_eq_zero wed_100 (by simp)
  simp [theta_series_lattice_term, h0, hA]

omit [NumberField K] in
private lemma summable_subtype_ne_zero (S : FractionalIdeal (𝓞 K)⁰ K) (g : K → ℝ)
    (hg : Summable fun a : (S : Set K) ↦ g a) :
    Summable fun a : {b : K // b ∈ S ∧ b ≠ 0} ↦ g a :=
  hg.comp_injective (i := fun b : {b : K // b ∈ S ∧ b ≠ 0} ↦ (⟨b.1, b.2.1⟩ : (S : Set K)))
    fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)

private lemma theta_sum_sub_zero_term (S : FractionalIdeal (𝓞 K)⁰ K) (w : K → ℂ)
    (A : Finset {v : InfinitePlace K // v.IsReal}) (Y : InfinitePlace K → ℝ)
    (hsum : Summable fun a : (S : Set K) ↦ w a * theta_series_lattice_term A (a : K) Y) :
    exists_aeval_compatible_specialization (S : Set K) w A Y - w 0 * theta_series_lattice_term A 0 Y =
      ∑' a : {b : K // b ∈ S ∧ b ≠ 0}, w a * theta_series_lattice_term A (a : K) Y := by
  classical
  have h0 : (0 : K) ∈ (S : Set K) := S.zero_mem
  rw [specialization_eq_theta_tsum, hsum.tsum_eq_add_tsum_ite ⟨0, h0⟩, add_sub_cancel_left]
  have hi : Function.Injective
      (fun b : {b : K // b ∈ S ∧ b ≠ 0} ↦ (⟨b.1, b.2.1⟩ : (S : Set K))) :=
    fun x y h ↦ Subtype.ext (Subtype.mk.inj h)
  rw [← hi.tsum_eq (f := fun n : (S : Set K) ↦
    if n = ⟨0, h0⟩ then 0 else w n * theta_series_lattice_term A (n : K) Y)]
  · refine tsum_congr fun b ↦ ?_
    rw [if_neg]
    intro h
    exact b.2.2 (congrArg Subtype.val h)
  · intro a ha
    by_cases h : a = ⟨0, h0⟩
    · simp [Function.mem_support, h] at ha
    · exact ⟨⟨a.1, a.2, fun h' ↦ h (Subtype.ext h')⟩, rfl⟩

open scoped Classical in
theorem continuous_on_weighted_theta (S : FractionalIdeal (𝓞 K)⁰ K) (hS : S ≠ 0) (w : K → ℂ) (B : ℝ)
    (hw : ∀ a, ‖w a‖ ≤ B) (A : Finset {v : InfinitePlace K // v.IsReal}) :
    ContinuousOn (weighted_archimedean_sum (S : Set K) w A) (Set.Ioi 0) := by
  obtain ⟨R, hR⟩ := bounded_log_place_coordinates (K := K)
  have hF := measurable_set_log_region K
  have : IsFiniteMeasure (volume.restrict (log_space_region K)) :=
    isFiniteMeasure_restrict.mpr (volume_log_region_lt_top_1 K).ne
  have hei_109 : ∀ y ∈ log_space_region K, ∀ v, Real.exp (-R) ≤ log_place_coordinate y v := fun y hy v ↦
    Real.exp_le_exp.mpr (abs_le.mp (hR y hy v)).1
  intro t₀ ht₀
  have h_loc_13726 : (0 : ℝ) < t₀ := ht₀
  refine ContinuousAt.continuousWithinAt ?_
  show ContinuousAt (fun t ↦ ∫ y in log_space_region K,
    split_index_polynomial A y * exists_aeval_compatible_specialization (S : Set K) w A (fun v ↦ t * log_place_coordinate y v)) t₀
  set δ := t₀ / 2 * Real.exp (-R) with h_arg_13908
  have hδ : 0 < δ := by positivity
  have hmem : ∀ t, t₀ / 2 < t → ∀ y ∈ log_space_region K,
      (t, y) ∈ {p : ℝ × logSpace K | ∀ v, δ ≤ p.1 * log_place_coordinate p.2 v} := by
    intro t ht y hy v
    exact mul_le_mul ht.le (hei_109 y hy v) (Real.exp_pos _).le (by linarith)
  have hcont := split_log_integrand_bound S hS w B hw A δ hδ
  have hnhds : ∀ᶠ t in nhds t₀, t₀ / 2 < t := Ioi_mem_nhds (by linarith)
  apply continuousAt_of_dominated (bound := fun _ ↦ Real.exp (R / 2) ^ A.card *
    (B * ∑' a : (S : Set K), ‖theta_series_lattice_term A (a : K) (fun _ ↦ δ)‖))
  · filter_upwards [hnhds] with t ht
    refine ContinuousOn.aestronglyMeasurable ?_ hF
    have h2 : ContinuousOn (fun y : logSpace K ↦
        split_index_polynomial A y * exists_aeval_compatible_specialization (S : Set K) w A (fun v ↦ t * log_place_coordinate y v)) (log_space_region K) := by
      have hg : Continuous fun y : logSpace K ↦ ((t, y) : ℝ × logSpace K) :=
        continuous_const.prodMk continuous_id
      have hmaps : Set.MapsTo (fun y : logSpace K ↦ ((t, y) : ℝ × logSpace K)) (log_space_region K)
          {p : ℝ × logSpace K | ∀ v, δ ≤ p.1 * log_place_coordinate p.2 v} := fun y hy ↦ hmem t ht y hy
      have h3 := hcont.comp hg.continuousOn hmaps
      exact h3
    exact h2
  · filter_upwards [hnhds] with t ht
    refine ae_restrict_of_forall_mem hF fun y hy ↦ ?_
    rw [norm_mul]
    exact mul_le_mul (norm_split_polynomial_le A R y (hR y hy))
      (specialization_norm_bound S hS w B hw A δ hδ _ (hmem t ht y hy)) (norm_nonneg _) (by positivity)
  · exact integrable_const _
  · refine ae_restrict_of_forall_mem hF fun y hy ↦ ?_
    have h1 : ContinuousOn (fun t : ℝ ↦
        split_index_polynomial A y * exists_aeval_compatible_specialization (S : Set K) w A (fun v ↦ t * log_place_coordinate y v)) (Set.Ioi (t₀ / 2)) := by
      have hg : Continuous fun t : ℝ ↦ ((t, y) : ℝ × logSpace K) :=
        continuous_id.prodMk continuous_const
      have hmaps : Set.MapsTo (fun t : ℝ ↦ ((t, y) : ℝ × logSpace K)) (Set.Ioi (t₀ / 2))
          {p : ℝ × logSpace K | ∀ v, δ ≤ p.1 * log_place_coordinate p.2 v} := fun t ht ↦ hmem t ht y hy
      have h3 := hcont.comp hg.continuousOn hmaps
      exact h3
    exact h1.continuousAt (Ioi_mem_nhds (by linarith))

open scoped Classical in
theorem theta_limit_error_le (S : FractionalIdeal (𝓞 K)⁰ K) (hS : S ≠ 0) (w : K → ℂ)
    (B : ℝ) (hw : ∀ a, ‖w a‖ ≤ B) (A : Finset {v : InfinitePlace K // v.IsReal}) :
    ∃ C c : ℝ, 0 < c ∧ ∀ t : ℝ, 1 ≤ t →
      ‖weighted_archimedean_sum (S : Set K) w A t - real_place_factor_1 K w A‖ ≤ C * Real.exp (-c * t) := by
  obtain ⟨R, hR⟩ := bounded_log_place_coordinates (K := K)
  have hF := measurable_set_log_region K
  have hvol := volume_log_region_lt_top_1 K
  have : IsFiniteMeasure (volume.restrict (log_space_region K)) := isFiniteMeasure_restrict.mpr hvol.ne
  have hei_109 : ∀ y ∈ log_space_region K, ∀ v, Real.exp (-R) ≤ log_place_coordinate y v := fun y hy v ↦
    Real.exp_le_exp.mpr (abs_le.mp (hR y hy v)).1
  have hB : 0 ≤ B := (norm_nonneg _).trans (hw 0)
  obtain ⟨C, c, hc, hC⟩ := theta_series_uniform_decay S hS A (Real.exp (-R)) (Real.exp_pos _)
  obtain ⟨k, hk, hk'⟩ : ∃ k : ℂ, (∀ y Y, split_index_polynomial A y * (w 0 * theta_series_lattice_term A 0 Y) = k) ∧
      real_place_factor_1 K w A = ∫ _ in log_space_region K, k := by
    by_cases hA : A = ∅
    · subst hA
      refine ⟨w 0, fun y Y ↦ empty_theta_zero_term w y Y, ?_⟩
      rw [setIntegral_const, Complex.real_smul, Measure.real]
      simp [real_place_factor_1, mul_comm]
    · refine ⟨0, fun y Y ↦ nonempty_theta_zero_term w A hA y Y, ?_⟩
      simp [real_place_factor_1, hA]
  refine ⟨Real.exp (R / 2) ^ A.card * (B * C) * volume.real (log_space_region K), c, hc, fun t ht ↦ ?_⟩
  have exc_101 : (0 : ℝ) < t := by linarith
  have hmem : ∀ y ∈ log_space_region K, ∀ v, Real.exp (-R) ≤ t * log_place_coordinate y v := fun y hy v ↦ by
    have := hei_109 y hy v
    nlinarith [Real.exp_pos (-R)]
  have hint : Integrable (fun y : logSpace K ↦
      split_index_polynomial A y * exists_aeval_compatible_specialization (S : Set K) w A (fun v ↦ t * log_place_coordinate y v))
      (volume.restrict (log_space_region K)) := by
    refine Integrable.of_bound ?_ (Real.exp (R / 2) ^ A.card *
      (B * ∑' a : (S : Set K), ‖theta_series_lattice_term A (a : K) (fun _ ↦ Real.exp (-R))‖)) ?_
    · have hcont := split_log_integrand_bound S hS w B hw A (Real.exp (-R)) (Real.exp_pos _)
      have hg : Continuous fun y : logSpace K ↦ ((t, y) : ℝ × logSpace K) :=
        continuous_const.prodMk continuous_id
      have hmaps : Set.MapsTo (fun y : logSpace K ↦ ((t, y) : ℝ × logSpace K)) (log_space_region K)
          {p : ℝ × logSpace K | ∀ v, Real.exp (-R) ≤ p.1 * log_place_coordinate p.2 v} :=
        fun y hy ↦ hmem y hy
      have h3 := hcont.comp hg.continuousOn hmaps
      exact h3.aestronglyMeasurable hF
    · refine ae_restrict_of_forall_mem hF fun y hy ↦ ?_
      rw [norm_mul]
      exact mul_le_mul (norm_split_polynomial_le A R y (hR y hy))
        (specialization_norm_bound S hS w B hw A _ (Real.exp_pos _) _ (hmem y hy)) (norm_nonneg _)
        (by positivity)
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ y ∈ log_space_region K,
      ‖split_index_polynomial A y * exists_aeval_compatible_specialization (S : Set K) w A (fun v ↦ t * log_place_coordinate y v) - k‖ ≤
        Real.exp (R / 2) ^ A.card * (B * (C * Real.exp (-c * t))) := by
    intro y hy
    set Y : InfinitePlace K → ℝ := fun v ↦ t * log_place_coordinate y v with h_loc_21456
    have h_lt_1171 : ∀ v, 0 < Y v := fun v ↦ mul_pos exc_101 (Real.exp_pos _)
    have hsN := weighted_theta_series_bound S hS w B hw A _ (Real.exp_pos _) Y (hmem y hy)
    rw [← hk y Y, ← mul_sub, theta_sum_sub_zero_term S w A Y hsN.of_norm, norm_mul]
    refine mul_le_mul (norm_split_polynomial_le A R y (hR y hy)) ?_ (norm_nonneg _) (by positivity)
    have hs1 := summable_subtype_ne_zero S (fun a ↦ ‖w a * theta_series_lattice_term A a Y‖) hsN
    have det_eq_weight_two_minor := summable_subtype_ne_zero S (fun a ↦ ‖theta_series_lattice_term A a Y‖)
      (theta_series_term_norm_bound S hS A Y h_lt_1171)
    refine (norm_tsum_le_tsum_norm hs1).trans ?_
    refine (Summable.tsum_le_tsum (g := fun a : {b : K // b ∈ S ∧ b ≠ 0} ↦
      B * ‖theta_series_lattice_term A (a : K) Y‖) (fun a ↦ ?_) hs1 (det_eq_weight_two_minor.mul_left B)).trans ?_
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hw _) (norm_nonneg _)
    · rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (hC (log_place_coordinate y) (hei_109 y hy) t ht) hB
  have heq : weighted_archimedean_sum (S : Set K) w A t - real_place_factor_1 K w A = ∫ y in log_space_region K,
      (split_index_polynomial A y * exists_aeval_compatible_specialization (S : Set K) w A (fun v ↦ t * log_place_coordinate y v) - k) := by
    rw [hk', integral_sub hint (integrable_const k)]
    rfl
  rw [heq]
  calc _ ≤ Real.exp (R / 2) ^ A.card * (B * (C * Real.exp (-c * t))) *
        volume.real (log_space_region K) := norm_setIntegral_le_of_norm_le_const hvol exists_ad_nilpotent_eigenvector_of_row_pairings
    _ = _ := by ring

end graded_family_bound_2

end Deduction_1
