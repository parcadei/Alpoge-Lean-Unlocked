import Mathlib
import P.CubicSplittingHeightData_M33870
import P.ExistsAevalCompatibleSpecialization_M00242
import P.RealPlaceFactor_M01772
import P.ThetaSeriesLatticeTerm_M92631
import P.LogNormEqSumPlaces_M79140
import P.TranslatedThresholdLeftInverse_M42287
import P.LogPlaceCoordinateOfNe_M47694

namespace Deduction_1

namespace graded_family_bound_2

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical


private lemma sum_real_place_half_weights (A : Finset {v : InfinitePlace K // v.IsReal})
    (x : InfinitePlace K → ℂ) :
    ∑ v : InfinitePlace K, (if ∃ h : v.IsReal, (⟨v, h⟩ : {v : InfinitePlace K // v.IsReal}) ∈ A
      then (1 / 2 : ℂ) else 0) * x v = ∑ w ∈ A, x w.1 / 2 := by
  simp_rw [ite_mul, zero_mul]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have hf : Finset.univ.filter (fun v : InfinitePlace K ↦
      ∃ h : v.IsReal, (⟨v, h⟩ : {v : InfinitePlace K // v.IsReal}) ∈ A) =
      A.map (Function.Embedding.subtype _) := by
    ext v
    simp
  rw [hf, Finset.sum_map]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [Function.Embedding.coe_subtype]
  ring

private lemma theta_term_log_coordinate_scale (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ) (a : K)
    (τ : ℝ) (y : logSpace K) :
    ((Real.exp τ : ℝ) : ℂ) * (((Real.exp τ : ℝ) : ℂ) ^ (real_place_factor_2 K A s - 1) *
      (split_index_polynomial A y * theta_series_lattice_term A a (fun v ↦ Real.exp τ * log_place_coordinate y v))) =
      real_place_kernel A s a (fun v ↦ τ + log_place_coordinate_1 y v) := by
  have eva_108 : ((Real.exp τ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos τ).ne'
  rw [cpow_def_of_ne_zero eva_108, ← Complex.ofReal_log (Real.exp_pos τ).le, Real.log_exp]
  have hsum : ∑ v : InfinitePlace K, ((v.mult : ℂ) * s / 2 +
      (if ∃ h : v.IsReal, (⟨v, h⟩ : {v : InfinitePlace K // v.IsReal}) ∈ A then 1 / 2 else 0)) *
      ((τ + log_place_coordinate_1 y v : ℝ) : ℂ) =
      real_place_factor_2 K A s * τ + ∑ w ∈ A, ((log_place_coordinate_1 y w.1 : ℝ) : ℂ) / 2 := by
    simp_rw [add_mul]
    rw [Finset.sum_add_distrib, sum_real_place_half_weights]
    simp_rw [Complex.ofReal_add, add_div]
    rw [Finset.sum_add_distrib]
    have h1 : ∑ v : InfinitePlace K, (v.mult : ℂ) * s / 2 * ((τ : ℂ) + (log_place_coordinate_1 y v : ℂ)) =
        (Module.finrank ℚ K : ℂ) * s / 2 * τ := by
      have hm : ∑ v : InfinitePlace K, ((v.mult : ℝ) * log_place_coordinate_1 y v : ℝ) = 0 :=
        sum_mul_log_place_eq_zero y
      have hm' : ∑ v : InfinitePlace K, (v.mult : ℂ) * (log_place_coordinate_1 y v : ℂ) = 0 := by
        exact_mod_cast congrArg (fun r : ℝ ↦ (r : ℂ)) hm
      have hn : ∑ v : InfinitePlace K, (v.mult : ℂ) = (Module.finrank ℚ K : ℂ) := by
        rw [← InfinitePlace.sum_mult_eq]
        push_cast
        rfl
      calc ∑ v : InfinitePlace K, (v.mult : ℂ) * s / 2 * ((τ : ℂ) + (log_place_coordinate_1 y v : ℂ))
          = (s / 2 * τ) * ∑ v : InfinitePlace K, (v.mult : ℂ) +
            s / 2 * ∑ v : InfinitePlace K, (v.mult : ℂ) * (log_place_coordinate_1 y v : ℂ) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            ring
        _ = _ := by rw [hn, hm']; ring
    rw [h1, Finset.sum_const, nsmul_eq_mul]
    unfold real_place_factor_2
    ring
  unfold real_place_kernel split_index_polynomial theta_series_lattice_term
  rw [hsum]
  push_cast
  simp_rw [← Complex.ofReal_exp]
  rw [← Complex.exp_sum, Complex.exp_add (real_place_factor_2 K A s * τ), Complex.ofReal_exp]
  have hu : ∀ x, cexp (τ : ℂ) * ((log_place_coordinate y x : ℝ) : ℂ) = cexp ((τ : ℂ) + (log_place_coordinate_1 y x : ℂ)) := by
    intro x
    rw [log_place_coordinate, Complex.ofReal_exp, Complex.exp_add]
  simp_rw [hu]
  have he : cexp ((τ : ℂ) * (real_place_factor_2 K A s - 1)) = cexp (real_place_factor_2 K A s * τ) / cexp (τ : ℂ) := by
    rw [← Complex.exp_sub]
    ring_nf
  rw [he]
  field_simp

private noncomputable def nnreal_measure_scale (τ : ℝ) : NNReal := Real.toNNReal (Real.exp τ)

private lemma measurable_nnreal_exp : Measurable nnreal_measure_scale :=
  Real.measurable_exp.real_toNNReal

private lemma map_exp_weighted_volume :
    (volume.withDensity (fun τ ↦ (nnreal_measure_scale τ : ENNReal))).map Real.exp =
      (volume : Measure ℝ).restrict (Set.Ioi 0) := by
  ext S hS
  rw [Measure.map_apply Real.measurable_exp hS, withDensity_apply _ (Real.measurable_exp hS),
    Measure.restrict_apply hS]
  have h_loc_2541 : S ∩ Set.Ioi 0 = Real.exp '' (Real.exp ⁻¹' S) := by
    ext x
    constructor
    · rintro ⟨hx, hx0⟩
      exact ⟨Real.log x, by simpa [Real.exp_log (Set.mem_Ioi.mp hx0)] using hx,
        Real.exp_log (Set.mem_Ioi.mp hx0)⟩
    · rintro ⟨τ, hτ, rfl⟩
      exact ⟨hτ, Real.exp_pos τ⟩
  rw [h_loc_2541, ← setLIntegral_one, lintegral_image_eq_lintegral_abs_deriv_mul
    (Real.measurable_exp hS) (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt)
    Real.exp_injective.injOn]
  congr 1
  funext x
  simp [nnreal_measure_scale, abs_of_pos (Real.exp_pos x), ENNReal.ofReal]

private lemma measurable_embedding_exp : MeasurableEmbedding Real.exp :=
  MeasurableEmbedding.of_measurable_inverse Real.measurable_exp
    (by rw [Real.range_exp]; exact measurableSet_Ioi) Real.measurable_log
    (fun x ↦ Real.log_exp x)

private lemma log_space_density_pushforward :
    ((volume : Measure ℝ).restrict (Set.Ioi 0)).prod (volume : Measure (logSpace K)) =
      (((volume : Measure ℝ).prod (volume : Measure (logSpace K))).withDensity
        (fun p ↦ (nnreal_measure_scale p.1 : ENNReal))).map (Prod.map Real.exp id) := by
  rw [← map_exp_weighted_volume, ← prod_withDensity_left (measurable_nnreal_exp.coe_nnreal_ennreal : Measurable
    (fun τ ↦ (nnreal_measure_scale τ : ENNReal))), ← Measure.map_prod_map _ _ Real.measurable_exp measurable_id,
    Measure.map_id]

theorem theta_term_place_expansion (A : Finset {v : InfinitePlace K // v.IsReal}) (s : ℂ)
    (hs : 0 < s.re) (a : K) (ha : a ≠ 0) :
    Integrable (fun p : ℝ × logSpace K ↦ (p.1 : ℂ) ^ (real_place_factor_2 K A s - 1) *
        (split_index_polynomial A p.2 * theta_series_lattice_term A a (fun v ↦ p.1 * log_place_coordinate p.2 v)))
      ((volume.restrict (Set.Ioi 0)).prod volume) ∧
    ∫ p : ℝ × logSpace K, (p.1 : ℂ) ^ (real_place_factor_2 K A s - 1) *
        (split_index_polynomial A p.2 * theta_series_lattice_term A a (fun v ↦ p.1 * log_place_coordinate p.2 v))
        ∂((volume.restrict (Set.Ioi 0)).prod volume) =
      ((Module.finrank ℚ K * 2 ^ rank K : ℝ) : ℂ)⁻¹ * real_place_factor_3 A s * real_place_product A a *
        ((|Algebra.norm ℚ a| : ℝ) : ℂ) ^ (-s) := by
  obtain ⟨hint, com_102⟩ := archimedean_integral_eq_norm_factor A s hs a ha
  have hmeas : Measurable (fun p : ℝ × logSpace K ↦ nnreal_measure_scale p.1) :=
    measurable_nnreal_exp.comp measurable_fst
  have hΦ : MeasurableEmbedding (Prod.map Real.exp (id : logSpace K → logSpace K)) :=
    measurable_embedding_exp.prodMap MeasurableEmbedding.id
  have key : ∀ p : ℝ × logSpace K, nnreal_measure_scale p.1 • (((Real.exp p.1 : ℝ) : ℂ) ^
      (real_place_factor_2 K A s - 1) * (split_index_polynomial A p.2 * theta_series_lattice_term A a
        (fun v ↦ Real.exp p.1 * log_place_coordinate p.2 v))) =
      real_place_kernel A s a (fun v ↦ p.1 + log_place_coordinate_1 p.2 v) := by
    intro p
    rw [NNReal.smul_def, Complex.real_smul, nnreal_measure_scale, Real.coe_toNNReal _ (Real.exp_pos _).le]
    exact theta_term_log_coordinate_scale A s a p.1 p.2
  rw [log_space_density_pushforward]
  constructor
  · rw [hΦ.integrable_map_iff, integrable_withDensity_iff_integrable_smul hmeas]
    refine ((integrable_log_place_coordinates_iff _).mpr hint).congr ?_
    exact Filter.Eventually.of_forall fun p ↦ (key p).symm
  · rw [hΦ.integral_map, integral_withDensity_eq_integral_smul hmeas]
    have hc : ∫ p : ℝ × logSpace K, nnreal_measure_scale p.1 • (fun q : ℝ × logSpace K ↦ (q.1 : ℂ) ^
        (real_place_factor_2 K A s - 1) * (split_index_polynomial A q.2 * theta_series_lattice_term A a
          (fun v ↦ q.1 * log_place_coordinate q.2 v))) (Prod.map Real.exp id p)
          ∂((volume : Measure ℝ).prod (volume : Measure (logSpace K))) =
        ∫ p : ℝ × logSpace K, real_place_kernel A s a (fun v ↦ p.1 + log_place_coordinate_1 p.2 v) :=
      integral_congr_ae (Filter.Eventually.of_forall fun p ↦ key p)
    rw [hc, integral_log_place_coordinates, com_102]
    push_cast
    rw [inv_pow]
    field_simp

end graded_family_bound_2

end Deduction_1
