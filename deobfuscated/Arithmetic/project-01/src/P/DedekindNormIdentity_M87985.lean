module
public import P.DedekindExtensionCondition_M18511
import P.DifferentiableThetaValue_M59562

public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MeasureTheory ComplexDifferentialRank

variable {g : ℕ}

private lemma ennreal_norm_sq_mul (a b : ℂ) :
    (‖a‖₊ : ENNReal) ^ 2 * (‖b‖₊ : ENNReal) ^ 2 = (‖b * a‖₊ : ENNReal) ^ 2 := by
  rw [nnnorm_mul, ENNReal.coe_mul, mul_pow, mul_comm]

private lemma of_real_norm_sq_mul (f d : ℂ) :
    ENNReal.ofReal |Complex.normSq d| * (‖f‖₊ : ENNReal) ^ 2 = (‖f * d‖₊ : ENNReal) ^ 2 := by
  rw [abs_of_nonneg (Complex.normSq_nonneg d), Complex.normSq_eq_norm_sq, nnnorm_mul,
    ENNReal.coe_mul, mul_pow, mul_comm, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rfl

private lemma real_jacobian_eq_norm_sq_complex_det {X : (Fin g → ℂ) → Fin g → ℂ} {u : Fin g → ℂ}
    (hX : DifferentiableAt ℂ X u) :
    ((fderiv ℂ X u).restrictScalars ℝ).det = Complex.normSq
      (Matrix.of fun j k : Fin g =>
        fderiv ℂ (fun v => X v j) u (Pi.single k 1)).det := by
  have hdx : ∀ j, DifferentiableAt ℂ (fun v => X v j) u := differentiableAt_pi.1 hX
  have h_loc_23454 : fderiv ℂ X u = ContinuousLinearMap.pi fun j => fderiv ℂ (fun v => X v j) u :=
    fderiv_pi hdx
  rw [det_restrict_scalars_complex_1, h_loc_23454]
  rfl

theorem dedekind_norm_identity : fractional_ideal_condition_4 := by
  intro h_loc_22298 hCA h_le_3861 projective_scalar_extension h_loc_15886 g M hM L _ F _ _ ρ s τ σ ε m c hlo_168 h_lt_505 hc
  obtain ⟨m', hle, h_loc_18213, hcoeff, h_loc_84⟩ := projective_scalar_extension g M hM L F ρ h_lt_505 m
  have h_loc_8529 : evaluation_field_comparison hM m s τ σ ε = evaluation_field_comparison hM m' s τ σ ε := by
    funext z
    simp only [evaluation_field_comparison, h_loc_18213, hcoeff]
  have hc' : ∀ᵐ z, evaluation_field_comparison hM m' s τ σ ε z = c := by rwa [← h_loc_8529]
  rw [h_loc_15886 g L _ m m' hle h_loc_18213 hcoeff s]
  obtain ⟨U, X, H, hU, h_loc_16544, hX, hH, h_loc_23040, h_mem_1423, h_loc_12697⟩ :=
    h_le_3861 g M hM L F ρ s τ σ ε m' hlo_168 h_loc_84
  have hτ : Siegel_1 τ := hlo_168.1
  set P := period_neighborhood τ (M : ℝ) with h_loc_20177
  have hA : MeasurableSet P := (h_loc_22298 g τ M hτ).1
  have h_le_5373 : MeasurableSet (U ∩ P) := hU.measurableSet.inter hA
  have height_bound_prod : ∀ᵐ u, u ∈ U → H u * (Matrix.of fun j k : Fin g =>
      fderiv ℂ (fun v => X v j) u (Pi.single k 1)).det = c := by
    filter_upwards [h_loc_23040, hc'] with u hd hcu hu
    rw [hd hu, hcu]
  have h_loc_20729 : volume (U ∩ P) = volume P := by
    refine le_antisymm (measure_mono Set.inter_subset_right) ?_
    calc volume P ≤ volume (U ∩ P ∪ P \ U) := measure_mono fun u hu => by
          by_cases h : u ∈ U
          · exact Or.inl ⟨h, hu⟩
          · exact Or.inr ⟨hu, h⟩
      _ ≤ volume (U ∩ P) + volume (P \ U) := measure_union_le _ _
      _ = volume (U ∩ P) := by rw [h_loc_16544, add_zero]
  refine le_antisymm ?_ ?_
  ·
    have hae : ∀ᵐ u ∂(volume.restrict (U ∩ P)),
        (‖(Matrix.of fun j k : Fin g =>
          fderiv ℂ (fun v => X v j) u (Pi.single k 1)).det‖₊ : ENNReal) ^ 2 *
          (‖H u‖₊ : ENNReal) ^ 2 = (‖c‖₊ : ENNReal) ^ 2 := by
      filter_upwards [ae_restrict_mem h_le_5373, ae_restrict_of_ae height_bound_prod] with u hu hpu
      rw [ennreal_norm_sq_mul, hpu hu.1]
    calc m'.archimedean_contribution s
        ≤ ∫⁻ z, ∑' u : {u // u ∈ U ∩ P ∧ X u = z}, (‖H u‖₊ : ENNReal) ^ 2 :=
          lintegral_mono h_mem_1423
      _ ≤ ∫⁻ u in U ∩ P, (‖(Matrix.of fun j k : Fin g =>
            fderiv ℂ (fun v => X v j) u (Pi.single k 1)).det‖₊ : ENNReal) ^ 2 *
            (‖H u‖₊ : ENNReal) ^ 2 :=
          hCA g U P X H hU hA hX hH.continuousOn
      _ = ∫⁻ _ in U ∩ P, (‖c‖₊ : ENNReal) ^ 2 := lintegral_congr_ae hae
      _ = (‖c‖₊ : ENNReal) ^ 2 * volume (U ∩ P) := setLIntegral_const _ _
      _ = (‖c‖₊ : ENNReal) ^ 2 * volume P := by rw [h_loc_20729]
  ·
    rcases eq_or_ne c 0 with rfl | hc0
    · simp
    set N := toMeasurable volume {u | ¬ (u ∈ U → H u * (Matrix.of fun j k : Fin g =>
      fderiv ℂ (fun v => X v j) u (Pi.single k 1)).det = c)} with hN
    have lie_103 : volume N = 0 := by
      rw [hN, measure_toMeasurable]
      exact height_bound_prod
    set S := (U ∩ P) \ N with hS
    have h_loc_22687 : MeasurableSet S := h_le_5373.diff (measurableSet_toMeasurable _ _)
    have h_mem_744 : ∀ u ∈ S, u ∈ U ∧ H u * (Matrix.of fun j k : Fin g =>
        fderiv ℂ (fun v => X v j) u (Pi.single k 1)).det = c := by
      intro u hu
      refine ⟨hu.1.1, ?_⟩
      by_contra h
      exact hu.2 (subset_toMeasurable _ _ fun h' => h (h' hu.1.1))
    have h_mem_1673 : ∀ u ∈ S, DifferentiableAt ℂ X u := fun u hu =>
      hX.differentiableAt (hU.mem_nhds (h_mem_744 u hu).1)
    have hfd : ∀ u ∈ S, HasFDerivWithinAt X ((fderiv ℂ X u).restrictScalars ℝ) S u :=
      fun u hu => ((h_mem_1673 u hu).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
    have h_ne_zero_1276 : ∀ u ∈ S, ((fderiv ℂ X u).restrictScalars ℝ).det ≠ 0 := by
      intro u hu h0
      rw [real_jacobian_eq_norm_sq_complex_det (h_mem_1673 u hu), Complex.normSq_eq_zero] at h0
      have hg := (h_mem_744 u hu).2
      rw [h0, mul_zero] at hg
      exact hc0 hg.symm
    have h_loc_8011 : volume S = volume P := by
      rw [hS, measure_sdiff_null lie_103, h_loc_20729]
    have hlhs : ∫⁻ u in S, ENNReal.ofReal |((fderiv ℂ X u).restrictScalars ℝ).det| *
        (‖H u‖₊ : ENNReal) ^ 2 = (‖c‖₊ : ENNReal) ^ 2 * volume S := by
      rw [← setLIntegral_const]
      refine setLIntegral_congr_fun h_loc_22687 fun u hu => ?_
      rw [real_jacobian_eq_norm_sq_complex_det (h_mem_1673 u hu), of_real_norm_sq_mul, (h_mem_744 u hu).2]
    let incl : ∀ z : Fin g → ℂ, {u // u ∈ S ∧ X u = z} → {u // u ∈ U ∩ P ∧ X u = z} :=
      fun z u => ⟨u.1, u.2.1.1, u.2.2⟩
    have hincl : ∀ z, Function.Injective (incl z) := by
      intro z u u' h
      have h' : (incl z u).1 = (incl z u').1 := congrArg Subtype.val h
      exact Subtype.ext h'
    calc (‖c‖₊ : ENNReal) ^ 2 * volume P
        = ∫⁻ u in S, ENNReal.ofReal |((fderiv ℂ X u).restrictScalars ℝ).det| *
          (‖H u‖₊ : ENNReal) ^ 2 := by rw [hlhs, h_loc_8011]
      _ ≤ ∫⁻ z, ∑' u : {u // u ∈ S ∧ X u = z}, (‖H u‖₊ : ENNReal) ^ 2 :=
          haar_measure_differentiable_image_1 volume h_loc_22687 hfd h_ne_zero_1276 _
      _ ≤ ∫⁻ z, ∑' u : {u // u ∈ U ∩ P ∧ X u = z}, (‖H u‖₊ : ENNReal) ^ 2 :=
          lintegral_mono fun z =>
            ENNReal.tsum_comp_le_tsum_of_injective (hincl z) fun u => (‖H u.1‖₊ : ENNReal) ^ 2
      _ ≤ m'.archimedean_contribution s := lintegral_mono_ae h_loc_12697

end w_arith.AbelianHeights_1
