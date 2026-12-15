module
public import P.NumberFieldDifferentialCondition_M52630

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MeasureTheory

private lemma enorm_sq_mul_enorm_sq (a b : ℂ) :
    (‖a‖₊ : ENNReal) ^ 2 * (‖b‖₊ : ENNReal) ^ 2 = (‖b * a‖₊ : ENNReal) ^ 2 := by
  rw [nnnorm_mul, ENNReal.coe_mul, mul_pow, mul_comm]

theorem number_field_differential_condition_19 : number_field_derivative_condition := by
  intro h_loc_22298 hCA h_le_3861 g M hM L _ F _ _ ρ s τ σ ε m c hτ hε exists_det_difference_representation hhom nonvanishing_on_closed_ball_of_frequently h_loc_84 hc
  obtain ⟨U, X, H, hU, hX, hH, h_loc_23040, h_mem_1423⟩ :=
    h_le_3861 g M hM L F ρ s τ σ ε m hτ hε exists_det_difference_representation hhom nonvanishing_on_closed_ball_of_frequently h_loc_84
  have hA : MeasurableSet (period_neighborhood τ M) := (h_loc_22298 g τ M hτ).1
  have hae : ∀ᵐ u ∂(volume.restrict (U ∩ period_neighborhood τ M)),
      (‖(Matrix.of fun j k : Fin g =>
        fderiv ℂ (fun v => X v j) u (Pi.single k 1)).det‖₊ : ENNReal) ^ 2 *
        (‖H u‖₊ : ENNReal) ^ 2 = (‖c‖₊ : ENNReal) ^ 2 := by
    filter_upwards [ae_restrict_mem (hU.measurableSet.inter hA), ae_restrict_of_ae h_loc_23040,
      ae_restrict_of_ae hc] with u hu hd hcu
    rw [enorm_sq_mul_enorm_sq, hd hu.1, hcu]
  calc m.archimedean_contribution s
      ≤ ∫⁻ z, ∑' u : {u // u ∈ U ∩ period_neighborhood τ M ∧ X u = z}, (‖H u‖₊ : ENNReal) ^ 2 :=
        lintegral_mono h_mem_1423
    _ ≤ ∫⁻ u in U ∩ period_neighborhood τ M, (‖(Matrix.of fun j k : Fin g =>
          fderiv ℂ (fun v => X v j) u (Pi.single k 1)).det‖₊ : ENNReal) ^ 2 *
          (‖H u‖₊ : ENNReal) ^ 2 :=
        hCA g U (period_neighborhood τ M) X H hU hA hX hH.continuousOn
    _ = ∫⁻ _ in U ∩ period_neighborhood τ M, (‖c‖₊ : ENNReal) ^ 2 := lintegral_congr_ae hae
    _ = (‖c‖₊ : ENNReal) ^ 2 * volume (U ∩ period_neighborhood τ M) := setLIntegral_const _ _
    _ ≤ (‖c‖₊ : ENNReal) ^ 2 * volume (period_neighborhood τ M) :=
        by gcongr; exact Set.inter_subset_right

end w_arith.AbelianHeights_1
