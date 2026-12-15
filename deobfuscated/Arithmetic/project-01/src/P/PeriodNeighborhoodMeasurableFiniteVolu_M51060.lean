module
public import P.NumberFieldDifferentialCondition_M52630
import P.DifferentiableThetaValue_M59562

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MeasureTheory Matrix

private def period_coordinates {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ)
    (exists_coordinate_slice_degree_lt_three : (Fin g → ℝ) × (Fin g → ℝ)) : Fin g → ℂ :=
  (fun j => (exists_coordinate_slice_degree_lt_three.1 j : ℂ)) + τ *ᵥ fun j => (exists_coordinate_slice_degree_lt_three.2 j : ℂ)

private theorem continuous_period_map {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) :
    Continuous (period_coordinates τ) := by
  unfold period_coordinates
  refine (continuous_pi fun j => Complex.continuous_ofReal.comp
    ((continuous_apply j).comp continuous_fst)).add
    (continuous_const.matrix_mulVec (continuous_pi fun j => Complex.continuous_ofReal.comp
      ((continuous_apply j).comp continuous_snd)))

private theorem period_image_of_boxes {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (r : ℝ) :
    period_neighborhood τ r ⊆ period_coordinates τ ''
      (Set.Icc (0 : Fin g → ℝ) (fun _ => r) ×ˢ Set.Icc (0 : Fin g → ℝ) (fun _ => r)) := by
  rintro z ⟨p, q, hpq, rfl⟩
  refine ⟨(p, q), ⟨⟨fun j => (hpq j).1.1, fun j => (hpq j).1.2.le⟩,
    ⟨fun j => (hpq j).2.1, fun j => (hpq j).2.2.le⟩⟩, rfl⟩

theorem period_neighborhood_measurable_finite_volume : number_field_differential_condition_3 := by
  intro g τ r hτ
  refine ⟨ComplexDifferentialRank.measurable_set_period_neighborhood hτ r, ?_⟩
  have hK : IsCompact (period_coordinates τ ''
      (Set.Icc (0 : Fin g → ℝ) (fun _ => r) ×ˢ Set.Icc (0 : Fin g → ℝ) (fun _ => r))) :=
    (isCompact_Icc.prod isCompact_Icc).image (continuous_period_map τ)
  exact (measure_mono (period_image_of_boxes τ r)).trans_lt hK.measure_lt_top

end w_arith.AbelianHeights_1
