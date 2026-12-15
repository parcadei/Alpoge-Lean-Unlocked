module
public import P.ExtendedAuxiliaryPolynomialBounds_M14356
public import P.ConeNormLeAddDist_M03134
public import P.UniformizationOfEncodingBounds_M69489
public import P.OneLeUltrascaleHeight_M69196
public import P.UniformCoordinatesAndExtension_M77035

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldMeasure_6.ArithmeticMetricNullity
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem cone_sum_le_add {E : BlowupSequenceOpenCover L} (x y : E.w.W.M.F) : isi_100 (x ⊞₂ y) ≤ isi_100 x + isi_100 y := by
  have h1 : dist (x ⊞₂ y) x = isi_100 y := by
    rw [dist_comm]
    exact MetricCone.dist_add_right_1 x y
  have h2 := dist_triangle (x ⊞₂ y) x 0
  change dist (x ⊞₂ y) 0 ≤ dist x 0 + isi_100 y
  linarith

theorem local_test_sum_le {E : BlowupSequenceOpenCover L} {ι : Type} (s : Finset ι) (u : ι → E.w.W.M.F) :
    isi_100 (prime_power_fiber_scaling_finset_sum s u) ≤ ∑ i ∈ s, isi_100 (u i) := by
  unfold prime_power_fiber_scaling_finset_sum
  rw [← Finset.sum_map_toList]
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (cone_sum_le_add _ _).trans (by linarith)

theorem sum_character_empty {E : BlowupSequenceOpenCover L} (u : Empty → E.w.W.M.F) : prime_power_fiber_scaling_finset_sum Finset.univ u = 0 := by
  simp [prime_power_fiber_scaling_finset_sum]

theorem sum_character_unit {E : BlowupSequenceOpenCover L} (u : Unit → E.w.W.M.F) : prime_power_fiber_scaling_finset_sum Finset.univ u = u () := by
  simp [prime_power_fiber_scaling_finset_sum]

theorem bounded_weighted_family_estimate : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c → ∀ F : E.ArithmeticMeasureIndices, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ w : Fin F.M → ℝ≥0, w ≤ 1 → E.ultrafilter_bounded (F.ExtendedAuxiliaryPolynomialBounds w) ∧ (F.ExtendedAuxiliaryPolynomialBounds w).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧ isi_100 (F.ExtendedAuxiliaryPolynomialBounds w) ≤ E.Z ^ (κ + 1) := by
  intro κ
  obtain ⟨c₁, h₁⟩ := ExtendedRiemannHypothesis_1.AdelicMeasure.joint_coordinate_measure (L := L) κ
  obtain ⟨c₂, h₂⟩ := ArchimedeanMeasure_2.exists_arithmetic_measure_indices (L := L)
  obtain ⟨c₃, h₃⟩ := ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.exists_uniform_index_card_bound (L := L) 0
  refine ⟨max c₁ (max c₂ c₃), fun E hE F hM w hw => ?_⟩
  have h_loc_9427 : E.AffineRelationSystem c₁ := hE.mono (le_max_left _ _)
  have h_loc_11752 : E.AffineRelationSystem c₂ := hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))
  have h_loc_13482 : E.AffineRelationSystem c₃ := hE.mono (le_trans (le_max_right _ _) (le_max_right _ _))
  have int_109 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  have h_loc_15316 : E.EncodingSizeBounds F.m F.c F.q := (h₂ E h_loc_11752 F).1 F.c (by simp) F.q (by simp)
  have hU : ∀ k, siegel_uniformization_1 (E.add_residue_representatives F.X (F.sequence_index_bound k)) := (OptionalRootIndices.uniform_coordinates_and_extension F).2.2.1
  have hT : E.ultrafilter_bounded (F.ExtendedAuxiliaryPolynomialBounds w) := by
    have h := h₁ E h_loc_9427 (ν := Fin F.M) (μ := Empty) F.m (fun _ => F.c) (fun _ => F.q)
      (fun k => E.add_residue_representatives F.X (F.sequence_index_bound k)) (fun _ => PUnit) (fun j => j.elim) w (fun _ => 0)
      (by simpa using hM) (by simp; positivity) (fun _ => h_loc_15316) hU (fun j => j.elim) (fun j => j.elim)
      (fun k => hw k) (fun j => j.elim)
    rw [sum_character_empty, box_zero_eq_top] at h
    exact h
  refine ⟨hT, hT.1.1, ?_⟩
  have h_loc_24255 : ∀ k, isi_100 (F.arithmetic_analytic_parametrization_base_change k) ≤ E.Z := by
    intro k
    have h := h₃ E h_loc_13482 (ν := Unit) F.m (fun _ => F.c) (fun _ => F.q) (fun _ => E.add_residue_representatives F.X (F.sequence_index_bound k))
      (by simp) (fun _ => h_loc_15316) (fun _ => hU k)
    simpa [BlowupSequenceOpenCover.residue_family_element, sum_character_unit, ArithmeticMeasureIndices.arithmetic_analytic_parametrization_base_change] using h
  calc isi_100 (F.ExtendedAuxiliaryPolynomialBounds w) ≤ ∑ k, isi_100 (w k • F.arithmetic_analytic_parametrization_base_change k) := local_test_sum_le _ _
    _ ≤ ∑ _k : Fin F.M, E.Z := by
        gcongr with k
        rw [gauss_valuation_smul]
        have hwk : (w k : ℝ) ≤ 1 := by exact_mod_cast hw k
        have hn := matrix_norm_nonneg (F.arithmetic_analytic_parametrization_base_change k)
        nlinarith [h_loc_24255 k, (w k).2]
    _ = F.M * E.Z := by simp
    _ ≤ E.Z ^ κ * E.Z := by gcongr
    _ = E.Z ^ (κ + 1) := by ring

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldMeasure_6.ArithmeticMetricNullity

end
