module
public import P.FiniteGroupCoordinateComparison_M87540
public import P.FilteredGeneratorOfObservable_M76009
public import P.MapEqOfBasisCoordinatesEq_M16697
public import P.BoundedParameterSetFamily_M35002
public import P.BilinearFormLeSumForm_M11992

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace com_125.Field.Quantitative_1.subspace_bound_condition
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_ball_data_threshold_1 (hH : galois_field_measure_condition L) : ∃ c₂ : ℕ, ∀ c : ℕ, c₂ ≤ c →
    ∀ (cF : ℕ) (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (measure_eq_2 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : PadicComplexValuation L) (κ : Type)
      [Fintype κ] [DecidableEq κ] (K : UltrascaleBallData w c cF sc g measure_eq_2 σ p κ) (N : κ → ℕ) [∀ α, NeZero (N α)] (hN : K.U.SmallRangeSequence N), (∀ α, K.RelativeDifferentialPointData (N α)) →
    ∀ iterated_ratio_closure : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (N α), siegel_uniformization_1 (fun o α => iterated_ratio_closure α o) →
    ∀ t : κ → ℝ≥0, (∀ α, t α ≤ 1) →
      ∑ α, (t α : ℝ) * (weight_family_integral 1 (scaled_ball_weight g (K.iA α) (padic_place_weight p)) - sc.T ^ (-4 : ℤ)) ≤
        matrix_family_bilinear_form (w.map_105 p (K.U.small_range_observable N hN iterated_ratio_closure)) (exists_iterate_close_to_constant (w.A.res p.1.P) (fun α => residue_coordinates p (iterated_ratio_closure α)) t) := by
  obtain ⟨c₁, h₁⟩ := LocalFieldMeasure.exists_galois_ball_threshold hH
  refine ⟨c₁, fun c hc cF w sc g measure_eq_2 σ p κ _ _ K N _ hN h_le_8100 iterated_ratio_closure hU t _ => ?_⟩
  have key := h₁ c hc cF w sc g measure_eq_2 σ p κ K N hN h_le_8100 iterated_ratio_closure hU
  calc ∑ α, (t α : ℝ) * (weight_family_integral 1 (scaled_ball_weight g (K.iA α) (padic_place_weight p)) - sc.T ^ (-4 : ℤ))
      ≤ ∑ α, (t α : ℝ) * matrix_family_bilinear_form (w.map_105 p (K.U.small_range_observable N hN iterated_ratio_closure)) (witt_lift_matrix_condition (w.A.res p.1.P) (residue_coordinates p (iterated_ratio_closure α))) :=
        Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_left (key α) (t α).coe_nonneg
    _ = ∑ α, matrix_family_bilinear_form (t α • witt_lift_matrix_condition (w.A.res p.1.P) (residue_coordinates p (iterated_ratio_closure α))) (w.map_105 p (K.U.small_range_observable N hN iterated_ratio_closure)) := by
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [bilinear_form_smul_left, matrix_family_pairing_comm]
    _ ≤ matrix_family_bilinear_form (prime_power_fiber_scaling_finset_sum Finset.univ fun α => t α • witt_lift_matrix_condition (w.A.res p.1.P) (residue_coordinates p (iterated_ratio_closure α)))
          (w.map_105 p (K.U.small_range_observable N hN iterated_ratio_closure)) :=
        com_125.Cone.PrimeSampling.bilinear_form_le_sum_form _ _ _
    _ = matrix_family_bilinear_form (w.map_105 p (K.U.small_range_observable N hN iterated_ratio_closure)) (exists_iterate_close_to_constant (w.A.res p.1.P) (fun α => residue_coordinates p (iterated_ratio_closure α)) t) := by
        rw [matrix_family_pairing_comm]; rfl

theorem exists_uniform_ball_threshold_1 (hH : galois_field_measure_condition L) : ∃ c₂ : ℕ, ∀ c : ℕ, c₂ ≤ c →
    ∀ (cF : ℕ) (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (measure_eq_2 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : PadicComplexValuation L) (κ : Type)
      [Fintype κ] [DecidableEq κ] (K : UltrascaleBallData w c cF sc g measure_eq_2 σ p κ) (α₀ : κ) (N : κ → ℕ) [∀ α, NeZero (N α)] (hN : K.U.SmallRangeSequence N), (∀ α, K.RelativeDifferentialPointData (N α)) →
    ∀ (iterated_ratio_closure : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (N α)) (h_arg_7831 : ℕ) [NeZero h_arg_7831] (X : characteristic_locus → mem_of_coordinate_extension w.D (N α₀))
      (Y : characteristic_locus → mem_of_coordinate_extension w.D h_arg_7831), K.RelativeDifferentialPointData h_arg_7831 → h_arg_7831 * K.Γ ≤ N α₀ →
      siegel_uniformization_1 (fun o => ((fun α : {α // α ≠ α₀} => iterated_ratio_closure α o), X o, Y o)) →
    ∀ u : 𝓞 L, p.1.ι u ≠ 0 → Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2 →
      iterated_ratio_closure α₀ = w.galois_translate 1 X (fun o => u * w.conjugate_integer_family 1 Y o) →
      matrix_family_bilinear_form (w.map_105 p (K.U.small_range_observable N hN iterated_ratio_closure)) (witt_lift_matrix_condition (w.A.res p.1.P) X) ≤ 6 * (4 * sc.T ^ (-9 : ℤ)) * √sc.T := by
  obtain ⟨c₁, hR⟩ := exists_galois_ball_threshold_3 hH
  obtain ⟨c₃, int_109⟩ := LocalFieldMeasure.exists_uniform_ball_threshold hH
  refine ⟨max c₁ c₃, fun c hc cF w sc g measure_eq_2 σ p κ _ _ K α₀ N _ hN h_le_8100 iterated_ratio_closure h_arg_7831 _ X Y h_loc_11452 _ hU u hu _ h_loc_20222 => ?_⟩
  obtain ⟨h_loc_21316, h_loc_10636⟩ := LocalFieldMeasure.differential_coordinate_bound K α₀ N h_le_8100 iterated_ratio_closure h_arg_7831 X Y h_loc_11452 hU u hu h_loc_20222
  have hXY : siegel_uniformization_1 (fun o => (X o, Y o)) := siegel_uniformization_1.snd hU
  have h_le_5808 : siegel_uniformization_1 X := siegel_uniformization_1.exists_level_three_translate hXY
  have h_mem_592 : siegel_uniformization_1 (fun o => fun α : {α // α ≠ α₀} => iterated_ratio_closure α o) := siegel_uniformization_1.exists_level_three_translate hU
  have h_loc_9544 : Indep (fun o => fun α : {α // α ≠ α₀} => iterated_ratio_closure α o) X :=
    (siegel_uniformization_1.alg_100 hU).mono (fun _ _ h => h) (fun _ _ h => congrArg Prod.fst h)
  obtain ⟨L₀, h_arg_10147, -, h_arg_5456, hdist⟩ :=
    hR c (le_of_max_le_left hc) cF w sc g measure_eq_2 σ p κ K α₀ N hN h_le_8100 iterated_ratio_closure h_loc_21316 X h_le_5808.1 h_loc_10636
  have h0 := int_109 c (le_of_max_le_right hc) cF w sc g measure_eq_2 σ p κ K α₀ N hN h_le_8100 iterated_ratio_closure X h_le_5808 h_mem_592 h_loc_9544 L₀ h_arg_10147 h_arg_5456
  set y := w.map_105 p (K.U.small_range_observable N hN iterated_ratio_closure)
  set y' := w.map_105 p (K.U.small_range_observable N hN (Function.update iterated_ratio_closure α₀ L₀))
  set F := witt_lift_matrix_condition (w.A.res p.1.P) X
  have h_loc_6445 : isi_100 F ≤ √sc.T := by
    have h1 : isi_100 F ^ 2 = Real.log (Fintype.card (mem_of_coordinate_extension w.D (N α₀))) := by
      rw [local_value_sq_eq h_le_5808.1, h_le_5808.H]
    have h2 : Real.log (Fintype.card (mem_of_coordinate_extension w.D (N α₀))) ≤ sc.T := by
      rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
      have hs := (h_le_8100 α₀).2.2.2
      have : measure_eq_2 ≤ sc.T := by
        rw [K.T_eq]; exact le_self_pow₀ (by linarith [K.hundred_le_parameter]) (by norm_num)
      linarith
    rw [← Real.sqrt_sq (matrix_norm_nonneg F), h1]
    exact Real.sqrt_le_sqrt h2
  have hsub : matrix_family_bilinear_form F y - matrix_family_bilinear_form F y' ≤ isi_100 F * dist y y' := pairing_sub_le_dist_mul_norm F y y'
  have hd : dist y y' ≤ 6 * (4 * sc.T ^ (-9 : ℤ)) := by rw [dist_comm]; exact hdist
  rw [matrix_family_pairing_comm F y, matrix_family_pairing_comm F y'] at hsub
  calc matrix_family_bilinear_form y F ≤ matrix_family_bilinear_form y' F + isi_100 F * dist y y' := by linarith
    _ ≤ 0 + √sc.T * (6 * (4 * sc.T ^ (-9 : ℤ))) :=
        add_le_add h0 (mul_le_mul h_loc_6445 hd dist_nonneg         (Real.sqrt_nonneg _))
    _ = 6 * (4 * sc.T ^ (-9 : ℤ)) * √sc.T := by ring

end com_125.Field.Quantitative_1.subspace_bound_condition
