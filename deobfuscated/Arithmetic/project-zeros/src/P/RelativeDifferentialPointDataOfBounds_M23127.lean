module

public import P.ExistsAnnihilatorModPrincipal_M91504
public import P.ResidueSpecializationApply_M36560
public import P.MulLowerLeError_M75811
public import P.ObservableRelationPrimePowerZeroOne_M72875

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem approximation_mono_1 {E : BlowupSequenceOpenCover L} {m r : ℕ} {δ δ' : ℝ} {a : galois_weight_type L} (hδ : δ ≤ δ')
    (h : E.galois_weight_condition m r δ a) : E.galois_weight_condition m r δ' a :=
  fun hs X H h_ne_zero_374 => (h hs X H h_ne_zero_374).trans hδ

private theorem relative_differential_point_data_of_bounds {E : BlowupSequenceOpenCover L} {m r q : ℕ} (h : E.RelativeDifferentialPointData m r q) : E.RelativeDifferentialPointData m r E.top := by
  have hq : q ≤ E.top := by
    rcases h.2.2 with h3 | h3
    · have h_le_468 : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
      exact le_trans (Nat.le_mul_of_pos_right q h_le_468) h3
    · exact h3.le
  exact ⟨h.1.trans (by exact_mod_cast hq), h.2.1.trans hq, Or.inr rfl⟩

private theorem inv_pow_antitone_1 {Z : ℝ} (int_109 : 1 ≤ Z) {k k' : ℕ} (h : k ≤ k') : (Z ^ k')⁻¹ ≤ (Z ^ k)⁻¹ :=
  inv_anti₀ (pow_pos (lt_of_lt_of_le one_pos int_109) _) (pow_le_pow_right₀ int_109 h)

theorem galois_weight_bound_of_power : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ (m r : ℕ) (a : galois_weight_type L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → galois_weight_type.power_series_evaluation_condition E.g m a → (r : ℝ) ≤ E.Z ^ 3 →
      E.galois_weight_condition m r (E.Z ^ k')⁻¹ a → E.galois_weight_bound_1 m r (E.Z ^ k)⁻¹ a := by
  intro k
  obtain ⟨c₁, h₁⟩ := AdelicIntegration_2.relative_differential_point_comparison (L := L) (k + 3)
  obtain ⟨k₂, c₂, h₂⟩ := AdelicIntegration_2.relative_differential_residue_bound (L := L) (k + 3)
  refine ⟨max k₂ (k + 3), max c₁ c₂, ?_⟩
  intro E hE m r a hm h_loc_17113 hmn ha hr hT q q' _ _ X X' hq hq' hX hX' hres
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  have hτ : 0 < E.sc.τ := E.sc.tau_pos
  set ε : ℝ := (E.Z ^ (k + 3))⁻¹ with hε
  have hε0 : 0 ≤ ε := by positivity
  have hT₂ : E.galois_weight_condition m r (E.Z ^ k₂)⁻¹ a :=
    approximation_mono_1 (inv_pow_antitone_1 map_zeta_ratio (le_max_left _ _)) hT
  have hT₃ : E.galois_weight_condition m r ε a := approximation_mono_1 (inv_pow_antitone_1 map_zeta_ratio (le_max_right _ _)) hT
  have lift : ∀ (q₀ : ℕ) [NeZero q₀] (X₀ : characteristic_locus → mem_of_coordinate_extension E.w.D q₀), E.RelativeDifferentialPointData m r q₀ → siegel_uniformization_1 X₀ →
      ∃ Y : characteristic_locus → mem_of_coordinate_extension E.w.D E.top, siegel_uniformization_1 Y ∧ thi_100 (fun o => E.exists_residue_specialization r Y o ≠ E.exists_residue_specialization r X₀ o) ≤ E.sc.τ / 16 ∧
        dist (E.commute_or_bounded_common_multiple a q₀ X₀) (E.commute_or_bounded_common_multiple a E.top Y) ≤ ε := by
    intro q₀ _ X₀ hq₀ h_le_5730
    rcases hq₀.2.2 with hqt | hqt
    · exact h₂ E (hE.mono (le_max_right _ _)) m r a hm h_loc_17113 hmn ha hr hT₂ q₀ X₀ hq₀ hqt h_le_5730
    · subst hqt
      refine ⟨X₀, h_le_5730, ?_, ?_⟩
      · rw [ModularMeasure_3.measure_eq_zero_of_forall_not_1 (fun o h => h rfl)]
        positivity
      · exact le_of_eq_of_le (dist_eq_zero.mpr rfl) hε0
  obtain ⟨Y, hY, h_loc_23723, h_le_8416⟩ := lift q X hq hX
  obtain ⟨Y', hY', h_arg_10770, h_diff_63⟩ := lift q' X' hq' hX'
  have h_loc_5683 : thi_100 (fun o => E.exists_residue_specialization r Y o ≠ E.exists_residue_specialization r Y' o) ≤ E.sc.τ / 4 := by
    have h12 : thi_100 (fun o => E.exists_residue_specialization r Y o ≠ E.exists_residue_specialization r X' o) ≤ E.sc.τ / 16 + E.sc.τ / 8 :=
      ModularMeasure_3.measure_le_add_of_cover h_loc_23723 hres (fun o h1 h2 h3 => h3 ((not_not.mp h1).trans (not_not.mp h2)))
    have h_loc_14675 : thi_100 (fun o => E.exists_residue_specialization r Y o ≠ E.exists_residue_specialization r Y' o) ≤ (E.sc.τ / 16 + E.sc.τ / 8) + E.sc.τ / 16 :=
      ModularMeasure_3.measure_le_add_of_cover h12 h_arg_10770 (fun o h1 h2 h3 => h3 ((not_not.mp h1).trans (not_not.mp h2).symm))
    linarith
  have hmid := h₁ E (hE.mono (le_max_left _ _)) m r a hm h_loc_17113 hmn ha hr (relative_differential_point_data_of_bounds hq) ε hT₃ Y Y' hY hY' h_loc_5683
  have h_lt_1098 : 5 * ε ≤ (E.Z ^ k)⁻¹ := by
    have h_loc_23581 : (5 : ℝ) ≤ E.Z ^ 3 :=
      le_trans (by norm_num) (le_trans E.number_field_measure_eq (le_self_pow₀ map_zeta_ratio (by norm_num)))
    have hpos : 0 < E.Z ^ k := pow_pos (lt_of_lt_of_le one_pos map_zeta_ratio) _
    rw [hε, pow_add, mul_inv, ← mul_assoc, mul_comm 5, mul_assoc]
    calc (E.Z ^ k)⁻¹ * (5 * (E.Z ^ 3)⁻¹) ≤ (E.Z ^ k)⁻¹ * 1 := by
          gcongr
          rw [mul_inv_le_iff₀ (by positivity)]
          linarith
      _ = (E.Z ^ k)⁻¹ := mul_one _
  calc dist (E.commute_or_bounded_common_multiple a q X) (E.commute_or_bounded_common_multiple a q' X')
      ≤ dist (E.commute_or_bounded_common_multiple a q X) (E.commute_or_bounded_common_multiple a E.top Y) + dist (E.commute_or_bounded_common_multiple a E.top Y) (E.commute_or_bounded_common_multiple a E.top Y') +
          dist (E.commute_or_bounded_common_multiple a E.top Y') (E.commute_or_bounded_common_multiple a q' X') := dist_triangle4 _ _ _ _
    _ ≤ ε + (2 * ε + ε) + ε := by
          rw [dist_comm (E.commute_or_bounded_common_multiple a E.top Y')]
          gcongr
    _ = 5 * ε := by ring
    _ ≤ (E.Z ^ k)⁻¹ := h_lt_1098

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

end
