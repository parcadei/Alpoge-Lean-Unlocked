module

public import P.ExistsResidueSpecialization_M80458
public import P.PresentationSupportRestriction_M68555
public import P.FrameReciprocalIdentity_M84813
public import P.UniformSingleCoordinate_M44247
public import P.ExistsUniformAffineRelationBound_M42479
public import P.ObservableRelationPrimePowerZeroOne_M72875
public import P.PrimePowerLiftConditionReindex_M74183
public import P.DifferentialCoverTransform_M59972
public import P.ResidueMapPreservesInvariants_M93060

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArchimedeanVolume
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field ArithmeticVolume_5

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]


theorem ari_101 (E : BlowupSequenceOpenCover L) (hcR : 2 ≤ E.nat_matrix_to_real) (hZT : E.Z ≤ E.sc.T) :
    16 * (Fintype.card E.w.D : ℝ) ≤ E.sc.τ * E.Υ ∧ (100 : ℝ) ≤ E.Υ ∧ E.sc.lo ≤ (E.Υ : ℝ) ∧ 1 ≤ E.sc.lo := by
  have pol_110 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_thirtieth_power
  have hW := E.log_terms_le_fractional_powers.1.2
  have hβ : 1 ≤ E.g.β := le_trans (one_le_pow₀ pol_110) hW.2.2.1
  have h_mem_2083 : 1 ≤ E.g.β * E.sc.T := one_le_mul_of_one_le_of_one_le hβ pol_110
  have h_le_3419 : (E.g.β * E.sc.T) ^ 2 ≤ E.sc.lo := (pow_le_pow_right₀ h_mem_2083 hcR).trans hW.2.2.2.1
  have h_le_1780 : 1 ≤ E.sc.lo := le_trans (one_le_pow₀ h_mem_2083) h_le_3419
  have h_loc_19922 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by rw [BlowupSequenceOpenCover.Υ, Nat.cast_pow]; exact E.lower_scale_sq_le_prime_pow
  have h_le_8717 : E.sc.lo ≤ (E.Υ : ℝ) := (le_self_pow₀ h_le_1780 (by norm_num)).trans h_loc_19922
  have hsq : E.g.β * E.sc.T ≤ (E.g.β * E.sc.T) ^ 2 := le_self_pow₀ h_mem_2083 (by norm_num)
  have h_loc_22088 : E.sc.T ≤ E.g.β * E.sc.T := le_mul_of_one_le_left (by linarith) hβ
  have hdP : (Fintype.card E.w.D : ℝ) ≤ (E.P : ℝ) ^ Fintype.card E.w.D := by
    have h1 := Nat.lt_two_pow_self (n := Fintype.card E.w.D)
    have h2 : 2 ^ Fintype.card E.w.D ≤ E.P ^ Fintype.card E.w.D :=
      Nat.pow_le_pow_left (le_trans (by norm_num) E.five_le_of_matrix_bound) _
    exact_mod_cast (h1.le.trans h2)
  have h_loc_24193 : (Fintype.card E.w.D : ℝ) ≤ E.sc.T := (hdP.trans E.pow_le).trans hZT
  have h_loc_15369 : E.g.β⁻¹ ≤ E.sc.τ := E.log_terms_le_fractional_powers.1.1.2
  have h_ne_zero_1056 : 0 < E.g.β := by linarith
  have h1 : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 2 ≤ E.sc.τ * E.Υ :=
    mul_le_mul h_loc_15369 (h_le_3419.trans h_le_8717) (by positivity) E.sc.tau_pos.le
  have h2 : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 2 = E.g.β * E.sc.T ^ 2 := by field_simp
  have h3 : E.sc.T ^ 2 ≤ E.g.β * E.sc.T ^ 2 := le_mul_of_one_le_left (by positivity) hβ
  have h4 : 16 * E.sc.T ≤ E.sc.T ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith [E.sc.hundred_le_thirtieth_power]) (by linarith)
  exact ⟨by linarith, by linarith [E.sc.hundred_le_thirtieth_power], h_le_8717, h_le_1780⟩

theorem relative_deficit_le {d τ Υ q Ω p : ℝ} (hd : 0 ≤ d) (hτ : 0 < τ) (h_loc_5726 : 16 * d ≤ τ * Υ) (h_le_468 : 1 ≤ Υ)
    (hq : 0 < q) (h_mem_1223 : q - Ω ≤ p) (hp : 0 ≤ p) (h_arg_6910 : p * Υ ^ 2 ≤ q) : d * (q - Ω) / q ≤ τ / 16 := by
  rw [div_le_iff₀ hq]
  have e1 : d * (q - Ω) ≤ d * p := mul_le_mul_of_nonneg_left h_mem_1223 hd
  have e2 : 16 * d * p ≤ τ * Υ * p := mul_le_mul_of_nonneg_right h_loc_5726 hp
  have spe_100 : 0 ≤ τ * p * (Υ * (Υ - 1)) := mul_nonneg (mul_nonneg hτ.le hp) (mul_nonneg (by linarith) (by linarith))
  have finite_prime_condition_of_max_valuation_diff : τ * (p * Υ ^ 2) ≤ τ * q := mul_le_mul_of_nonneg_left h_arg_6910 hτ.le
  linear_combination e1 + e2 / 16 + spe_100 / 16 + finite_prime_condition_of_max_valuation_diff / 16

theorem relative_gap_le {d τ Υ q t s : ℝ} (hd : 0 ≤ d) (hτ : 0 < τ) (h_loc_5726 : 16 * d ≤ τ * Υ) (hq : 0 ≤ q)
    (ht : 0 < t) (polynomial_criterion_of_level_bounds : t - s ≤ q) (hqt : q * Υ ≤ t) : d * (t - s) / t ≤ τ / 16 := by
  rw [div_le_iff₀ ht]
  have e1 : d * (t - s) ≤ d * q := mul_le_mul_of_nonneg_left polynomial_criterion_of_level_bounds hd
  have e2 : 16 * d * q ≤ τ * Υ * q := mul_le_mul_of_nonneg_right h_loc_5726 hq
  have finite_prime_condition_of_max_valuation_diff : τ * (q * Υ) ≤ τ * t := mul_le_mul_of_nonneg_left hqt hτ.le
  linear_combination e1 + e2 / 16 + finite_prime_condition_of_max_valuation_diff / 16

theorem mul_lower_le_error {y lo Υ q Ω p : ℝ} (hlo : lo ≤ Υ) (hle_130 : 0 ≤ lo) (h_le_468 : 100 ≤ Υ) (polynomial_descent_of_dehomogenization : y * Υ ^ 2 ≤ q)
    (h_mem_1223 : q - Ω ≤ p) (h_arg_6910 : p * Υ ^ 2 ≤ q) (hq : 0 < q) (h_ne_zero_348 : 0 ≤ Ω) : y * lo ≤ Ω := by
  rcases le_or_gt 0 y with hy | hy
  · have h_loc_7122 : 0 ≤ Υ := by linarith
    have h_le_7577 : y * lo * Υ ≤ q := by
      have : y * lo * Υ ≤ y     * Υ ^ 2 := by
        rw [mul_assoc, sq];     exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlo h_loc_7122) hy
      exact this.trans polynomial_descent_of_dehomogenization
    have h_le_8080 : 0 < Υ ^ 2 := by positivity
    have e1 : y * lo * Υ ^ 2    ≤ q * Υ := by
      rw [sq, ← mul_assoc];     exact mul_le_mul_of_nonneg_right h_le_7577 h_loc_7122
    have f1 : (q - Ω) * Υ ^     2 ≤ p * Υ ^ 2 := mul_le_mul_of_nonneg_right h_mem_1223 (sq_nonneg _)
    have f2 : 0 ≤ q * (Υ ^ 2    - Υ - 1) := mul_nonneg hq.le (by nlinarith)
    have e2 : q * Υ ≤ Ω * Υ     ^ 2 := by linear_combination f1 + h_arg_6910 + f2
    exact le_of_mul_le_mul_right (e1.trans e2) h_le_8080
  · have : y * lo ≤ 0 := mul_nonpos_iff.mpr (Or.inr ⟨hy.le, hle_130⟩)
    linarith

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArchimedeanVolume

namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.AdelicIntegration_2
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field ArithmeticVolume_5 ArchimedeanVolume

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem relative_differential_residue_bound : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ (m r : ℕ) (a : galois_weight_type L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → galois_weight_type.power_series_evaluation_condition E.g m a → (r : ℝ) ≤ E.Z ^ 3 →
      E.galois_weight_condition m r (E.Z ^ k')⁻¹ a → ∀ (q : ℕ) [NeZero q] (X : characteristic_locus → mem_of_coordinate_extension E.w.D q), E.RelativeDifferentialPointData m r q →
        q * E.Υ ≤ E.top → siegel_uniformization_1 X →
        ∃ Y : characteristic_locus → mem_of_coordinate_extension E.w.D E.top, siegel_uniformization_1 Y ∧ thi_100 (fun o => E.exists_residue_specialization r Y o ≠ E.exists_residue_specialization r X o) ≤ E.sc.τ / 16 ∧
          dist (E.commute_or_bounded_common_multiple a q X) (E.commute_or_bounded_common_multiple a E.top Y) ≤ (E.Z ^ k)⁻¹ := by
  intro k
  obtain ⟨k₁, c₁, hC⟩ := ModularMeasure_2.presentation_support_restriction (L := L) (k + 1)
  refine ⟨k₁ + 1, c₁ + k + k₁ + 10, ?_⟩
  intro E hE m r a hm h_loc_17113 hmn ha hr hRT q _ X hs h_loc_1951 hX
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  have pol_110 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_thirtieth_power
  have hZT : E.Z ≤ E.sc.T := (le_self_pow₀ map_zeta_ratio (by omega : c₁ + k + k₁ + 10 ≠ 0)).trans hE.2.1
  have hcR : c₁ + k + k₁ + 10 ≤ E.nat_matrix_to_real := hE.1
  have h_le_7831 : E.AffineRelationSystem 7 := hE.mono (by omega)
  have h_loc_2087 : 0 < E.P ^ r := pow_pos (lt_of_lt_of_le (by norm_num) E.five_le_of_matrix_bound) r
  haveI : NeZero (E.P ^ r) := ⟨h_loc_2087.ne'⟩
  have h_loc_14692 : r ≤ ⌈E.Z ^ 5⌉₊ := by
    have h_le_2910 : E.Z ^ 3 ≤ E.Z ^ 5 := pow_le_pow_right₀ map_zeta_ratio (by norm_num)
    exact_mod_cast hr.trans (h_le_2910.trans (Nat.le_ceil _))
  obtain ⟨h_loc_5726, h_arg_5779, h_le_8717, h_le_1780⟩ := ari_101 E (by omega) hZT
  have h_le_6670 : 1 ≤ E.Υ := by exact_mod_cast (by linarith : (1 : ℝ) ≤ E.Υ)
  have h_le_3611 : E.P ^ r ≤ q := le_trans (Nat.le_mul_of_pos_right _ (pow_pos (by omega) 2)) hs.2.1
  have h_le_3273 : q ≤ E.top := le_trans (Nat.le_mul_of_pos_right _ (by omega)) h_loc_1951
  obtain ⟨Ω, h_arg_14319⟩ : ∃ Ω, Ω = E.P ^ r * (q / E.P ^ r) := ⟨_, rfl⟩
  have h_loc_12415 : Ω ≤ q := h_arg_14319 ▸ Nat.mul_div_le q _
  have h_mem_1223 : q < Ω + E.P ^ r := by
    have h1 := Nat.div_add_mod q (E.P ^ r)
    have h2 := Nat.mod_lt q h_loc_2087
    rw [h_arg_14319]; linarith
  have h_ne_zero_348 : 0 < Ω := h_arg_14319 ▸ Nat.mul_pos h_loc_2087 (Nat.div_pos h_le_3611 h_loc_2087)
  have h_loc_24964 : E.P ^ r ∣ Ω := h_arg_14319 ▸ Dvd.intro _ rfl
  have h_le_6973 : Ω ≤ E.top := h_loc_12415.trans h_le_3273
  obtain ⟨M, h_arg_5284⟩ : ∃ M, M = E.top / Ω := ⟨_, rfl⟩
  have h_le_7908 : Ω * M ≤ E.top := h_arg_5284 ▸ Nat.mul_div_le _ _
  have h_lt_48 : E.top < Ω * M + Ω := by
    have h1 := Nat.div_add_mod E.top Ω
    have h2 := Nat.mod_lt E.top h_ne_zero_348
    rw [h_arg_5284]; linarith
  have first_period_eq : 0 < M := h_arg_5284 ▸ Nat.div_pos h_le_6973 h_ne_zero_348
  haveI : NeZero Ω := ⟨h_ne_zero_348.ne'⟩
  haveI : NeZero M := ⟨first_period_eq.ne'⟩
  haveI : NeZero (Ω * M) := ⟨(Nat.mul_pos h_ne_zero_348 first_period_eq).ne'⟩
  have h_loc_23741 : E.P ^ r ∣ E.top := pow_dvd_pow _ h_loc_14692
  have hqr : (0 : ℝ) < q := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne q))
  have h_loc_5220 : (q : ℝ) - Ω ≤ ((E.P ^ r : ℕ) : ℝ) := by
    have : (q : ℝ) < Ω + ((E.P ^ r : ℕ) : ℝ) := by exact_mod_cast h_mem_1223
    linarith
  have h_loc_14478 : ((E.P ^ r : ℕ) : ℝ) * (E.Υ : ℝ) ^ 2 ≤ q := by exact_mod_cast hs.2.1
  have h_loc_8885 : (q : ℝ) * E.Υ ≤ E.top := by exact_mod_cast h_loc_1951
  have h_le_6804 : (Ω : ℝ) ≤ q := by exact_mod_cast h_loc_12415
  have h_loc_19499 : (E.top : ℝ) - ((Ω * M : ℕ) : ℝ) ≤ Ω := by
    have : (E.top : ℝ) < ((Ω * M : ℕ) : ℝ) + Ω := by exact_mod_cast h_lt_48
    linarith
  have h_ne_zero_8 : (0 : ℝ) < E.top := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne E.top))
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
  have h_loc_7122 : (0 : ℝ) ≤ E.Υ := Nat.cast_nonneg _
  have h_loc_22804 : (0 : ℝ) ≤ ((E.P ^ r : ℕ) : ℝ) := Nat.cast_nonneg _
  have hA : (Fintype.card E.w.D : ℝ) * ((q : ℝ) - Ω) / q ≤ E.sc.τ / 16 :=
    relative_deficit_le has_matrix_derivative_at_ratio E.sc.tau_pos h_loc_5726 (by linarith) hqr h_loc_5220 h_loc_22804 h_loc_14478
  have hB : (Fintype.card E.w.D : ℝ) * ((E.top : ℝ) - ((Ω * M : ℕ) : ℝ)) / E.top ≤ E.sc.τ / 16 :=
    relative_gap_le has_matrix_derivative_at_ratio E.sc.tau_pos h_loc_5726 hqr.le h_ne_zero_8 (h_loc_19499.trans h_le_6804) h_loc_8885
  have h_loc_24615 : E.sc.Y ^ m * E.sc.lo ≤ (Ω : ℝ) :=
    mul_lower_le_error h_le_8717 (by linarith) h_arg_5779 hs.1 h_loc_5220 h_loc_14478 hqr (Nat.cast_nonneg _)
  have h_le_5948 : SmallRangeSequence E.w E.sc m q :=
    small_range_of_scale_bounds E h_le_7831 (Nat.pos_of_ne_zero (NeZero.ne q)) h_le_3273 (h_loc_24615.trans h_le_6804)
  have h_loc_14512 : SmallRangeSequence E.w E.sc m Ω := small_range_of_scale_bounds E h_le_7831 h_ne_zero_348 h_le_6973 h_loc_24615
  have h_le_4871 : Ω ≤ Ω * M := Nat.le_mul_of_pos_right _ first_period_eq
  have h_loc_20024 : SmallRangeSequence E.w E.sc m (Ω * M) :=
    small_range_of_scale_bounds E h_le_7831 (Nat.mul_pos h_ne_zero_348 first_period_eq) h_le_7908 (h_loc_24615.trans (by exact_mod_cast h_le_4871))
  have h_ne_13 : SmallRangeSequence E.w E.sc m E.top :=
    small_range_of_scale_bounds E h_le_7831 (Nat.pos_of_ne_zero (NeZero.ne _)) le_rfl (h_loc_24615.trans (by exact_mod_cast h_le_6973))
  obtain ⟨h_arg_10458, _, _, f₁, hf₁⟩ := EquivariantArithmeticFamily.coordinate_residue_estimate (D := E.w.D) h_loc_12415
  obtain ⟨h_arg_14000, _, _, f₂, hf₂⟩ := EquivariantArithmeticFamily.exists_siegel_extension_kernel (D := E.w.D) h_le_7908
  obtain ⟨G, hG, hind⟩ := EquivariantArithmeticFamily.exists_independent_uniformization (fun _ : Fin 1 => X) (fun _ => hX.1)
    (h_arg_10458 × (mem_of_coordinate_extension E.w.D M × (h_arg_14000 × mem_of_coordinate_extension E.w.D (E.slice_count r))))
  have h_loc_4101 : siegel_uniformization_1 (exi_114 X G) :=
    ModularMeasure_3.uniformization_of_pair_transform hX hG (Indep.mono hind (fun ω ω' h => congrFun h 0) (ModularMeasure_3.random_variable_relation_refl G))
  have h_loc_22646 : siegel_uniformization_1 (exi_114 (exi_114 X (fun o => (G o).1)) (fun o => (G o).2)) :=
    FiniteMeasureModels.siegel_uniformization_comp_equiv h_loc_4101 (Equiv.prodAssoc _ _ _).symm
  obtain ⟨h_arg_6031, h_loc_15330⟩ := hf₁ X (fun o => (G o).1) (fun o => (G o).2) h_loc_22646
  set indexed_characteristic_locus : characteristic_locus → mem_of_coordinate_extension E.w.D Ω := fun o => f₁ (X o) (G o).1 with h_loc_23015
  set V : characteristic_locus → mem_of_coordinate_extension E.w.D M := fun o => (G o).2.1 with hV
  set H : characteristic_locus → mem_of_coordinate_extension E.w.D (E.slice_count r) := fun o => (G o).2.2.2 with hH
  have h_loc_19492 : siegel_uniformization_1 (exi_114 (exi_114 (ModularMeasure_2.lift indexed_characteristic_locus V) (fun o => (G o).2.2.1)) H) :=
    FiniteMeasureModels.siegel_uniformization_comp_equiv h_arg_6031 ((Equiv.prodAssoc _ _ _).symm.trans
      ((Equiv.prodCongr (coordinate_digit_equiv E.w.D Ω M) (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _).symm))
  obtain ⟨h_arg_14426, h_loc_19642⟩ := hf₂ (ModularMeasure_2.lift indexed_characteristic_locus V) (fun o => (G o).2.2.1) H h_loc_19492
  set weighted_pair_height : characteristic_locus → mem_of_coordinate_extension E.w.D E.top := fun o => f₂ (ModularMeasure_2.lift indexed_characteristic_locus V o) (G o).2.2.1 with h_loc_10002
  have h_loc_4745 : siegel_uniformization_1 (exi_114 V (exi_114 indexed_characteristic_locus H)) := by
    let e : mem_of_coordinate_extension E.w.D Ω × (mem_of_coordinate_extension E.w.D M × (h_arg_14000 × mem_of_coordinate_extension E.w.D (E.slice_count r))) ≃
        (mem_of_coordinate_extension E.w.D M × (mem_of_coordinate_extension E.w.D Ω × mem_of_coordinate_extension E.w.D (E.slice_count r))) × h_arg_14000 :=
      { toFun := fun x => ((x.2.1, (x.1, x.2.2.2)), x.2.2.1)
        invFun := fun y => (y.1.2.1, (y.1.1, (y.2, y.1.2.2)))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (E' := fun o => (G o).2.2.1) (FiniteMeasureModels.siegel_uniformization_comp_equiv h_arg_6031 e)
  have h_loc_366 : siegel_uniformization_1 (exi_114 indexed_characteristic_locus H) := FiniteMeasureModels.uniformization_right h_loc_4745
  have h_loc_21530 : siegel_uniformization_1 indexed_characteristic_locus := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 h_loc_366
  have hLU : siegel_uniformization_1 (ModularMeasure_2.lift indexed_characteristic_locus V) := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 h_loc_19492)
  have h_loc_415 : siegel_uniformization_1 weighted_pair_height := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 h_arg_14426
  set sequence_index_bound : characteristic_locus → mem_of_coordinate_extension E.w.D E.top := E.combine_residues_mod_target r indexed_characteristic_locus H E.top with hXs
  have h_loc_8456 : siegel_uniformization_1 sequence_index_bound := uniform_slice_pair E r h_loc_14692 h_loc_24964 indexed_characteristic_locus H h_loc_366
  have h_loc_24308 : observable_relation sequence_index_bound (exi_114 indexed_characteristic_locus H) := by
    intro ω ω' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have hres : ∀ j, E.exists_residue_specialization r indexed_characteristic_locus ω j = E.exists_residue_specialization r indexed_characteristic_locus ω' j := fun j => by rw [frame_reciprocal_identity, frame_reciprocal_identity, h1]
    funext j
    simp only [sequence_index_bound, BlowupSequenceOpenCover.combine_residues_mod_target, hres j, h2]
  have hres : thi_100 (fun o => E.exists_residue_specialization r sequence_index_bound o ≠ E.exists_residue_specialization r X o) ≤ E.sc.τ / 16 := by
    refine (ModularMeasure_3.event_functional_mono (fun o eva_108 => ?_)).trans (h_loc_15330.trans hA)
    by_contra hc
    push_neg at hc
    exact eva_108 ((specialize_combine E r h_loc_14692 indexed_characteristic_locus H o).trans (residue_specialization_congr E r indexed_characteristic_locus X o hc))
  have global_bound_of_local_estimates : SublatticeShiftAndTailConditions E.w E.sc E.nat_matrix_to_real E.B m a := ⟨hm, hmn, E.g, E.log_terms_le_fractional_powers, E.scaled_weight_le_bound, ha⟩
  have hc1 : 1 ≤ E.nat_matrix_to_real := le_trans (by omega) hcR
  have hτ2 : E.sc.τ / 16 ≤ E.sc.τ / 2 := by linarith [E.sc.tau_pos]
  have det_ne_zero_and_inverse_entry_bound : dist (E.commute_or_bounded_common_multiple a q X) (E.commute_or_bounded_common_multiple a Ω indexed_characteristic_locus) ≤ E.sc.e * E.sc.T ^ 2 := by
    refine (E.S.res.dist_residue_map_le_1 _ _).trans (E.ℛ.uniform_coordinate_extension_estimate hc1 global_bound_of_local_estimates h_le_5948 h_loc_14512 hX h_loc_21530 ?_)
    refine (ModularMeasure_3.event_functional_mono (fun o eva_108 => ?_)).trans (h_loc_15330.trans (hA.trans hτ2))
    by_contra hc
    push_neg at hc
    exact eva_108 (conjugate_integer_family_congr E X indexed_characteristic_locus o (fun j => (hc j).symm))
  have exists_automorphism_independent : dist (E.commute_or_bounded_common_multiple a (Ω * M) (ModularMeasure_2.lift indexed_characteristic_locus V)) (E.commute_or_bounded_common_multiple a E.top weighted_pair_height) ≤ E.sc.e * E.sc.T ^ 2 := by
    refine (E.S.res.dist_residue_map_le_1 _ _).trans (E.ℛ.uniform_coordinate_extension_estimate hc1 global_bound_of_local_estimates h_loc_20024 h_ne_13 hLU h_loc_415 ?_)
    refine (ModularMeasure_3.event_functional_mono (fun o eva_108 => ?_)).trans (h_loc_19642.trans (hB.trans hτ2))
    by_contra hc
    push_neg at hc
    exact eva_108 (conjugate_integer_family_congr E _ weighted_pair_height o (fun j => (hc j).symm))
  have hstop : E.RelativeDifferentialPointData m r E.top := ⟨hs.1.trans (by exact_mod_cast h_le_3273), hs.2.1.trans h_le_3273, Or.inr rfl⟩
  have h_mem_1440 := hRT hstop weighted_pair_height H h_arg_14426
  have h_loc_21213 : siegel_uniformization_1 (E.exists_uniform_affine_relation_bound_1 r weighted_pair_height H) := uniform_slice_pair E r h_loc_14692 h_loc_23741 weighted_pair_height H h_arg_14426
  have h_le_1051 : dist (E.commute_or_bounded_common_multiple a E.top (E.exists_uniform_affine_relation_bound_1 r weighted_pair_height H)) (E.commute_or_bounded_common_multiple a E.top sequence_index_bound) ≤ E.sc.e * E.sc.T ^ 2 := by
    refine (E.S.res.dist_residue_map_le_1 _ _).trans (E.ℛ.uniform_coordinate_extension_estimate hc1 global_bound_of_local_estimates h_ne_13 h_ne_13 h_loc_21213 h_loc_8456 ?_)
    refine (ModularMeasure_3.event_functional_mono (fun o eva_108 => ?_)).trans (h_loc_19642.trans (hB.trans hτ2))
    by_contra hc
    push_neg at hc
    have hr' : E.exists_residue_specialization r weighted_pair_height o = E.exists_residue_specialization r indexed_characteristic_locus o :=
      (residue_specialization_congr E r weighted_pair_height (ModularMeasure_2.lift indexed_characteristic_locus V) o hc).trans (specialize_lift E r h_loc_24964 indexed_characteristic_locus V o)
    have h_loc_19963 : E.exists_uniform_affine_relation_bound_1 r weighted_pair_height H o = sequence_index_bound o := by
      funext j
      simp only [sequence_index_bound, BlowupSequenceOpenCover.exists_uniform_affine_relation_bound_1, BlowupSequenceOpenCover.combine_residues_mod_target, hr']
    exact eva_108 (by simp only [Quantitative_1.FlatUltrafilterModel.conjugate_integer_family, h_loc_19963])
  have he1 : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (k₁ + 1))⁻¹ := error_mul_scale_sq_le_inv_pow E (by omega) hZT
  have intertwine_transformed_operator : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (k + 1))⁻¹ := error_mul_scale_sq_le_inv_pow E (by omega) hZT
  have h_loc_23581 : (3 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  have h_loc_8553 : dist (E.commute_or_bounded_common_multiple a (Ω * M) (ModularMeasure_2.lift indexed_characteristic_locus V)) (E.commute_or_bounded_common_multiple a E.top sequence_index_bound) ≤ (E.Z ^ k₁)⁻¹ := by
    calc dist (E.commute_or_bounded_common_multiple a (Ω * M) (ModularMeasure_2.lift indexed_characteristic_locus V)) (E.commute_or_bounded_common_multiple a E.top sequence_index_bound)
        ≤ dist (E.commute_or_bounded_common_multiple a (Ω * M) (ModularMeasure_2.lift indexed_characteristic_locus V)) (E.commute_or_bounded_common_multiple a E.top weighted_pair_height) +
            dist (E.commute_or_bounded_common_multiple a E.top weighted_pair_height) (E.commute_or_bounded_common_multiple a E.top (E.exists_uniform_affine_relation_bound_1 r weighted_pair_height H)) +
            dist (E.commute_or_bounded_common_multiple a E.top (E.exists_uniform_affine_relation_bound_1 r weighted_pair_height H)) (E.commute_or_bounded_common_multiple a E.top sequence_index_bound) := dist_triangle4 _ _ _ _
      _ ≤ 3 * (E.Z ^ (k₁ + 1))⁻¹ := by linarith
      _ ≤ (E.Z ^ k₁)⁻¹ := three_mul_inv_pow_succ_le h_loc_23581 k₁
  have hcan := hC E (hE.mono (by omega)) m a hm h_loc_17113 hmn ha Ω M E.top h_loc_14512 h_loc_20024 h_ne_13 h_le_7908 indexed_characteristic_locus V H sequence_index_bound h_loc_4745 h_loc_24308
    h_loc_8456 h_loc_8553
  refine ⟨sequence_index_bound, h_loc_8456, hres, ?_⟩
  have h3 := three_mul_inv_pow_succ_le h_loc_23581 k
  have hpos : 0 ≤ (E.Z ^ (k + 1))⁻¹ := by positivity
  calc dist (E.commute_or_bounded_common_multiple a q X) (E.commute_or_bounded_common_multiple a E.top sequence_index_bound) ≤ dist (E.commute_or_bounded_common_multiple a q X) (E.commute_or_bounded_common_multiple a Ω indexed_characteristic_locus) + dist (E.commute_or_bounded_common_multiple a Ω indexed_characteristic_locus) (E.commute_or_bounded_common_multiple a E.top sequence_index_bound) :=
        dist_triangle _ _ _
    _ ≤ (E.Z ^ k)⁻¹ := by linarith

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.AdelicIntegration_2

end
