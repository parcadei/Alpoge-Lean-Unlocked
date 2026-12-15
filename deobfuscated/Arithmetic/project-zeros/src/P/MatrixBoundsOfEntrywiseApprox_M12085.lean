module

public import P.ExistsAnnihilatorModPrincipal_M91504
public import P.LocalSizeAddLe_M12783

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticOrbit
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem mab_100 : ∀ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ (m r : ℕ) (a s : galois_weight_type L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → galois_weight_type.power_series_evaluation_condition E.g m a → galois_weight_type.power_series_evaluation_condition E.g m s →
      (r : ℝ) ≤ E.Z ^ 3 → E.RelativeDifferentialPointData m r E.top →
      ∀ (D : characteristic_locus → mem_of_coordinate_extension E.w.D E.top) (W : characteristic_locus → mem_of_coordinate_extension E.w.D (E.slice_count E.υ)), siegel_uniformization_1 (exi_114 W D) →
        dist (E.commute_or_bounded_common_multiple a (E.slice_count E.υ) W ⊞₂ E.commute_or_bounded_common_multiple s E.top D)
            (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun _ : Unit => s) (fun _ => E.top) (fun _ => D))) ≤
          Real.sqrt (galois_weight_pairing_2 m a a) + (E.Z ^ k)⁻¹ := by
  intro k
  obtain ⟨c₀, hc₀⟩ := NumberFieldIntegration_1.sq_common_multiple_le_pairing_add (L := L)
  refine ⟨max (max c₀ (2 * k)) 7, ?_⟩
  intro E hE m r a s hm1 h_loc_17113 hmn ha hs hr h_le_8100 D W h_loc_7224
  have h_loc_16118 : E.AffineRelationSystem c₀ := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have int_109 : (100 : ℝ) ≤ E.Z := E.number_field_measure_eq
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) int_109
  have h_diff : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos map_zeta_ratio
  have hZT : E.Z ^ (max (max c₀ (2 * k)) 7) ≤ E.sc.T := hE.2.1
  have adj_101 : (0 : ℝ) < E.sc.T := lt_of_lt_of_le (by norm_num) E.sc.hundred_le_thirtieth_power
  have hW : siegel_uniformization_1 W := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 h_loc_7224
  have hsum : E.residue_family_element (fun _ : Unit => s) (fun _ => E.top) (fun _ => D) = E.ℛ.pow_100 s E.top D := by
    simp only [BlowupSequenceOpenCover.residue_family_element, prime_power_fiber_scaling_finset_sum, Finset.univ_unique, Finset.toList_singleton, List.map_cons,
      List.map_nil, List.foldr_cons, List.foldr_nil, box_zero_eq_top]
  rw [hsum]
  have hcR : 1 ≤ E.nat_matrix_to_real := le_trans (le_trans (by norm_num) (le_max_right _ _)) hE.1
  obtain ⟨⟨-, ⟨-, -, h_loc_22088, h_le_6179, -⟩⟩, -⟩ := E.log_terms_le_fractional_powers
  have pol_110 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_thirtieth_power
  have h_le_1699 : (1 : ℝ) ≤ E.g.β := le_trans (one_le_pow₀ pol_110) h_loc_22088
  have h_le_1780 : (1 : ℝ) ≤ E.sc.lo := le_trans (one_le_pow₀ (one_le_mul_of_one_le_of_one_le h_le_1699 pol_110)) h_le_6179
  have hP1 : 1 ≤ E.P := le_trans (by norm_num) E.five_le_of_matrix_bound
  have h_loc_9100 : ((E.Υ : ℕ) : ℝ) = ((E.P : ℕ) : ℝ) ^ E.υ := by simp [BlowupSequenceOpenCover.Υ]
  have h_le_8717 : E.sc.lo ≤ ((E.Υ : ℕ) : ℝ) := by
    rw [h_loc_9100]; nlinarith [E.lower_scale_sq_le_prime_pow]
  have h_loc_7122 : (0 : ℝ) < ((E.Υ : ℕ) : ℝ) := lt_of_lt_of_le one_pos (le_trans h_le_1780 h_le_8717)
  have h_le_3238 : E.top ≤ E.slice_count E.υ * E.Υ := by
    simp only [BlowupSequenceOpenCover.top, BlowupSequenceOpenCover.slice_count, BlowupSequenceOpenCover.Υ, ← pow_add]
    exact Nat.pow_le_pow_right hP1 (by omega)
  have htop : ((E.top : ℕ) : ℝ) ≤ ((E.slice_count E.υ : ℕ) : ℝ) * ((E.Υ : ℕ) : ℝ) := by exact_mod_cast h_le_3238
  have h_le_271 : E.slice_count E.υ ≤ E.top := by
    simp only [BlowupSequenceOpenCover.top, BlowupSequenceOpenCover.slice_count]
    exact Nat.pow_le_pow_right hP1 (Nat.sub_le _ _)
  have h_loc_21803 : E.sc.Y ^ m * E.sc.lo ≤ ((E.slice_count E.υ : ℕ) : ℝ) := by
    have h1 := h_le_8100.1
    have exc_101 : (0 : ℝ) ≤ ((E.slice_count E.υ : ℕ) : ℝ) := Nat.cast_nonneg _
    have h_loc_99 : E.sc.Y ^ m * ((E.Υ : ℕ) : ℝ) ≤ ((E.slice_count E.υ : ℕ) : ℝ) := by
      by_contra hcon
      have := mul_lt_mul_of_pos_right (lt_of_not_ge hcon) h_loc_7122
      nlinarith
    rcases le_or_gt 0 (E.sc.Y ^ m) with hy | hy
    · exact le_trans (mul_le_mul_of_nonneg_left h_le_8717 hy) h_loc_99
    · nlinarith
  have h_loc_4516 : (Fintype.card E.w.D : ℝ) * Real.log ((E.slice_count E.υ : ℕ) : ℝ) ≤ E.sc.T := by
    have h_le_7967 : (1 : ℝ) ≤ ((E.P : ℕ) : ℝ) := by exact_mod_cast hP1
    have h_le_110 : 0 ≤ Real.log ((E.P : ℕ) : ℝ) := Real.log_nonneg h_le_7967
    have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ (Fintype.card E.w.D : ℝ) := Nat.cast_nonneg _
    have hlt : Real.log ((E.slice_count E.υ : ℕ) : ℝ) ≤ (⌈E.Z ^ 5⌉₊ : ℝ) * Real.log ((E.P : ℕ) : ℝ) := by
      have hpos : (0 : ℝ) < ((E.slice_count E.υ : ℕ) : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (E.slice_count E.υ))
      have h := Real.log_le_log hpos (show ((E.slice_count E.υ : ℕ) : ℝ) ≤ ((E.top : ℕ) : ℝ) by exact_mod_cast h_le_271)
      refine le_trans h (le_of_eq ?_)
      simp only [BlowupSequenceOpenCover.top, Nat.cast_pow, Real.log_pow]
    have hdP : (Fintype.card E.w.D : ℝ) * Real.log ((E.P : ℕ) : ℝ) ≤ Real.log E.Z := by
      rw [← Real.log_pow]
      exact Real.log_le_log (pow_pos (lt_of_lt_of_le one_pos h_le_7967) _) E.pow_le
    have h_loc_24871 : Real.log E.Z ≤ E.Z := by
      have := Real.add_one_le_exp (Real.log E.Z)
      rw [Real.exp_log h_diff] at this; linarith
    have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 :=
      le_of_lt (Nat.ceil_lt_add_one (pow_nonneg h_diff.le _))
    have h_lt_1105 : E.Z ≤ E.Z ^ 6 := le_self_pow₀ map_zeta_ratio (by norm_num)
    have h_le_3220 : E.Z ^ 7 ≤ E.sc.T := le_trans (pow_le_pow_right₀ map_zeta_ratio (le_max_right _ _)) hZT
    have hc0 : (0 : ℝ) ≤ (⌈E.Z ^ 5⌉₊ : ℝ) := Nat.cast_nonneg _
    calc (Fintype.card E.w.D : ℝ) * Real.log ((E.slice_count E.υ : ℕ) : ℝ)
        ≤ (Fintype.card E.w.D : ℝ) * ((⌈E.Z ^ 5⌉₊ : ℝ) * Real.log ((E.P : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hlt has_matrix_derivative_at_ratio
      _ = (⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log ((E.P : ℕ) : ℝ)) := by ring
      _ ≤ (E.Z ^ 5 + 1) * E.Z := by
          apply mul_le_mul hceil (le_trans hdP h_loc_24871) (mul_nonneg has_matrix_derivative_at_ratio h_le_110) (by positivity)
      _ ≤ E.Z ^ 7 := by nlinarith [pow_pos h_diff 6]
      _ ≤ E.sc.T := h_le_3220
  have h_loc_15316 : E.EncodingSizeBounds m a (E.slice_count E.υ) := ⟨hm1, hmn, h_loc_17113, ha, h_loc_21803, h_loc_4516⟩
  have hn := hc₀ E h_loc_16118 m (E.slice_count E.υ) a W h_loc_15316 hW
  have hd : dist (E.commute_or_bounded_common_multiple a (E.slice_count E.υ) W ⊞₂ E.commute_or_bounded_common_multiple s E.top D) (E.S.dist_le_of_rare_residue_error (E.ℛ.pow_100 s E.top D)) ≤
      isi_100 (E.commute_or_bounded_common_multiple a (E.slice_count E.υ) W) := by
    have h := Ari_102.MetricCone.dist_translate_scaled_sum (E.commute_or_bounded_common_multiple a (E.slice_count E.υ) W) (E.commute_or_bounded_common_multiple s E.top D) 0 (E.commute_or_bounded_common_multiple s E.top D)
    rw [Ari_102.MetricCone.zero_box_add_1, dist_self, add_zero] at h
    exact h
  refine le_trans hd ?_
  have hε0 : (0 : ℝ) < (E.Z ^ k)⁻¹ := inv_pos.mpr (pow_pos h_diff _)
  have h_le_1534 : E.sc.T⁻¹ ≤ ((E.Z ^ k)⁻¹) ^ 2 := by
    rw [inv_pow, ← pow_mul]
    apply inv_anti₀ (pow_pos h_diff _)
    refine le_trans (pow_le_pow_right₀ map_zeta_ratio ?_) hZT
    exact le_trans (by omega) (le_trans (le_max_right c₀ (2 * k)) (le_max_left _ _))
  have lie_103 := Ari_102.MetricCone.matrix_norm_nonneg (E.commute_or_bounded_common_multiple a (E.slice_count E.υ) W)
  have hS0 : 0 ≤ Real.sqrt (galois_weight_pairing_2 m a a) := Real.sqrt_nonneg _
  have hG : galois_weight_pairing_2 m a a ≤ Real.sqrt (galois_weight_pairing_2 m a a) ^ 2 := by
    rcases le_or_gt 0 (galois_weight_pairing_2 m a a) with h | h
    · rw [Real.sq_sqrt h]
    · nlinarith
  nlinarith
