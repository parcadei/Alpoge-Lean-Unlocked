module
public import P.ExtendCoordinateFamily_M91243
public import P.ResidueCoordinateDivisorRelation_M35586
public import P.SelectedExponentOfNotMem_M53292
public import P.UltrascaleBallFamilyEstimate_M63318
public import P.UltrascaleFiniteTypeBound_M18341
public import P.RelativeDifferentialPointData_M26888
public import P.GaloisNumberFieldCondition_M71675

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.subspace_bound_condition
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_uniform_threshold (hH : galois_field_measure_condition L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (measure_eq_2 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : PadicComplexValuation L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : UltrascaleBallData w c cF sc g measure_eq_2 σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (Alg_100 : ν → ℕ) [∀ γ, NeZero (Alg_100 γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (uniform_polynomial_criterion_bind : ℝ) (Λ : w.Inv_100 sc ν Alg_100 a uniform_polynomial_criterion_bind), uniform_polynomial_criterion_bind ≤ (sc.T ^ 5)⁻¹ →
      K.galois_profile_condition Alg_100 a → (Fintype.card ν : ℝ) ≤ measure_eq_2 ^ 4 →
    ∀ X : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ), siegel_uniformization_1 (fun o γ => X γ o) → isi_100 (Λ.field_range_le_of_ratios_generate X) ^ 2 ≤ measure_eq_2 ^ 6 →
    ∀ (pos exists_common_period_mod_ideal : κ → ν), Function.Injective pos → Function.Injective exists_common_period_mod_ideal → (∀ α β, pos α ≠ exists_common_period_mod_ideal β) →
      (∀ α, Λ.part (exists_common_period_mod_ideal α) = 0) →
    ∀ s : ℕ, place_index p ∣ s → (∀ α, s ∣ Alg_100 (pos α) ∧ s ∣ Alg_100 (exists_common_period_mod_ideal α)) →
    ∀ (hpos : ∀ α, K.finite_scale_condition (Alg_100 (pos α))) (hft : ∀ α, K.finite_scale_condition (Alg_100 (exists_common_period_mod_ideal α))),
      (∀ α, K.finite_scale_condition (Alg_100 (pos α) / s)) → (∀ α, ((Alg_100 (pos α) / s : ℕ) : ℝ) * K.Γ ≤ 2 * Alg_100 (exists_common_period_mod_ideal α)) →
      (∀ α, (Alg_100 (exists_common_period_mod_ideal α) : ℝ) * K.Γ ≤ Alg_100 (pos α)) →
    ∀ (ω : ℕ) [NeZero ω] (W : κ → characteristic_locus → mem_of_coordinate_extension w.D ω),
      siegel_uniformization_1 (fun o => ((fun γ => X γ o), (fun α => W α o))) → s ∣ ω →
      (∀ α, (Fintype.card w.D : ℝ) * ω ≤ sc.τ * Alg_100 (pos α) / 4) →
      matrix_family_bilinear_form (w.map_105 p (Λ.field_range_le_of_ratios_generate X)) (w.map_105 p (K.U.small_range_observable (fun α => Alg_100 (exists_common_period_mod_ideal α)) (K.small_range_sequence_of_bounds hft) fun α => X (exists_common_period_mod_ideal α))) ≤
        matrix_family_bilinear_form (w.map_105 p (K.U.small_range_observable (fun α => Alg_100 (pos α)) (K.small_range_sequence_of_bounds hpos) fun α => X (pos α)))
                 (w.map_105 p (Λ.field_range_le_of_ratios_generate (extend_coordinate_family w X pos W))) +
          2 * Fintype.card κ * (4 * sc.T ^ (-9 : ℤ)) * isi_100 (w.map_105 p (Λ.field_range_le_of_ratios_generate X)) := by
  obtain ⟨c₂, hc₂⟩ := AdelicVolumes.exists_ultrascale_ball_threshold hH
  refine ⟨max c₂ 1000, le_max_right _ _, ?_⟩
  intro c hc cF hcF w sc g measure_eq_2 σ p κ _ _ K ν _ _ Alg_100 _ a uniform_polynomial_criterion_bind Λ _ _ _ X hX _ pos exists_common_period_mod_ideal h_lt_805 h_arg_6177 hdisj house_zero_2 s hPs
    hs hpos hft h_loc_25007 h_arg_2344 h_arg_6396 ω _ W h_le_2645 h_loc_20862 _
  haveI : ∀ α, NeZero (Alg_100 (pos α) / s) := fun α => ⟨(h_loc_25007 α).1⟩
  obtain ⟨X₀, Z, h_le_5730, h_arg_5961, h_loc_6512, hpr⟩ := AdelicVolumes.galois_weight_reindex_of_injective w Alg_100 X pos exists_common_period_mod_ideal h_lt_805 h_arg_6177 hdisj s hs ω W h_le_2645 h_loc_20862
  have hconj := AdelicVolumes.ultrascale_ball_family_estimate_1 K Λ X hX exists_common_period_mod_ideal h_arg_6177 house_zero_2 hft X₀ h_le_5730
  have hshift := AdelicVolumes.ultrascale_finite_type_bound K Λ X pos h_lt_805 hpos ω W h_le_2645
  have hc' : c₂ ≤ c := le_trans (le_max_left _ _) hc
  have h_le_6961 : ∀ α, Alg_100 (pos α) / s * K.Γ ≤ 2 * Alg_100 (exists_common_period_mod_ideal α) := fun α => by exact_mod_cast h_arg_2344 α
  have hT : sc.T = measure_eq_2 ^ 30 := K.T_eq
  have h_loc_13560 : (100 : ℝ) ≤ measure_eq_2 := K.hundred_le_parameter
  have h_mem_1684 : g.β⁻¹ ≤ sc.τ := K.log_terms_le_fractional_powers.1.1.2
  have h_loc_22088 : sc.T ^ c ≤ g.β := K.log_terms_le_fractional_powers.1.2.2.2.1
  have pol_110 : (1 : ℝ) ≤ sc.T := by rw [hT]; exact one_le_pow₀ (by linarith)
  have h_le_1699 : (1 : ℝ) ≤ g.β := (one_le_pow₀ pol_110).trans h_loc_22088
  have hP2 : 2 ≤ place_index p := p.1.P.2.two_le
  have hd : (Fintype.card w.D : ℝ) ≤ measure_eq_2 := by
    have h2 : (Fintype.card w.D : ℝ) < 2 ^ Fintype.card w.D := by exact_mod_cast Nat.lt_two_pow_self
    have h3 : (2 : ℝ) ^ Fintype.card w.D ≤ (place_index p : ℝ) ^ Fintype.card w.D :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hP2) _
    linarith [K.sum_compl_coordinates_pow_nonneg]
  have hΓ : (g.β * measure_eq_2) ^ 3 ≤ (K.Γ : ℝ) := K.scaled_beta_cube_le_gamma
  have hτ : ∀ α, Fintype.card w.D * (Alg_100 (exists_common_period_mod_ideal α) : ℝ) / Alg_100 (pos α) ≤ sc.τ / 4 := by
    intro α
    have hq : (0 : ℝ) < Alg_100 (pos α) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have h_ne_zero_900 : (0 : ℝ) ≤ Alg_100 (exists_common_period_mod_ideal α) := by positivity
    rw [div_le_iff₀ hq]
    have h_mem_2083 : g.β * measure_eq_2 ≥ 100 := by nlinarith
    have h_loc_14487 : (g.β * measure_eq_2) ^ 3 ≥ 4 * g.β * measure_eq_2 := by
      have : (g.β * measure_eq_2) ^ 3 = (g.β * measure_eq_2) * (g.β * measure_eq_2) ^ 2 := by ring
      nlinarith [mul_pos (by linarith : (0:ℝ) < g.β) (by linarith : (0:ℝ) < measure_eq_2)]
    have hτ' : 4 * measure_eq_2 ≤ sc.τ * K.Γ := by
      have h1 : (g.β : ℝ)⁻¹ * (4 * g.β * measure_eq_2) = 4 * measure_eq_2 := by field_simp
      have h2 : (g.β : ℝ)⁻¹ * (4 * g.β * measure_eq_2) ≤ sc.τ * K.Γ :=
        mul_le_mul h_mem_1684 (h_loc_14487.le.trans hΓ) (by positivity) (by linarith [inv_pos.mpr (by linarith : (0:ℝ) < g.β)])
      linarith
    have hlo_102 := h_arg_6396 α
    have h_le_4907 : 0 ≤ sc.τ := le_trans (by positivity) h_mem_1684
    nlinarith [mul_le_mul_of_nonneg_left hlo_102 h_le_4907, mul_le_mul_of_nonneg_right hd h_ne_zero_900]
  have h_loc_18042 : ∀ α, thi_100 (fun o => w.conjugate_integer_family 1 (AdelicVolumes.reindex_coordinate_family w X pos W α) o ≠
      w.conjugate_integer_family 1 (X₀ α) o + (s : 𝓞 L) * w.conjugate_integer_family 1 (Z α) o) ≤ sc.τ / 4 := fun α => (hpr α).trans (hτ α)
  have hchain : dist (w.map_105 p (K.U.small_range_observable (fun α => Alg_100 (pos α)) (K.small_range_sequence_of_bounds hpos) (AdelicVolumes.reindex_coordinate_family w X pos W)))
      (w.map_105 p (K.U.small_range_observable (fun α => Alg_100 (exists_common_period_mod_ideal α)) (K.small_range_sequence_of_bounds hft) X₀)) ≤
      Fintype.card κ * (2 * (4 * sc.T ^ (-9 : ℤ))) := by
    rcases isEmpty_or_nonempty κ with hκ | ⟨⟨α₁⟩⟩
    · refine hc₂ c hc' cF w sc g measure_eq_2 σ p κ K (fun α => Alg_100 (exists_common_period_mod_ideal α)) (fun α => Alg_100 (pos α)) hft hpos X₀
        (AdelicVolumes.reindex_coordinate_family w X pos W) (fun α => Alg_100 (pos α) / s) Z h_loc_25007 h_le_6961 h_arg_5961 h_loc_6512 0 ?_ ?_ ?_
      · rw [K.frob, map_zero, zero_pow (NeZero.ne _)]
      · have : NumberField.house ((0 : 𝓞 L) : L) = 0 := by simp [NumberField.house]
        rw [this]; simp; positivity
      · intro α; exact (hκ.false α).elim
    · refine hc₂ c hc' cF w sc g measure_eq_2 σ p κ K (fun α => Alg_100 (exists_common_period_mod_ideal α)) (fun α => Alg_100 (pos α)) hft hpos X₀
        (AdelicVolumes.reindex_coordinate_family w X pos W) (fun α => Alg_100 (pos α) / s) Z h_loc_25007 h_le_6961 h_arg_5961 h_loc_6512 (s : 𝓞 L) ?_ ?_ h_loc_18042
      · rw [K.frob, map_natCast, (CharP.cast_eq_zero_iff (prime_field_alg_closure p.1.P) (p.1.P : ℕ) s).mpr hPs]
        exact zero_pow (by omega)
      · have h1 : NumberField.house (((s : 𝓞 L) : L)) ≤ s := by
          have e1 : ((s : 𝓞 L) : L) = (s : L) * 1 := by simp
          have e2 : NumberField.house (1 : L) = 1 := by simpa using NumberField.house_pow (1 : L) 0
          rw [e1, NumberField.house_nat_mul, e2, mul_one]
        have hsq : s ≤ Alg_100 (pos α₁) := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne _)) (hs α₁).1
        have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ Alg_100 (pos α₁) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
        have exists_normalized_moment_derivative : (1 : ℝ) ≤ Fintype.card w.D := by
          have : Nonempty w.D := (w.is_transcendence_basis_sum_elim 1).index_nonempty
          exact_mod_cast Fintype.card_pos
        have h_loc_3603 : Real.log (Alg_100 (pos α₁)) ≤ measure_eq_2 := by
          have h0 : 0 ≤ Real.log (Alg_100 (pos α₁)) := Real.log_nonneg tangent_size_one_of_height_axioms
          nlinarith [(hpos α₁).2.2]
        have hle : 1 + NumberField.house (((s : 𝓞 L) : L)) ≤ 2 * Alg_100 (pos α₁) := by
          have : (s : ℝ) ≤ Alg_100 (pos α₁) := by exact_mod_cast hsq
          linarith
        have h_lt_1342 : 0 < 1 + NumberField.house (((s : 𝓞 L) : L)) := by
          linarith [NumberField.house_nonneg (((s : 𝓞 L) : L))]
        calc Real.log (1 + NumberField.house (((s : 𝓞 L) : L))) ≤ Real.log (2 * Alg_100 (pos α₁)) :=
              Real.log_le_log h_lt_1342 hle
          _ = Real.log 2 + Real.log (Alg_100 (pos α₁)) := Real.log_mul (by norm_num) (by linarith)
          _ ≤ 1 + measure_eq_2 := by linarith [Real.log_two_lt_d9]
          _ ≤ sc.T ^ 2 := by
              have h_loc_11995 : (measure_eq_2 ^ 30) ^ 2 = measure_eq_2 ^ 60 := by ring
              rw [hT, h_loc_11995]
              have : measure_eq_2 ≤ measure_eq_2 ^ 60 := le_self_pow₀ (by linarith) (by norm_num)
              have : 1 + measure_eq_2 ≤ measure_eq_2 ^ 2 := by nlinarith
              have : measure_eq_2 ^ 2 ≤ measure_eq_2 ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
              linarith
  rw [hconj, hshift, matrix_family_pairing_comm _ (w.map_105 p (Λ.field_range_le_of_ratios_generate X))]
  have hab := pairing_sub_profile_bound (w.map_105 p (Λ.field_range_le_of_ratios_generate X)) (w.map_105 p (K.U.small_range_observable (fun α => Alg_100 (exists_common_period_mod_ideal α)) (K.small_range_sequence_of_bounds hft) X₀))
    (w.map_105 p (K.U.small_range_observable (fun α => Alg_100 (pos α)) (K.small_range_sequence_of_bounds hpos) (AdelicVolumes.reindex_coordinate_family w X pos W)))
  rw [dist_comm] at hab
  have hn : 0 ≤ isi_100 (w.map_105 p (Λ.field_range_le_of_ratios_generate X)) := dist_nonneg
  have h3 := mul_le_mul_of_nonneg_left hchain hn
  have h4 := (abs_le.mp hab).2
  nlinarith

end com_125.Field.Quantitative_1.subspace_bound_condition
