module
public import P.FiniteBallBoundMono_M92117
public import P.ExistsUniformThreshold_M65100
public import P.FlatBoundOfSurjectiveTests_M37043
public import P.ExistsBallDataThreshold_M73529
public import P.FiniteBallBoundMono_M25350
public import P.ExistsUniformAuxiliaryThreshold_M63088
public import P.ScaleSeparationEstimates_M45132
public import P.UniformFamilyWeightComparison_M13199
public import P.FinsuppDualCoordinateRelation_M24599
public import P.LogKernelNormEqAdd_M29030
public import P.ValuationDerivationChangeLe_M88280
public import P.MidpointRepresentativeIdentity_M16580

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.subspace_bound_condition.GaloisIndexFamily
open Ari_102 com_125.Field.Quantitative_1.subspace_bound_condition

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem place_coordinate_index_injective_1 {κ : Type} {Ps : Finset (PadicComplexValuation L)} {n : ℕ} (p : Ps) (j : ℕ) :
    Function.Injective fun α : κ => (place_coordinate_index p j α : local_coordinate_family κ Ps n) := by
  intro a b h
  simp only [place_coordinate_index] at h
  split_ifs at h with hj
  · exact Sum.inl_injective h
  · simpa using h

theorem place_coordinate_ne_last {κ : Type} {Ps : Finset (PadicComplexValuation L)} {n : ℕ} (hn : 1 ≤ n) (p : Ps) (a b : κ) :
    (place_coordinate_index p n a : local_coordinate_family κ Ps n) ≠ place_coordinate_index p (2 * n + 1) b := by
  simp only [place_coordinate_index, if_neg (show n ≠ 0 by omega), if_neg (show 2 * n + 1 ≠ 0 by omega)]
  intro h
  simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq] at h
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
  omega

theorem place_coordinate_last {κ : Type} {Ps : Finset (PadicComplexValuation L)} {n : ℕ} (p : Ps) (a : κ) :
    (place_coordinate_index p (2 * n + 1) a : local_coordinate_family κ Ps n) = Sum.inr (p, a, Fin.last (2 * n)) := by
  simp only [place_coordinate_index, if_neg (show 2 * n + 1 ≠ 0 by omega)]
  congr
  simp [Nat.mod_eq_of_lt (show 2 * n < 2 * n + 1 by omega)]

theorem place_coordinate_pred {κ : Type} {Ps : Finset (PadicComplexValuation L)} {n : ℕ} (hn : 1 ≤ n) (p : Ps) (a : κ) :
    (place_coordinate_index p n a : local_coordinate_family κ Ps n) = Sum.inr (p, a, ⟨(n - 1) % (2 * n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩) := by
  simp only [place_coordinate_index, if_neg (show n ≠ 0 by omega)]

end com_125.Field.Quantitative_1.subspace_bound_condition.GaloisIndexFamily

namespace com_125.Field.Quantitative_1.subspace_bound_condition
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem exists_uniform_ball_exponents (hH : galois_field_measure_condition L) : ∃ h_arg_2484 : ℕ, 10 ≤ h_arg_2484 ∧ ∀ c₂ : ℕ, h_arg_2484 ≤ c₂ → ∀ cF : ℕ, c₂ ≤ cF → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA is_term_binary_apply : κ → ℕ) (S : κ → ValuativeRankOneBounds g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.scaled_measure_family sc (q α) (fun τ' => (conjugate_bound_family σ (g.rank_one_bounds_of_indices (iA α) (is_term_binary_apply α)) (S α) τ').concatenate_intervals))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (q α)) (V : ∀ α, characteristic_locus → Θ α) (Ps : Finset (PadicComplexValuation L)) (s : κ → PadicComplexValuation L → ℝ),
      UltrafilterGaloisBounds w c sc g σ iA is_term_binary_apply S q X V Ps s →
      σ ≠ 1 →
    ∀ U : ValuativeScaleFamily w c c₂ cF sc g σ iA is_term_binary_apply S q J X V Ps, letI := U.lv.h_arg_7989; ∀ p (hp : p ∈ Ps),
      (w.exists_alg_closed_valuation_extension p).b (U.lv.Λ.field_range_le_of_ratios_generate U.lv.normalization_eq)
          ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (weighted_place_vector w p (fun α => U.lv.normalization_eq (place_coordinate_index ⟨p, hp⟩ sc.n α)) fun α => (s α p).toNNReal)) ≤
        ∑ α, s α p * (Real.log (place_index p : ℝ) + 3 * g.η) + g.β / (4 * sc.T) := by
  classical
  obtain ⟨a₁, ha₁, h₁⟩ := exists_galois_scale_threshold hH
  obtain ⟨a₂, ha₂, h₂⟩ := exists_uniform_threshold hH
  obtain ⟨a₃, ha₃, h₃⟩ := flat_bound_of_surjective_tests hH
  obtain ⟨a₄, h₄⟩ := exists_ball_data_threshold_1 hH
  refine ⟨a₁ + a₂ + a₃ + a₄, by omega, fun c₂ hc₂ cF hcF => ?_⟩
  have hlo_156 : 10 ≤ c₂ := by omega
  obtain ⟨b₁, hb₁⟩ := h₁ c₂ (by omega) cF hcF
  obtain ⟨b₂, hb₂⟩ := exists_rank_one_threshold (L := L) c₂ cF
  obtain ⟨b₃, h_mem_2249⟩ := replicated_valuation_estimate (L := L) c₂ cF hlo_156
  obtain ⟨b₄, h_ne_zero_235⟩ := exists_uniform_rank_one_constants (L := L) c₂ cF hlo_156
  obtain ⟨h_loc_19190, h_loc_18382⟩ := rank_one_family_bound (L := L) c₂ cF hlo_156
  obtain ⟨b₆, h_loc_19943⟩ := exists_rank_one_scale_threshold (L := L) c₂ cF
  obtain ⟨h_le_8812, h_loc_12418⟩ := LatticeVolume.valuation_derivation_change_le (L := L) c₂ cF hlo_156
  obtain ⟨b₈, h_loc_24234⟩ := LocalVolume_1.midpoint_representative_identity (L := L) c₂ cF hlo_156
  refine ⟨b₁ + b₂ + b₃ + b₄ + h_loc_19190 + b₆ + h_le_8812 + b₈ + 1, ?_⟩
  intro c hc w sc g σ κ _ _ iA is_term_binary_apply S q _ J Θ _ _ _ X V Ps s hyp hσ U
  intro p hp
  letI := U.lv.h_arg_7989
  have hn : 1 ≤ sc.n := sc.one_le_parameter
  set P : Ps := ⟨p, hp⟩ with hP
  set K := U.ctx p hp with hK
  set pos : κ → local_coordinate_family κ Ps sc.n := fun α => place_coordinate_index P sc.n α with hpos
  set exists_common_period_mod_ideal : κ → local_coordinate_family κ Ps sc.n := fun α => place_coordinate_index P (2 * sc.n + 1) α with hft
  have h_loc_17369 : Function.Injective pos := GaloisIndexFamily.place_coordinate_index_injective_1 P sc.n
  have h_finite_32 : Function.Injective exists_common_period_mod_ideal := GaloisIndexFamily.place_coordinate_index_injective_1 P (2 * sc.n + 1)
  have hdisj : ∀ a b, pos a ≠ exists_common_period_mod_ideal b := fun a b => GaloisIndexFamily.place_coordinate_ne_last hn P a b
  have shear_error_le_max : ∀ a, U.lv.Λ.part (exists_common_period_mod_ideal a) = 0 := fun a => by
    rw [show exists_common_period_mod_ideal a = _ from GaloisIndexFamily.place_coordinate_last P a]
    exact U.lv.exists_uniform_threshold P a
  have hF := fun a => hb₂ c (by omega) w sc g σ κ iA is_term_binary_apply S q J Θ X V Ps s hyp U p hp a
  have hc1 : 1 ≤ c := by omega
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := K.hundred_le_parameter
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have h_loc_22088 : sc.T ≤ g.β := (le_self_pow₀ (by linarith) (by omega)).trans hyp.log_terms_le_fractional_powers.1.2.2.2.1
  have h_ne_zero_1056 : (0 : ℝ) ≤ g.β := by linarith
  have hx : 1 < ball_scale_1 g sc.T := by
    unfold ball_scale_1
    have h1 : (1 : ℝ) < g.β * sc.T := by nlinarith
    calc (1 : ℝ) < g.β * sc.T := h1
      _ ≤ (g.β * sc.T) ^ 3 := le_self_pow₀ h1.le (by norm_num)
  have hP2 : 2 ≤ place_index p := (p.1.P).2.two_le
  have h_loc_23594 := discretization_index_spec hP2 hx
  have h_le_6979 : 0 < discretization_index (place_index p) (ball_scale_1 g sc.T) := by
    have : (0 : ℝ) < discretization_index (place_index p) (ball_scale_1 g sc.T) := by linarith [h_loc_23594.1]
    exact_mod_cast this
  set s₀ := scale_index (place_index p) (ball_scale_1 g sc.T) sc.n with hs₀
  set ω := natural_cutoff (place_index p) (ball_scale_1 g sc.T) sc.n with hω
  have hPs : place_index p ∣ s₀ := by
    simp only [hs₀, scale_index]
    exact dvd_pow h_loc_23594.2.2 (by omega)
  have h_loc_20862 : s₀ ∣ ω := by
    simp only [hs₀, hω, natural_cutoff]
    exact dvd_mul_right _ _
  have h_loc_968 : ω ≠ 0 := by
    simp only [hω, natural_cutoff, scale_index]
    positivity
  haveI : NeZero ω := ⟨h_loc_968⟩
  obtain ⟨W, hW⟩ := FieldDistribution.finsupp_dual_coordinate_relation U ω
  have h_le_5808 : siegel_uniformization_1 (fun o γ => U.lv.normalization_eq γ o) := FieldDistribution.valuative_scale_family_estimate U
  have uniform_point_valuation_bound := h_ne_zero_235 c (by omega) w sc g σ κ iA is_term_binary_apply S q J Θ X V Ps s hyp U
  have hnr := h_loc_18382 c (by omega) w sc g σ κ iA is_term_binary_apply S q J Θ X V Ps s hyp U
  have h_loc_19034 : ∀ α, K.finite_scale_condition (ball_index_weight (Ps := Ps) g sc.T sc.n q (pos α)) := fun α => (hF α).2.2.2.2.1
  have h_loc_12802 : ∀ α, K.finite_scale_condition (ball_index_weight (Ps := Ps) g sc.T sc.n q (exists_common_period_mod_ideal α)) := fun α => (hF α).2.2.2.2.2.1
  have h_loc_23479 : ∀ α, K.RelativeDifferentialPointData (ball_index_weight (Ps := Ps) g sc.T sc.n q (pos α)) := fun α => by
    have e : pos α = Sum.inr (P, α, ⟨(sc.n - 1) % (2 * sc.n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩) :=
      GaloisIndexFamily.place_coordinate_pred hn P α
    rw [e]
    exact h_loc_19943 c (by omega) w sc g σ κ iA is_term_binary_apply S q J Θ X V Ps s hyp U p hp α _
  have hom := fun α => (h_mem_2249 c (by omega) w sc g σ κ iA is_term_binary_apply S q J Θ X V Ps s hyp U p hp α).1
  have e1 := hb₁ c (by omega) w sc g σ κ iA is_term_binary_apply S q J Θ X V Ps s hyp hσ U p hp
  have e2 := h₂ c₂ (by omega) cF hcF w U.sc₂ (finite_ball_data_1 g sc.T) sc.T σ p κ K (local_coordinate_family κ Ps sc.n)
    (ball_index_weight (Ps := Ps) g sc.T sc.n q) (conjugate_weight_family g σ sc.n iA is_term_binary_apply S) ((U.sc₂.T ^ 5)⁻¹) U.lv.Λ le_rfl (U.paired_bounds p hp)
    uniform_point_valuation_bound U.lv.normalization_eq h_le_5808 hnr pos exists_common_period_mod_ideal h_loc_17369 h_finite_32 hdisj shear_error_le_max s₀ hPs (fun α => ⟨(hF α).2.2.1, (hF α).2.2.2.1⟩)
    h_loc_19034 h_loc_12802 (fun α => (hF α).2.2.2.2.2.2.1) (fun α => by exact_mod_cast (hF α).2.2.2.2.2.2.2.1)
    (fun α => by exact_mod_cast (hF α).2.2.2.2.2.2.2.2) ω W hW h_loc_20862 hom
  set s' : κ → ℝ≥0 := fun α => (s α p).toNNReal with hs'
  set valuation_weight_1 : ℝ≥0 := Finset.univ.sup s' with h_arg_2836
  set t : κ → ℝ≥0 := fun α => s' α / valuation_weight_1 with ht'
  have hle : ∀ α, s' α ≤ valuation_weight_1 := fun α => Finset.le_sup (f := s') (Finset.mem_univ α)
  have ht : ∀ α, t α ≤ 1 := fun α => div_le_one_of_le₀ (hle α) (by positivity)
  have hst : s' = valuation_weight_1 • t := by
    funext α
    simp only [Pi.smul_apply, smul_eq_mul, ht']
    by_cases h0 : valuation_weight_1 = 0
    · have h := hle α
      rw [h0] at h ⊢
      simpa using le_antisymm h (zero_le)
    · rw [mul_div_cancel₀ _ h0]
  have h_loc_11294 : (valuation_weight_1 : ℝ) ≤ g.β * sc.T := by
    have h : valuation_weight_1 ≤ (g.β * sc.T).toNNReal :=
      Finset.sup_le fun α _ => Real.toNNReal_le_toNNReal (hyp.weights α p).2
    have h' := NNReal.coe_le_coe.mpr h
    rwa [Real.coe_toNNReal _ (by positivity)] at h'
  set u := w.map_105 p (K.U.small_range_observable (fun α => ball_index_weight (Ps := Ps) g sc.T sc.n q (pos α)) (K.small_range_sequence_of_bounds h_loc_19034)
    fun α => U.lv.normalization_eq (pos α)) with hu
  set h_loc_18639 : ℝ := (sc.n + 1) * Fintype.card κ * (sc.T ^ 30)⁻¹ +
    2 * Fintype.card κ * (4 * U.sc₂.T ^ (-9 : ℤ)) * isi_100 (w.map_105 p (U.lv.Λ.field_range_le_of_ratios_generate U.lv.normalization_eq)) with h_loc_21922
  have h_le_7736 : 0 ≤ h_loc_18639 := by
    have : (0 : ℝ) ≤ U.sc₂.T := by rw [U.inner.1.2.2.2.2]; positivity
    have h_loc_102 : (0 : ℝ) ≤ U.sc₂.T ^ (-9 : ℤ) := zpow_nonneg this _
    have : (0 : ℝ) ≤ isi_100 (w.map_105 p (U.lv.Λ.field_range_le_of_ratios_generate U.lv.normalization_eq)) := dist_nonneg
    positivity
  have hchain : matrix_family_bilinear_form (w.map_105 p (U.lv.Λ.field_range_le_of_ratios_generate U.lv.normalization_eq)) u ≤
      matrix_family_bilinear_form u (w.map_105 p (U.lv.Λ.field_range_le_of_ratios_generate (extend_coordinate_family w U.lv.normalization_eq pos W))) + h_loc_18639 := by
    have := e1; have := e2; simp only [h_loc_21922]; linarith
  set υ : ℝ := ∑ α, (t α : ℝ) * (weight_family_integral 1 (scaled_ball_weight (finite_ball_data_1 g sc.T) (K.iA α) (padic_place_weight p)) -
    U.sc₂.T ^ (-4 : ℤ)) with h_mem_539
  have h_loc_304 : siegel_uniformization_1 (fun o α => U.lv.normalization_eq (pos α) o) := FieldDistribution.injective_coordinate_family_bound U h_loc_17369
  have hM := h₄ c₂ (by omega) cF w U.sc₂ (finite_ball_data_1 g sc.T) sc.T σ p κ K
    (fun α => ball_index_weight (Ps := Ps) g sc.T sc.n q (pos α)) (K.small_range_sequence_of_bounds h_loc_19034) h_loc_23479
    (fun α => U.lv.normalization_eq (pos α)) h_loc_304 t ht
  have spe_100 := h₃ c₂ (by omega) cF hcF w U.sc₂ (finite_ball_data_1 g sc.T) sc.T σ p κ K (local_coordinate_family κ Ps sc.n)
    (ball_index_weight (Ps := Ps) g sc.T sc.n q) (conjugate_weight_family g σ sc.n iA is_term_binary_apply S) ((U.sc₂.T ^ 5)⁻¹) U.lv.Λ le_rfl (U.paired_bounds p hp)
    uniform_point_valuation_bound U.lv.normalization_eq h_le_5808 hnr pos h_loc_17369 (K.small_range_sequence_of_bounds h_loc_19034) ω W hW (hPs.trans h_loc_20862) hom u (Or.inr rfl) t ht h_loc_18639 υ
    h_le_7736 hchain hM
  have hR := PlaceDistribution.log_kernel_norm_eq_add p
  have hlo_101 := h_loc_12418 c (by omega) w sc g σ κ iA is_term_binary_apply S q J Θ X V Ps s hyp U p hp
  rw [← h_loc_21922] at hlo_101
  have exists_bounded_automorphy_factor_1 := h_loc_24234 c (by omega) w sc g σ κ iA is_term_binary_apply S q J Θ X V Ps s hyp U (valuation_weight_1 : ℝ) (NNReal.coe_nonneg valuation_weight_1) h_loc_11294
  have h_loc_18941 : ∀ α, Real.log (padic_place_weight p) - 3 * g.η ≤
      weight_family_integral 1 (scaled_ball_weight (finite_ball_data_1 g sc.T) (K.iA α) (padic_place_weight p)) := fun α =>
    (log_sub_le_weight_integral (finite_ball_data_1 g sc.T) (K.iA α) hR.1).1
  have he0 : (0 : ℝ) ≤ U.sc₂.T ^ (-4 : ℤ) := zpow_nonneg (by rw [U.inner.1.2.2.2.2]; positivity) _
  have hIp : matrix_family_bilinear_form (w.map_105 p (U.lv.Λ.field_range_le_of_ratios_generate U.lv.normalization_eq)) (weighted_residue_coordinate w p U.lv.normalization_eq pos t) ≤
      ∑ α, (t α : ℝ) * (Real.log (place_index p : ℝ) + 3 * g.η) + sc.T ^ (-10 : ℤ) := by
    have hsum : ∑ α, (t α : ℝ) * Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) - υ ≤
        ∑ α, (t α : ℝ) * (Real.log (place_index p : ℝ) + 3 * g.η) + Fintype.card κ * U.sc₂.T ^ (-4 : ℤ) := by
      rw [h_mem_539, ← Finset.sum_sub_distrib]
      calc _ ≤ ∑ α : κ, ((t α : ℝ) * (Real.log (place_index p : ℝ) + 3 * g.η) + U.sc₂.T ^ (-4 : ℤ)) :=
            Finset.sum_le_sum fun α _ => by
              have h1 := mul_le_mul_of_nonneg_left (h_loc_18941 α) (NNReal.coe_nonneg (t α))
              have h2 : (t α : ℝ) * U.sc₂.T ^ (-4 : ℤ) ≤ U.sc₂.T ^ (-4 : ℤ) :=
                mul_le_of_le_one_left he0 (by exact_mod_cast ht α)
              rw [hR.2]
              nlinarith
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith
  have hB := AdelicMeasure_5.uniform_family_weight_comparison w p (fun α => U.lv.normalization_eq (pos α)) h_loc_304 (U.lv.Λ.field_range_le_of_ratios_generate U.lv.normalization_eq) s' t valuation_weight_1 hst
  have h_loc_4651 : (valuation_weight_1 : ℝ) * ∑ α, (t α : ℝ) * (Real.log (place_index p : ℝ) + 3 * g.η) =
      ∑ α, s α p * (Real.log (place_index p : ℝ) + 3 * g.η) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    have h := congrArg (fun f => ((f α : ℝ≥0) : ℝ)) hst
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, hs', Real.coe_toNNReal _ (hyp.weights α p).1] at h
    rw [← mul_assoc, ← h]
  have hs0 : (0 : ℝ) ≤ valuation_weight_1 := NNReal.coe_nonneg valuation_weight_1
  calc _ ≤ (valuation_weight_1 : ℝ) * matrix_family_bilinear_form (w.map_105 p (U.lv.Λ.field_range_le_of_ratios_generate U.lv.normalization_eq)) (weighted_residue_coordinate w p U.lv.normalization_eq pos t) +
          2 * isi_100 (U.lv.Λ.field_range_le_of_ratios_generate U.lv.normalization_eq).exists_maximal_ideal_of_valuation := hB
    _ ≤ (valuation_weight_1 : ℝ) * (∑ α, (t α : ℝ) * (Real.log (place_index p : ℝ) + 3 * g.η) + sc.T ^ (-10 : ℤ)) +
          2 * isi_100 (U.lv.Λ.field_range_le_of_ratios_generate U.lv.normalization_eq).exists_maximal_ideal_of_valuation := by gcongr
    _ = ∑ α, s α p * (Real.log (place_index p : ℝ) + 3 * g.η) +
          ((valuation_weight_1 : ℝ) * sc.T ^ (-10 : ℤ) + 2 * isi_100 (U.lv.Λ.field_range_le_of_ratios_generate U.lv.normalization_eq).exists_maximal_ideal_of_valuation) := by
      rw [mul_add, h_loc_4651]; ring
    _ ≤ _ := by linarith

end com_125.Field.Quantitative_1.subspace_bound_condition
