module

public import P.MulLogLeOfIndexLe_M05019
import P.QuadraticRootHeightBound_M80471
import P.HeightBoundOfDegreewiseEstimate_M71475
import P.ExistsRatOfHeightBound_M64312
import P.UniformBoundOfGeneratedAlgebra_M34049
import P.WeightedExceptionBound_M46911
import P.MapFinsetSum_M10057
import P.BoundedMultiplierOfCellBounds_M26407
import P.ExistsColumnChoiceForDetProduct_M70893
import P.ExistsUniformTraceBound_M17797
import P.BoundedParameterSetOfLoc_M68071
import P.BoundedAndZeroSmul_M44795
import P.ExistsMaximalIdealOfValuation_M89781

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.ModularDistribution

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

section RankLevelSizeBounds

theorem log_card_box_le_sq {κ m : ℕ} (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)] {L : ℝ}
    (hL : ∀ i, Real.log (Q i) ≤ L) :
    Real.log (Fintype.card (has_bounded_valuation_representation (κ := κ) Q)) ≤ (κ * (m + 1) : ℕ) * L := by
  have hpos : ∀ α : NormalizedWeightCoordinates κ m, (Q α.2 : ℝ) ≠ 0 := fun α => by exact_mod_cast NeZero.ne (Q α.2)
  rw [Fintype.card_pi]
  simp only [ZMod.card]
  rw [Nat.cast_prod, Real.log_prod fun α _ => hpos α]
  calc ∑ α : NormalizedWeightCoordinates κ m, Real.log (Q α.2) ≤ ∑ _α : NormalizedWeightCoordinates κ m, L := Finset.sum_le_sum fun α _ => hL α.2
    _ = (κ * (m + 1) : ℕ) * L := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      simp [NormalizedWeightCoordinates, Fintype.card_prod, Fintype.card_fin]

theorem div_le_neg_mul_error (sc : RationalUltrascale) (hT : (10 : ℝ) ^ 5000 ≤ sc.T) : 270 / sc.T ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 3 := by
  have h_le_889 : (10 : ℝ) ^ 9 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT
  have adj_101 : 0 < sc.T := lt_of_lt_of_le (by positivity) h_le_889
  clear hT
  set u := sc.T ^ ((1 : ℝ) / 27) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos adj_101 _
  have h_loc_2771 : u ^ 27 = sc.T := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]
    norm_num
  have hlo_101 : prime_power_residue_family_condition.neg_mul_error_bound sc 3 = u⁻¹ := by
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    rw [hu, ← Real.rpow_neg adj_101.le]
    norm_num
  have hu2 : 2 ≤ u := by
    by_contra h
    push_neg at h
    have h1 : u ^ 27 < 2 ^ 27 := pow_lt_pow_left₀ h hu0.le (by norm_num)
    have h2 : (2 : ℝ) ^ 27 < 10 ^ 9 := by norm_num
    linarith
  have h_loc_12469 : (2 : ℝ) ^ 26 ≤ u ^ 26 := pow_le_pow_left₀ (by norm_num) hu2 26
  have hk : u⁻¹ * u ^ 27 = u ^ 26 := by
    field_simp
  rw [hlo_101, ← h_loc_2771, div_le_iff₀ (by positivity), hk]
  linarith

theorem denominator_growth_antitone {m : ℕ} {K K' : ℝ} (hK : K' ≤ K) {Q : Fin (m + 1) → ℕ} (hQ : denominator_growth_condition K Q) :
    denominator_growth_condition K' Q := by
  intro i
  refine le_trans (Finset.sum_le_sum fun l _ => ?_) (hQ i)
  exact mul_le_mul_of_nonneg_left hK (by positivity)

theorem auxiliary_log_scale_bounds {T θ : ℝ} (hT : 100 ≤ T) (h_ne_zero_1249 : 0 ≤ θ) (h_mem_1135 : θ ≤ 5 * T) :
    0 < 1 / T ^ 2 ∧ 1 / T ^ 2 ≤ 1 / 10 ^ 4 ∧ 1 / T ^ 2 ≤ 1 / T ∧ θ * (1 / T ^ 2) ≤ 5 / T ∧
      θ * (20 * T * (1 + Real.log (T / (1 / T ^ 2)))) ≤ 400 * T ^ 3 ∧
      0 ≤ 20 * T * (1 + Real.log (T / (1 / T ^ 2))) ∧ θ * (2000 * (T + 1)) ≤ 20000 * T ^ 2 := by
  have adj_101 : (0 : ℝ) < T := by linarith
  have polynomial_relation_iff : (10 : ℝ) ^ 4 ≤ T ^ 2 := by nlinarith
  have spe_100 : T / (1 / T ^ 2) = T ^ 3 := by field_simp
  have h_loc_3903 : Real.log T ≤ T := (Real.log_le_sub_one_of_pos adj_101).trans (by linarith)
  have h_le_5037 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hRs : 20 * T * (1 + Real.log (T / (1 / T ^ 2))) ≤ 80 * T ^ 2 := by
    rw [spe_100, Real.log_pow]
    push_cast
    nlinarith
  have h_lt_515 : 0 ≤ 20 * T * (1 + Real.log (T / (1 / T ^ 2))) := by
    rw [spe_100, Real.log_pow]
    push_cast
    positivity
  refine ⟨by positivity, one_div_le_one_div_of_le (by norm_num) polynomial_relation_iff,
    one_div_le_one_div_of_le adj_101 (by nlinarith), ?_, ?_, h_lt_515, ?_⟩
  · rw [mul_one_div, div_le_div_iff₀ (by positivity) adj_101]
    nlinarith
  · have := mul_le_mul h_mem_1135 hRs h_lt_515 (by linarith)
    nlinarith
  · have := mul_le_mul h_mem_1135 (show 2000 * (T + 1) ≤ 4000 * T by linarith) (by positivity) (by linarith)
    nlinarith

theorem large_power_scale_bounds {T G h_loc_11803 h_arg_1013 : ℝ} (hT : 100 ≤ T) (hle_120 : T ≤ G) (h_loc_16600 : h_loc_11803 ≤ 400 * T ^ 3) (h_arg_2007 : 0 ≤ h_loc_11803)
    (h_le_7090 : h_arg_1013 ≤ 20000 * T ^ 2) :
    100 ≤ G ^ 30 ∧ 1 / G ^ 30 ≤ 1 / T ^ 2 ∧ G ^ 10 ≤ G ^ 30 ∧ h_loc_11803 ≤ G ^ 30 ∧ h_arg_1013 ≤ G ^ 30 ∧
      G ^ 10 + h_loc_11803 + 1 / T ^ 2 ≤ G ^ 30 ∧
      G ^ 10 + h_arg_1013 + 10 ^ 4 * (G ^ 10 + h_loc_11803 + 1) * Real.log (G ^ 30) ≤ G ^ 30 ∧
      0 < ⌈G ^ 26⌉₊ ∧ (⌈G ^ 26⌉₊ : ℝ) ≤ G ^ 30 ∧
      2 * (G ^ 10 + h_loc_11803 + 1 / T ^ 2) / Real.sqrt (⌈G ^ 26⌉₊ : ℝ) ≤ 4 / T ∧
      2 * (G ^ 10 + h_loc_11803 + 1 / T ^ 2) / Real.sqrt ((⌈G ^ 26⌉₊ : ℝ) * (1 / 32)) ≤ 4 / T := by
  have adj_101 : (0 : ℝ) < T := by linarith
  have hne_106 : (0 : ℝ) < G := by linarith
  have continuous_matrix_eq : (1 : ℝ) ≤ G := by linarith
  have h_le_50 : (100 : ℝ) ≤ G := by linarith
  have combined_bound_eq : T ^ 3 ≤ G ^ 3 := pow_le_pow_left₀ adj_101.le hle_120 3
  have h_le_8129 : T ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ adj_101.le hle_120 2
  have lift_compatibility_1 : (10 : ℝ) ^ 6 ≤ G ^ 3 :=
    calc (10 : ℝ) ^ 6 = 100 ^ 3 := by norm_num
      _ ≤ G ^ 3 := pow_le_pow_left₀ (by norm_num) h_le_50 3
  have differential_eq : (10 : ℝ) ^ 4 ≤ G ^ 2 :=
    calc (10 : ℝ) ^ 4 = 100 ^ 2 := by norm_num
      _ ≤ G ^ 2 := pow_le_pow_left₀ (by norm_num) h_le_50 2
  have h_le_7418 : 10 ^ 6 * G ^ 3 ≤ G ^ 10 :=
    calc 10 ^ 6 * G ^ 3 ≤ G ^ 7 * G ^ 3 :=
          mul_le_mul_of_nonneg_right (lift_compatibility_1.trans (pow_le_pow_right₀ continuous_matrix_eq (by norm_num))) (by positivity)
      _ = G ^ 10 := by ring
  have h_le_3703 : G ^ 10 ≤ G ^ 30 := pow_le_pow_right₀ continuous_matrix_eq (by norm_num)
  have h_le_6982 : G ^ 15 ≤ G ^ 30 := pow_le_pow_right₀ continuous_matrix_eq (by norm_num)
  have hδ : 1 / T ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
  have h_loc_7275 : G ^ 10 + h_loc_11803 + 1 / T ^ 2 ≤ 2 * G ^ 10 := by nlinarith
  have h_le_1022 : 2 * G ^ 10 ≤ G ^ 30 :=
    calc 2 * G ^ 10 ≤ G ^ 20 * G ^ 10 :=
          mul_le_mul_of_nonneg_right (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h_le_50 20))
            (by positivity)
      _ = G ^ 30 := by ring
  have h_loc_3253 : h_arg_1013 ≤ G ^ 10 := by
    have : G ^ 2 ≤ G ^ 3 := pow_le_pow_right₀ continuous_matrix_eq (by norm_num)
    nlinarith
  have h_le_6265 : Real.log (G ^ 30) ≤ 30 * G := by
    rw [Real.log_pow]; push_cast
    nlinarith [Real.log_le_sub_one_of_pos hne_106]
  have h_le_524 : 0 ≤ Real.log (G ^ 30) := Real.log_nonneg (one_le_pow₀ continuous_matrix_eq)
  have h_ne_zero_1238 : G ^ 10 + h_arg_1013 + 10 ^ 4 * (G ^ 10 + h_loc_11803 + 1) * Real.log (G ^ 30) ≤ G ^ 30 := by
    have h1 : G ^ 10 + h_loc_11803 + 1 ≤ 2 * G ^ 10 := by nlinarith
    have h2 : 10 ^ 4 * (G ^ 10 + h_loc_11803 + 1) * Real.log (G ^ 30) ≤ 10 ^ 4 * (2 * G ^ 10) * (30 * G) :=
      mul_le_mul (by linarith) h_le_6265 h_le_524 (by positivity)
    have h3 : 10 ^ 4 * (2 * G ^ 10) * (30 * G) ≤ G ^ 14 :=
      calc 10 ^ 4 * (2 * G ^ 10) * (30 * G) = 6 * 10 ^ 5 * (G * G ^ 10) := by ring
        _ ≤ G ^ 3 * (G * G ^ 10) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = G ^ 14 := by ring
    have h5 : 2 * G ^ 10 ≤ G ^ 14 :=
      calc 2 * G ^ 10 ≤ G ^ 4 * G ^ 10 :=
            mul_le_mul_of_nonneg_right (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h_le_50 4))
              (by positivity)
        _ = G ^ 14 := by ring
    have abv_100 : 2 * G ^ 14 ≤ G ^ 15 :=
      calc 2 * G ^ 14 ≤ G * G ^ 14 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = G ^ 15 := by ring
    linarith
  have h_le_5872 : G ^ 26 ≤ (⌈G ^ 26⌉₊ : ℝ) := Nat.le_ceil _
  have lie_103 : 0 < ⌈G ^ 26⌉₊ := by
    have : (0 : ℝ) < ⌈G ^ 26⌉₊ := lt_of_lt_of_le (by positivity) h_le_5872
    exact_mod_cast this
  have h_le_7064 : (⌈G ^ 26⌉₊ : ℝ) ≤ G ^ 30 := by
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ G ^ 26 by positivity)
    have h2 : G ^ 26 + 1 ≤ G ^ 30 :=
      calc G ^ 26 + 1 ≤ G ^ 26 + G ^ 26 := by linarith [one_le_pow₀ (n := 26) continuous_matrix_eq]
        _ = 2 * G ^ 26 := by ring
        _ ≤ G ^ 4 * G ^ 26 :=
          mul_le_mul_of_nonneg_right (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h_le_50 4))
            (by positivity)
        _ = G ^ 30 := by ring
    linarith
  have h_loc_807 : (G ^ 12) ^ 2 ≤ (⌈G ^ 26⌉₊ : ℝ) * (1 / 32) := by
    have e : G ^ 26 * (1 / 32) = G ^ 2 / 32 * (G ^ 12) ^ 2 := by ring
    have h1 : (G ^ 12) ^ 2 ≤ G ^ 26 * (1 / 32) := by
      rw [e]
      have : (1 : ℝ) ≤ G ^ 2 / 32 := by rw [le_div_iff₀ (by norm_num)]; linarith
      nlinarith [pow_pos hne_106 12]
    nlinarith
  have h_le_7863 : G ^ 12 ≤ Real.sqrt ((⌈G ^ 26⌉₊ : ℝ) * (1 / 32)) := by
    rw [← Real.sqrt_sq (pow_pos hne_106 12).le]; exact Real.sqrt_le_sqrt h_loc_807
  have h_le_7972 : G ^ 12 ≤ Real.sqrt (⌈G ^ 26⌉₊ : ℝ) :=
    h_le_7863.trans (Real.sqrt_le_sqrt (by nlinarith [Nat.cast_nonneg (α := ℝ) ⌈G ^ 26⌉₊]))
  have hq : ∀ q : ℝ, G ^ 12 ≤ q → 2 * (G ^ 10 + h_loc_11803 + 1 / T ^ 2) / q ≤ 4 / T := by
    intro q hq
    have tan_101 : 0 < q := lt_of_lt_of_le (by positivity) hq
    rw [div_le_div_iff₀ tan_101 adj_101]
    have h1 : T * G ^ 10 ≤ G ^ 12 :=
      calc T * G ^ 10 ≤ G ^ 2 * G ^ 10 :=
            mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
        _ = G ^ 12 := by ring
    have h2 : 2 * (G ^ 10 + h_loc_11803 + 1 / T ^ 2) * T ≤ 4 * G ^ 12 := by nlinarith
    nlinarith
  exact ⟨by nlinarith, one_div_le_one_div_of_le (by positivity) (h_le_8129.trans (pow_le_pow_right₀ continuous_matrix_eq (by norm_num))),
    h_le_3703, by nlinarith, by linarith, h_loc_7275.trans h_le_1022, h_ne_zero_1238, lie_103, h_le_7064, hq _ h_le_7972, hq _ h_le_7863⟩

end RankLevelSizeBounds

section h_arg_2245

variable {K : Type} [Field K] {W : NormalizedMeasureAction K} (c : Core W)

theorem bounded_parameter_error_comparison {Γ : Type} {X : characteristic_locus → Γ} {matrix_reindex_condition : FilteredNilpotentGenerators} (hB : matrix_reindex_condition.Is X) (θ : ℝ≥0) {q : configuration_space prime_measure_index} (hq : q.EventualResidueModel)
    (hneg : matrix_reindex_condition.exi_106 c.W' = c.W'.F q) {a μ μ' ρ σ : W.M.F} (ha : bou_100 X a) {δ₁ e δ δ₂ : ℝ}
    (h1 : dist μ (ρ ⊞₂ θ • σ) ≤ δ₁) (h2 : dist ρ a ≤ e) (h3 : dist σ (W.F q) ≤ δ)
    (h4 : ∀ z : c.W'.M.F, dist μ' (c.exi_102 (filtration_level_condition_bounded_filtration_map X z)) ≤ dist μ (c.exi_102 z) + δ₂)
    (y : c.W'.M.F) (hy : admissible_parameter y) :
    dist μ' (c.exi_102 (mat_100 c.W' θ y)) ≤ 3 * dist a (c.exi_102 y) + (δ₁ + e + θ * δ + δ₂) := by
  have hloc : Loc X := hB.exists_column_choice_for_det_product
  set y' := filtration_level_condition_bounded_filtration_map X y with hy'
  have h_loc_19603 : bou_100 X y' := WeightFiltrationSplitting.bounded_filtration_map_mem X y
  have h_ne_119 : c.exi_102 y' = filtration_level_condition_bounded_filtration_map X (c.exi_102 y) := com_125.bounded_filtration_map_commutes c hloc y
  have hda : dist a (c.exi_102 y') ≤ dist a (c.exi_102 y) := by
    have hl := (Had_100.lipschitz_with_proj ((box_cone_and_is_closed_of_bounded_parameters X).1.clo_100 (box_cone_and_is_closed_of_bounded_parameters X).2)).dist_le_mul a (c.exi_102 y)
    have hpa : filtration_level_condition_bounded_filtration_map X a = a := WeightFiltrationSplitting.filtration_map_eq_self ha
    rw [h_ne_119]
    calc dist a (filtration_level_condition_bounded_filtration_map X (c.exi_102 y)) = dist (filtration_level_condition_bounded_filtration_map X a) (filtration_level_condition_bounded_filtration_map X (c.exi_102 y)) := by rw [hpa]
      _ ≤ dist a (c.exi_102 y) := by simpa [filtration_level_condition_bounded_filtration_map] using hl
  have h_loc_7969 : dist y' y ≤ 2 * dist a (c.exi_102 y) := by
    rw [← c.coordinate_map_isometry.dist_eq]
    have := dist_triangle (c.exi_102 y') a (c.exi_102 y)
    rw [dist_comm (c.exi_102 y') a] at this
    linarith
  have h_loc_22479 : mat_100 c.W' θ y' = filtration_level_condition_bounded_filtration_map X (y' ⊞₂ θ • c.W'.F q) := by
    rw [signed_indicator_eq_and_abs hB h_loc_19603 θ, hneg]
  have hz : c.exi_102 (y' ⊞₂ θ • c.W'.F q) = c.exi_102 y' ⊞₂ θ • W.F q := by
    rw [c.map_pair_add, c.map_nnreal_smul]
    congr 2
    exact c.F q hq
  have hμ : dist μ (c.exi_102 (y' ⊞₂ θ • c.W'.F q)) ≤ δ₁ + (e + dist a (c.exi_102 y) + θ * δ) := by
    rw [hz]
    have hb := MetricCone.dist_translate_scaled_sum ρ (θ • σ) (c.exi_102 y') (θ • W.F q)
    rw [MetricCone.dist_smul_smul] at hb
    have hρ := dist_triangle ρ a (c.exi_102 y')
    have hθ := mul_le_mul_of_nonneg_left h3 (NNReal.coe_nonneg θ)
    linarith [dist_triangle μ (ρ ⊞₂ θ • σ) (c.exi_102 y' ⊞₂ θ • W.F q)]
  have exists_square_parameter_configuration := h4 (y' ⊞₂ θ • c.W'.F q)
  rw [← h_loc_22479] at exists_square_parameter_configuration
  have hlip : dist (mat_100 c.W' θ y') (mat_100 c.W' θ y) ≤ dist y' y := dist_local_mean_le (bou_100.parameter_condition_of_local h_loc_19603 hloc) hy θ
  rw [← c.coordinate_map_isometry.dist_eq] at hlip
  have has_matrix_derivative_at_ratio : 0 ≤ dist a (c.exi_102 y) := dist_nonneg
  linarith [dist_triangle μ' (c.exi_102 (mat_100 c.W' θ y')) (c.exi_102 (mat_100 c.W' θ y))]

end h_arg_2245

section FlatUltrafilterModel

set_option maxHeartbeats 800000 in
theorem large_scale_parameter_estimate_1 (w : com_125.FlatUltrafilterModel) (ω : indexed_polynomial_family_parameter_condition) {Γ : Type} [Fintype Γ] {X : characteristic_locus → Γ} (hX : siegel_uniformization_1 X)
    {x : w.A.M.F} (hx : bou_100 X x) {T G : ℝ} (hT : 100 ≤ T) (hle_120 : T ≤ G) (hΛ : G ^ 4200 ≤ ω.Λ)
    (hcard : Real.log (Fintype.card Γ) ≤ T ^ 2) {r₀ : w.A.M.F} (hr₀ : IsRat w.d r₀ (G ^ 10) (G ^ 10))
    (h_arg_1751 : dist r₀ x ≤ 100 / T) (θ : ℝ≥0) (h_mem_1135 : (θ : ℝ) ≤ 5 * T) :
    ω.hol_101 (1 / 16) fun P => ∀ y : (w.core P).W'.M.F, admissible_parameter y →
      dist (w.A.map_105 P (mat_100 w.A.toNormalizedMeasureAction θ x)) ((w.core P).exi_102 (mat_100 (w.core P).W' θ y)) ≤
        3 * dist (w.A.map_105 P x) ((w.core P).exi_102 y) + 270 / T := by
  have adj_101 : (0 : ℝ) < T := by linarith
  have hne_106 : (0 : ℝ) < G := by linarith
  have continuous_matrix_eq : (1 : ℝ) ≤ G := by linarith
  have h_ne_zero_1249 : (0 : ℝ) ≤ θ := NNReal.coe_nonneg θ
  have hind : PrimeLocalAnalysis.Indep X (fun _ : characteristic_locus => ()) := by
    refine ⟨hX.1, ⟨∅, fun _ _ _ => rfl⟩, fun c z => ?_⟩
    rw [FiniteMeasureModels.probability_eq_one_of_forall (A := fun ω => (fun _ : characteristic_locus => ()) ω = z) (fun _ => Subsingleton.elim _ _),
      mul_one]
    exact FiniteMeasureModels.frame_matrix_congr (fun ω => ⟨fun h => h.1, fun h => ⟨h, Subsingleton.elim _ _⟩⟩)
  obtain ⟨matrix_reindex_condition, h_le_3745, -⟩ := siegel_uniformization_1.periodic_relation_of_coefficients hX hind
  have h_loc_6181 : ((configuration_space.finite_family_element ⊤ matrix_reindex_condition.I).move matrix_reindex_condition.g.1).EventualResidueModel := (eventual_residue_model_top matrix_reindex_condition.I).move matrix_reindex_condition.g.2
  have h_loc_14097 : ∀ {K' : Type} [Field K'] (W : NormalizedMeasureAction K'),
      matrix_reindex_condition.exi_106 W = W.F ((configuration_space.finite_family_element ⊤ matrix_reindex_condition.I).move matrix_reindex_condition.g.1) := by
    intro K' _ W
    rw [FilteredNilpotentGenerators.exi_106, finite_coordinate_element]
    exact smul_eq_move_of_eventual_residue_model matrix_reindex_condition.g (eventual_residue_model_top matrix_reindex_condition.I)
  have h_loc_11894 : mat_100 w.A.toNormalizedMeasureAction θ x =
      filtration_level_condition_bounded_filtration_map X (x ⊞₂ θ • w.A.toNormalizedMeasureAction.F ((configuration_space.finite_family_element ⊤ matrix_reindex_condition.I).move matrix_reindex_condition.g.1)) := by
    rw [signed_indicator_eq_and_abs h_le_3745 hx θ, h_loc_14097]
  have h_loc_12245 : isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction X) ≤ T := by
    have h2 : isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction X) ^ 2 ≤ T ^ 2 := by
      rw [local_value_sq_eq hX.1, siegel_uniformization_1.H hX]; exact hcard
    nlinarith [matrix_norm_nonneg (witt_lift_matrix_condition w.A.toNormalizedMeasureAction X)]
  have hnN : isi_100 (matrix_reindex_condition.exi_106 w.A.toNormalizedMeasureAction) = isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction X) := by
    have ho : matrix_reindex_condition.top w.A.toNormalizedMeasureAction ⊞₂ matrix_reindex_condition.exi_106 w.A.toNormalizedMeasureAction = 0 := FilteredNilpotentGenerators.adj_100 (W := w.A.toNormalizedMeasureAction) matrix_reindex_condition
    have e := dist_add_right_1 (matrix_reindex_condition.top w.A.toNormalizedMeasureAction) (matrix_reindex_condition.exi_106 w.A.toNormalizedMeasureAction)
    rw [ho] at e
    have e2 := dist_add_right_1 (0 : w.A.M.F) (matrix_reindex_condition.top w.A.toNormalizedMeasureAction)
    rw [zero_box_add_1] at e2
    rw [← e, dist_comm, e2, FilteredNilpotentGenerators.Is.top h_le_3745]
  obtain ⟨prime_bound_le, hδ1, h_mem_2306, h_le_7163, h_loc_16600, h_lt_515, h_le_7090⟩ := auxiliary_log_scale_bounds hT h_ne_zero_1249 h_mem_1135
  obtain ⟨s, hs, module_condition_of_valuation_and_aut, hsP⟩ := exists_rat_approx_of_uniform_box_bounds w.exists_bihomogeneous_coordinates h_loc_6181 (σ := T) (by linarith) prime_bound_le (by linarith)
    (by rw [← h_loc_14097, hnN]; exact h_loc_12245)
  have hθs := IsRat.smul w.exists_bihomogeneous_coordinates hs θ
  obtain ⟨h_loc_2220, h_le_6691, h_le_3703, h_arg_5180, h_arg_2204, h_arg_13500, h_ne_zero_1238, lie_103, h_le_7064, tangent_size_one_of_height_axioms, rat_norm_inv_two_le_one⟩ :=
    large_power_scale_bounds hT hle_120 h_loc_16600 (mul_nonneg h_ne_zero_1249 h_lt_515) h_le_7090
  have h_loc_3601 : (G ^ 30) ^ 10 ≤ ω.Λ := by
    rw [← pow_mul]; exact (pow_le_pow_right₀ continuous_matrix_eq (by norm_num)).trans hΛ
  have h_le_6406 : (G ^ 30) ^ 140 ≤ ω.Λ := by
    rw [← pow_mul]; exact (pow_le_pow_right₀ continuous_matrix_eq (by norm_num)).trans hΛ
  obtain ⟨u, hu, hud, h_mem_1160⟩ := uniform_bound_of_generated_algebra w.exists_bihomogeneous_coordinates ω h_loc_2220 h_le_6691 (by linarith) h_le_3703 h_arg_5180 h_le_3703 h_arg_2204 h_loc_3601 hr₀ hθs
  obtain ⟨u', hu', h_arg_2560, h_arg_4207⟩ := w.local_rational_estimate ω h_loc_2220 h_le_6691 (by linarith) h_arg_13500 h_ne_zero_1238 hX.1 hu
    lie_103 h_le_7064 (σ := 1 / 32) (by norm_num) (by norm_num) h_le_6406
  refine indexed_polynomial_family_parameter_condition.hol_101.mono ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 ω h_mem_1160 h_arg_4207) (by linarith) fun P _ hP => ?_
  obtain ⟨⟨hb1, -⟩, h_loc_20222⟩ := hP
  intro y hy
  have hw : dist (mat_100 w.A.toNormalizedMeasureAction θ x) u' ≤ 100 / T + θ * (1 / T ^ 2) + 2 * (1 / T ^ 2) + 4 / T := by
    rw [h_loc_11894]
    have hl := (Had_100.lipschitz_with_proj ((box_cone_and_is_closed_of_bounded_parameters X).1.clo_100 (box_cone_and_is_closed_of_bounded_parameters X).2)).dist_le_mul
      (x ⊞₂ θ • w.A.toNormalizedMeasureAction.F ((configuration_space.finite_family_element ⊤ matrix_reindex_condition.I).move matrix_reindex_condition.g.1)) u
    have hl' : dist (filtration_level_condition_bounded_filtration_map X (x ⊞₂ θ • w.A.toNormalizedMeasureAction.F ((configuration_space.finite_family_element ⊤ matrix_reindex_condition.I).move matrix_reindex_condition.g.1))) (filtration_level_condition_bounded_filtration_map X u) ≤
        dist (x ⊞₂ θ • w.A.toNormalizedMeasureAction.F ((configuration_space.finite_family_element ⊤ matrix_reindex_condition.I).move matrix_reindex_condition.g.1)) u := by simpa [filtration_level_condition_bounded_filtration_map] using hl
    have hb := MetricCone.dist_translate_scaled_sum x (θ • w.A.toNormalizedMeasureAction.F ((configuration_space.finite_family_element ⊤ matrix_reindex_condition.I).move matrix_reindex_condition.g.1)) r₀ (θ • s)
    rw [MetricCone.dist_smul_smul] at hb
    have hs' : dist (w.A.toNormalizedMeasureAction.F ((configuration_space.finite_family_element ⊤ matrix_reindex_condition.I).move matrix_reindex_condition.g.1)) s ≤ (1 / T ^ 2) := by
      rw [dist_comm]; exact module_condition_of_valuation_and_aut
    have h_loc_18342 := mul_le_mul_of_nonneg_left hs' h_ne_zero_1249
    have t1 := dist_triangle (x ⊞₂ θ • w.A.toNormalizedMeasureAction.F ((configuration_space.finite_family_element ⊤ matrix_reindex_condition.I).move matrix_reindex_condition.g.1)) (r₀ ⊞₂ θ • s) u
    have t2 := dist_triangle (filtration_level_condition_bounded_filtration_map X (x ⊞₂ θ • w.A.toNormalizedMeasureAction.F ((configuration_space.finite_family_element ⊤ matrix_reindex_condition.I).move matrix_reindex_condition.g.1))) (filtration_level_condition_bounded_filtration_map X u) u'
    rw [dist_comm r₀ x] at h_arg_1751
    rw [dist_comm (r₀ ⊞₂ θ • s) u, dist_comm (filtration_level_condition_bounded_filtration_map X u) u'] at *
    linarith
  have h_loc_10644 : dist (w.A.map_105 P (mat_100 w.A.toNormalizedMeasureAction θ x)) (w.A.map_105 P u') ≤
      100 / T + θ * (1 / T ^ 2) + 2 * (1 / T ^ 2) + 4 / T := (dist_map_to_residue_field_le P _ _).trans hw
  have ha : bou_100 X (w.A.map_105 P x) := by
    intro g hg
    rw [← map_to_residue_field_smul, hx g hg]
  have h1 : dist (w.A.map_105 P u) (w.A.map_105 P r₀ ⊞₂ θ • w.A.map_105 P s) ≤ (1 / T ^ 2) := by
    rw [← DenseRationalPlaceSystem.map_to_residue_field_smul_2]; exact hb1
  have h2 : dist (w.A.map_105 P r₀) (w.A.map_105 P x) ≤ 100 / T := (dist_map_to_residue_field_le P r₀ x).trans h_arg_1751
  have hc := bounded_parameter_error_comparison (w.core P) h_le_3745 θ h_loc_6181 (h_loc_14097 _) ha h1 h2 (hsP P) h_loc_20222 y hy
  have hTi : 0 ≤ 1 / T := by positivity
  have h_loc_16010 : 100 / T = 100 * (1 / T) := by ring
  have h_loc_20675 : 270 / T = 270 * (1 / T) := by ring
  have h_loc_16757 : 4 / T = 4 * (1 / T) := by ring
  have h_loc_93 : 5 / T = 5 * (1 / T) := by ring
  linarith [dist_triangle (w.A.map_105 P (mat_100 w.A.toNormalizedMeasureAction θ x)) (w.A.map_105 P u')
    ((w.core P).exi_102 (mat_100 (w.core P).W' θ y))]

end FlatUltrafilterModel

theorem common_modulus_approximation_extension (hH : galois_field_measure_condition) : ∃ C c : ℕ, ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), RationalMatrixAlgebraConditions c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl linear_approximation_filter : ℕ),
      CommonModulusApproximation_1 C c sc g ε Θ r κ m N ϖ i₀ kl linear_approximation_filter →
    ∀ R' : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
    ∀ sc' : RationalUltrascale, RationalMatrixAlgebraConditions c sc' g → sc'.ω = sc.ω → sc'.T = sc.T → sc'.G = sc.G → sc'.n = m →
    ∀ (Q' : Fin (m + 1) → ℕ) [∀ i, NeZero (Q' i)], denominator_growth_condition ((g.β * sc.T) ^ c) Q' →
      (∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ K : ∀ i, w.InvariantPairApproximation sc' (Q' i) (Cone.pri_103 sc'.n ((finite_ball_region g i₀ kl linear_approximation_filter).indicator fun _ => (1 : ℝ≥0))),
    ∀ B : characteristic_locus → has_bounded_valuation_representation (κ := κ) Q', siegel_uniformization_1 B →
      sc.ω.hol_101 (1 / 16) fun P => ∀ y : (w.core P).W'.M.F, admissible_parameter y →
        dist (w.A.map_105 P ((invariant_family_of_indicator (κ := κ) ϖ R' K).Y B)) ((w.core P).exi_102 (mat_100 (w.core P).W' (5 * m) y)) ≤
          3 * dist (w.A.map_105 P ((siegel_family_average ϖ R' fun v => siegel_family_of_pair_approximations (κ := κ) K v).Y B)) ((w.core P).exi_102 y) + prime_power_residue_family_condition.neg_mul_error_bound sc 3 := by
  obtain ⟨c₁, hc₁⟩ := ExtendedRiemannHypothesis_1.Filter.PrimeConfiguration.exists_uniform_radius_threshold
  refine ⟨0, c₁ + 4300, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl linear_approximation_filter hS R' hR1 h_le_389 sc' hle_121 hω hT hG hn Q' _ hQ h_loc_2990 K B hB
  have h_le_2131 : 270 / sc.T ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 3 := div_le_neg_mul_error sc hE.exists_small_power_specialization.1
  have hΛ : sc.G ^ (c₁ + 4300) ≤ sc.ω.Λ := hE.bound_trans_eq
  have hΘ := hS.hundred_le_theta
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith
  have h_loc_10017 : (m : ℝ) ≤ Θ := (Nat.cast_le.mpr hS.index_le_radius).trans hS.r_le
  have h_loc_18456 : ∀ k, k ≤ c₁ + 4300 → Θ ^ k ≤ sc.T := fun k hk =>
    (pow_le_pow_right₀ h_le_5806 hk).trans hS.theta_pow_le_scale
  obtain ⟨⟨⟨-, -⟩, -, h_loc_12435, h_loc_22088, -⟩, -, -, -⟩ := id hE
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have hle_120 : sc.T ≤ sc.G := sc.cubic_splitting_bound
  have continuous_matrix_eq : (1 : ℝ) ≤ sc.G := by linarith
  have hme_102 : sc.T ^ 2 ≤ sc.T ^ (c₁ + 4300) := pow_le_pow_right₀ (by linarith) (by omega)
  have hβ : sc.T ^ 2 ≤ g.β := hme_102.trans h_loc_22088
  have h_le_1624 : Real.exp (i₀ * g.η) ≤ sc.T := by
    refine le_trans (Real.exp_le_exp.mpr ?_) h_loc_12435
    have : (i₀ : ℝ) ≤ g.K := by exact_mod_cast (Nat.le_add_right i₀ linear_approximation_filter).trans hS.index_add_offset_le
    exact mul_le_mul_of_nonneg_right this g.inv_sq_pos.le
  have he1 : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by have := g.inv_sq_pos.le; positivity)
  have h_le_632 : sc'.T ≤ ϖ := by
    rw [hT, hS.radius_eq_scaled_exp]
    have : sc.T ≤ 2 / 5 * g.β := by nlinarith
    nlinarith
  have h_loc_6679 : (ϖ : ℝ) ≤ g.β * sc'.T := by
    rw [hT, hS.radius_eq_scaled_exp]
    have h_ne_zero_1056 : 0 ≤ g.β := g.beta_condition.le
    nlinarith
  have h_loc_8098 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have h_loc_3391 : Θ ^ 3 ≤ sc.T := h_loc_18456 3 (by omega)
  have h_le_4108 : (m : ℝ) ≤ sc.T := by nlinarith [pow_le_pow_right₀ h_le_5806 (show 1 ≤ 3 by omega)]
  have hx := (hc₁ w sc' g (hle_121.mono (by omega)) Θ hΘ (by rw [hT]; exact h_loc_18456 c₁ (by omega)) κ m hS.one_le_m
    h_loc_10017 hS.kappa_le_theta ϖ R' h_le_632 h_loc_6679 (by rw [hG]; exact hR1) (by rw [hG]; exact h_le_389) Q'
    (by rw [hT]; exact denominator_growth_antitone (pow_le_pow_right₀ h_loc_8098 (by omega)) hQ) (by rw [hT]; exact h_loc_2990)
    _ K B hB).1
  clear hc₁
  rw [hG, hT] at hx
  obtain ⟨r₀, hr₀, h_arg_1751⟩ := hx
  have hfix := (siegel_family_average ϖ R' fun v => siegel_family_of_pair_approximations (κ := κ) K v).fix B hB
  have hcard : Real.log (Fintype.card (has_bounded_valuation_representation (κ := κ) Q')) ≤ sc.T ^ 2 := by
    refine (log_card_box_le_sq (κ := κ) (L := sc.T) Q' fun i => (h_loc_2990 i).trans ?_).trans ?_
    · exact (half_le_self (by positivity)).trans (Real.rpow_le_self_of_one_le (by linarith) (by norm_num))
    · push_cast
      have hκ : (κ : ℝ) ≤ Θ := hS.kappa_le_theta
      have : (κ : ℝ) * (m + 1) ≤ sc.T := by
        have h1 : (κ : ℝ) * (m + 1) ≤ Θ * (2 * Θ) := mul_le_mul hκ (by linarith) (by positivity) (by linarith)
        have h2 : Θ * (2 * Θ) ≤ Θ ^ 3 :=
          calc Θ * (2 * Θ) = 2 * Θ ^ 2 := by ring
            _ ≤ Θ * Θ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg Θ)
            _ = Θ ^ 3 := by ring
        linarith
      nlinarith
  have h_loc_20888 : sc.G ^ 4200 ≤ sc.ω.Λ := (pow_le_pow_right₀ continuous_matrix_eq (by omega)).trans hΛ
  have h_mem_1135 : ((5 * (m : ℝ≥0) : ℝ≥0) : ℝ) ≤ 5 * sc.T := by push_cast; linarith
  have h_loc_9143 := large_scale_parameter_estimate_1 w sc.ω hB hfix h_loc_22210 hle_120 h_loc_20888 hcard hr₀ h_arg_1751 (5 * (m : ℝ≥0)) h_mem_1135
  refine indexed_polynomial_family_parameter_condition.hol_101.mono _ h_loc_9143 le_rfl fun P _ hP y hy => ?_
  have h := hP y hy
  have hxi : (invariant_family_of_indicator (κ := κ) ϖ R' K).Y B =
      mat_100 w.A.toNormalizedMeasureAction (5 * (m : ℝ≥0)) ((siegel_family_average ϖ R' fun v => siegel_family_of_pair_approximations (κ := κ) K v).Y B) := rfl
  rw [hxi]
  linarith

end ExtendedRiemannHypothesis_1.Filter.ModularDistribution
