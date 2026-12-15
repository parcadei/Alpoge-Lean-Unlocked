module

public import P.LargeScaleUniformEstimate_M53687
public import P.ResidueCancellationEstimate_M24607
public import P.ProductBoxFamily_M54296
public import P.GaloisPrimeEstimate_M53995
public import P.LeOfSqLeSqOfBothNonneg_M06643
public import P.InversePowerErrorBound_M81555
public import P.UniformCriterionOfAvoidingIntegers_M70686
public import P.WeightedFamilyEstimate_M59192
public import P.ExistsMeasureScaleThreshold_M38214
public import P.Measure_NNReal_M79177
public import P.NormLeAddMulOfLe_M47371
public import P.ProductMeasureIndependence_M99286
public import P.SubgradientEstimateOfAntitone_M88997

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm.FiniteMeasure_2

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.BlockNormalForm

open Classical com_125.PrimeResidues_8 in
set_option maxHeartbeats 800000 in
theorem galois_integral_estimate (hS : galois_field_measure_condition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_arg_11590 σ : Type} [Fintype Pl] [Fintype h_arg_11590] [Fintype σ] [DecidableEq σ] (e : endpoint_order_condition Pl h_arg_11590 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimeUltrascaleBounds c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (PrimeToLevelData : ℝ), 2 ≤ PrimeToLevelData → multiplicity_scale_condition e N 1 PrimeToLevelData → ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.InvariantPairApproximation sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ R : ℕ, ((σ' : ℝ) + hi) * sc.G + 2 ≤ R → (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ (B' : characteristic_locus → Box Q) (Z : characteristic_locus → Box N), siegel_uniformization_1 (exi_114 B' Z) → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ v : ℤ, (v = 0 ∨ v = 1) → (∀ u, ν u ≠ v) → s ≠ v →
    ∀ D : weighted_atlas_transform.Data_1 w.A.M (k + 1), (∀ u : Fin k, D.g u.castSucc = gal_200 (ν u)) → (∀ u, D.R u = R) →
      (∀ u : Fin k, D.z u.castSucc = weighted_atlas_transform.filtration_eq_self_of_bounded R (σ' • (product_box_family e (fun α => (J α).toEquivariantApproximation.toInv_100) (ν u) N).Y (exi_114 B' Z))) →
      D.g (Fin.last k) = gal_200 v →
      D.z (Fin.last k) = weighted_atlas_transform.filtration_eq_self_of_bounded R (lo.toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (shift_box_coordinates e v Z) ⊞₂
        lo.toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (shift_box_coordinates e v B')) →
      k * σ' * stage_measure_bound sc.n st - aggregate_weight e sc.n st + lo * family_scale_sum e sc.n st - (c * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log PrimeToLevelData / PrimeToLevelData) + k)) / 2 + k * σ' * (sc.T ^ c₁)⁻¹) ≤
        matrix_family_bilinear_form (D.exi_107.exi_113 ((s : ℚ), 1)) ((siegel_family_product e (fun α => (J α).toEquivariantApproximation.toInv_100) s).Y (fun o => combine_residue_families_1 (B' o) (Z o))) := by
  obtain ⟨scaled_observable_family, hM⟩ := PrimeMeasure_19.galois_prime_estimate hS (c₁ + 10)
  obtain ⟨isa_101, hA⟩ := NonnegativeMeasureBounds_2.exists_modular_scale_threshold hS (c₁ + 10)
  obtain ⟨coordinate_transform, hB⟩ := NonnegativeMeasureBounds_2.exists_modular_family_threshold hS (c₁ + 10)
  obtain ⟨cN, hN⟩ := IntegrableFunctions.exists_measure_scale_threshold_2 hS (c₁ + 10)
  obtain ⟨h_loc_11205, hU⟩ := IntegrableFunctions.large_scale_frame_bound
  refine ⟨scaled_observable_family + isa_101 + coordinate_transform + cN + h_loc_11205 + 10 * c₁ + 400, ?_⟩
  intro c hc w sc g h_loc_2635 hG Pl h_arg_11590 σ _ _ _ _ e st m l L q₀ N Q _ _ H h_loc_4613 lo hi hsupp hhi hlh PrimeToLevelData h_le_5412 weight_difference_bound Θ h_loc_10017 hΘ
    J k ν h_inj_91 hk h_mem_1543 h_arg_2908 σ' hσ1 h_loc_18522 h_loc_7430 hΛ R hR1 h_loc_20317 h_le_389 B' Z h_mem_481 s h_le_8393 h_le_951 v wed_100 h_lt_346 intermediate_field_valuation_condition_holds_3 D h_loc_2606 h_le_487 hDz h_arg_4141 h_arg_7907
  have hT := sc.hundred_le_thirtieth_power
  have hle_120 := sc.cubic_splitting_bound
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have continuous_matrix_eq : (1 : ℝ) ≤ sc.G := by linarith
  have h_loc_11506 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have prime_measure_eq_4 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have val_151 : (1 : ℝ) ≤ k := by linarith
  have h_le_5214 : 1 + sc.T ≤ sc.T ^ 2 := by nlinarith
  have h_loc_2997 : (k : ℝ) ≤ sc.T := h_mem_1543.trans (by
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
      _ = sc.T := Real.rpow_one _)
  have h_le_5734 : 2 * (k : ℝ) + 2 ≤ sc.T := by
    have h1 : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
    have h2 : sc.T ^ ((1 : ℝ) / 2) = √sc.T := (Real.sqrt_eq_rpow sc.T).symm
    have h3 : √sc.T * √sc.T = sc.T := Real.mul_self_sqrt (by linarith)
    have h4 : (10 : ℝ) ≤ √sc.T := by
      rw [show (10 : ℝ) = √100 by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hT
    have h5 : (k : ℝ) ≤ √sc.T := by rw [← h2]; exact h_mem_1543.trans h1
    nlinarith
  have hUX : siegel_uniformization_1 fun o => combine_residue_families_1 (B' o) (Z o) := siegel_uniformization_1.comp h_mem_481 combine_residue_coordinates_spec
  set J' := fun α => (J α).toEquivariantApproximation.toInv_100 with hJ'
  set y := (siegel_family_product e J' s).Y (fun o => combine_residue_families_1 (B' o) (Z o)) with h_arg_2900
  set X : Fin k → w.A.M.F := fun u => (product_box_family e J' (ν u) N).Y (exi_114 B' Z) with h_loc_21112
  set X₀ : w.A.M.F := witt_lift_matrix_condition w.A.toNormalizedMeasureAction (exi_114 (shift_box_coordinates e v Z) (shift_box_coordinates e v B')) with h_arg_14118
  set o : ℝ := (sc.T ^ (c₁ + 10))⁻¹ with h_arg_4391
  set g₄ : ℝ := (sc.G ^ 4)⁻¹ with h_arg_4882
  have h_le_1001 : 0 < o := inv_pos.2 (pow_pos (by linarith) _)
  have h_le_1058 : o ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ pol_110)
  have h_le_1450 : o * sc.T ^ 10 ≤ (sc.T ^ c₁)⁻¹ := by
    have adj_101 : sc.T ≠ 0 := by positivity
    rw [h_arg_4391, pow_add]
    field_simp
    rfl
  have hg0 : 0 ≤ g₄ := by positivity
  have h_le_1699 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ pol_110) h_loc_2635.2.2.2.1
  have h_le_1918 : sc.T ^ c ≤ sc.G := le_trans (pow_le_pow_left₀ (by linarith) (by nlinarith) c) hG
  have h_loc_20591 : g₄ ≤ o := by
    rw [h_arg_4882, h_arg_4391]
    refine inv_anti₀ (pow_pos (by linarith) _) ?_
    calc sc.T ^ (c₁ + 10) ≤ sc.T ^ c := pow_le_pow_right₀ pol_110 (by omega)
      _ ≤ sc.G := h_le_1918
      _ ≤ sc.G ^ 4 := le_self_pow₀ continuous_matrix_eq (by norm_num)
  have h_ne_zero_1094 : 0 ≤ √(10 * Real.log PrimeToLevelData / PrimeToLevelData) := Real.sqrt_nonneg _
  have hw0 : 0 ≤ hi * √(10 * Real.log PrimeToLevelData / PrimeToLevelData) := mul_nonneg (by linarith) h_ne_zero_1094
  have h_le_1780 : (1 : ℝ) ≤ lo := h_loc_11506.trans h_loc_18522
  have hle_130 : (0 : ℝ) ≤ lo := by linarith
  have h_loc_9612 : ((lo.toNNReal : ℝ≥0) : ℝ) = lo := Real.coe_toNNReal _ hle_130
  have h_le_7979 : 4 * lo ≤ k * σ' := by linarith
  have h_loc_12507 : ∀ u, w.WeightedFiberEstimate (X u) (sc.G ^ 4) (sc.G ^ 20) o := fun u =>
    hB c (by omega) w sc g h_loc_2635 hG e st m l L q₀ N Q H h_loc_4613 J (ν u) (h_arg_2908 u) _ h_mem_481
  obtain ⟨h_arg_14257, h_arg_3211⟩ := hU c (by omega) w sc g h_loc_2635 hG e st m l L q₀ N Q H h_loc_4613 B' Z h_mem_481 v wed_100 lo.toNNReal
  let sequence_index_bound : Fin (k + 1) → w.A.M.F := Fin.snoc (α := fun _ => w.A.M.F) X X₀
  let residue_approximation_of_discrete_norm : Fin (k + 1) → ℝ≥0 := Fin.snoc (α := fun _ => ℝ≥0) (fun _ => σ') lo.toNNReal
  let coordinate_polynomials_1 : Fin (k + 1) → ℝ := Fin.snoc (α := fun _ => ℝ) (fun _ => sc.G ^ 4) (sc.G / 2)
  let AnalyticParametrization : Fin (k + 1) → ℝ := fun _ => sc.G ^ 20
  let h_loc_1047 : Fin (k + 1) → ℝ := Fin.snoc (α := fun _ => ℝ) (fun _ => o) g₄
  have hXs : ∀ u, w.WeightedFiberEstimate (sequence_index_bound u) (coordinate_polynomials_1 u) (AnalyticParametrization u) (h_loc_1047 u) := by
    intro u
    induction u using Fin.lastCases with
    | last => simpa [sequence_index_bound, coordinate_polynomials_1, AnalyticParametrization, h_loc_1047] using h_arg_3211
    | cast u => simpa [sequence_index_bound, coordinate_polynomials_1, AnalyticParametrization, h_loc_1047] using h_loc_12507 u
  have polynomial_criterion_of_level_bounds : ∀ u, 1 ≤ residue_approximation_of_discrete_norm u := by
    intro u
    induction u using Fin.lastCases with
    | last =>
      simp only [residue_approximation_of_discrete_norm, Fin.snoc_last]
      rw [← NNReal.coe_le_coe, h_loc_9612]; exact_mod_cast h_le_1780
    | cast u => simpa [residue_approximation_of_discrete_norm] using hσ1
  have hg1 : g₄ ≤ 1 := h_loc_20591.trans h_le_1058
  have h_loc_2028 : ∀ u, (residue_approximation_of_discrete_norm u : ℝ) * (coordinate_polynomials_1 u + h_loc_1047 u) + 4 ≤ R := by
    intro u
    induction u using Fin.lastCases with
    | last =>
      simp only [residue_approximation_of_discrete_norm, coordinate_polynomials_1, h_loc_1047, Fin.snoc_last, h_loc_9612]
      have h1 : lo * (sc.G / 2 + g₄) ≤ lo * (sc.G / 2 + 1) := by gcongr
      have h2 : (2 : ℝ) ≤ σ' * sc.G := by nlinarith
      nlinarith
    | cast u =>
      simp only [residue_approximation_of_discrete_norm, coordinate_polynomials_1, h_loc_1047, Fin.snoc_castSucc]
      have h1 : (σ' : ℝ) * (sc.G ^ 4 + o) ≤ σ' * (sc.G ^ 4 + 1) := by gcongr
      have h2 : sc.G ^ 4 * 99 ≤ sc.G ^ 5 := by
        have : sc.G ^ 5 = sc.G ^ 4 * sc.G := by ring
        rw [this]; gcongr; linarith
      have h3 : (1 : ℝ) ≤ sc.G ^ 4 := one_le_pow₀ continuous_matrix_eq
      nlinarith
  have hzs : ∀ u, D.z u = weighted_atlas_transform.filtration_eq_self_of_bounded R (residue_approximation_of_discrete_norm u • sequence_index_bound u) := by
    intro u
    induction u using Fin.lastCases with
    | last => simp only [residue_approximation_of_discrete_norm, sequence_index_bound, Fin.snoc_last]; rw [h_arg_7907, h_arg_14257]
    | cast u => simp only [residue_approximation_of_discrete_norm, sequence_index_bound, Fin.snoc_castSucc]; exact hDz u
  obtain ⟨D', h_loc_17666, h_arg_14671, hfin, h_arg_434, h_arg_843, hlo_133⟩ :=
    BlockWeightSums.weighted_family_estimate w D R h_le_487 sequence_index_bound residue_approximation_of_discrete_norm polynomial_criterion_of_level_bounds coordinate_polynomials_1 AnalyticParametrization h_loc_1047 hXs h_loc_2028 hzs
  have hg' : ∀ u, D'.g u = gal_200 (PrimeMeasureEstimates_5.filtration_data_of_injective_cast ν v u) := by
    intro u
    rw [h_loc_17666]
    induction u using Fin.lastCases with
    | last => rw [PrimeMeasureEstimates_5.marked_fiber_embedding_last]; exact h_arg_4141
    | cast u => rw [PrimeMeasureEstimates_5.marked_embedding_cast_succ]; exact h_loc_2606 u
  have h_loc_157 : ∀ u : Fin k, dist (D'.z u.castSucc) (σ' • X u) ≤ σ' * o + 4 := fun u => by
    have := h_arg_843 u.castSucc; simpa [residue_approximation_of_discrete_norm, sequence_index_bound, h_loc_1047] using this
  have h_le_5607 : dist (D'.z (Fin.last k)) (lo.toNNReal • X₀) ≤ lo * g₄ + 4 := by
    have := h_arg_843 (Fin.last k); simpa [residue_approximation_of_discrete_norm, sequence_index_bound, h_loc_1047, h_loc_9612] using this
  have prime_bound_le : 0 ≤ σ' * o + 4 + lo * g₄ := by positivity
  have h_loc_3320 : 0 ≤ (σ' : ℝ) * o := by positivity
  have hle_124 : 0 ≤ lo * g₄ := by positivity
  have h_loc_22551 := hM c (by omega) w sc g h_loc_2635 hG e st m l L q₀ N Q H h_loc_4613 lo hi hsupp hhi hlh PrimeToLevelData h_le_5412 weight_difference_bound Θ hΘ J ν
    h_inj_91 hk h_mem_1543 h_arg_2908 σ' hσ1 h_loc_18522 h_loc_7430 hΛ B' Z h_mem_481 s h_le_8393 h_le_951 v wed_100 h_lt_346 intermediate_field_valuation_condition_holds_3 D' (σ' * o + 4 + lo * g₄) prime_bound_le
    (fun u => (h_loc_157 u).trans (by linarith)) (h_le_5607.trans (by linarith))
  rw [← h_arg_4391] at h_loc_22551
  have h_loc_6445 := fun (u : ℤ) (hu : (|u| : ℝ) ≤ H) =>
    hN c (by omega) w sc g h_loc_2635 hG e st m l L q₀ N Q H h_loc_4613 J u hu B' Z h_mem_481
  have h_le_8775 : isi_100 y ^ 2 ≤ stage_measure_bound sc.n st + o := by rw [h_arg_4391]; exact (h_loc_6445 s h_le_8393).1
  have h_le_5701 : ∀ u, isi_100 (X u) ^ 2 ≤ 2 * stage_measure_bound sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * o := fun u => by
    rw [h_arg_4391]; exact (h_loc_6445 (ν u) (h_arg_2908 u)).2.1
  have h_le_1319 : isi_100 X₀ ^ 2 ≤ 2 * ∑ α, Real.log (Q α) := by
    rcases wed_100 with rfl | rfl
    · exact (h_loc_6445 s h_le_8393).2.2.1
    · exact (h_loc_6445 s h_le_8393).2.2.2
  obtain ⟨hsq, -, hPl, h_loc_2990⟩ := ResidueAverages.order_condition_slice_bound (by omega : 1 ≤ c) h_loc_4613 hsupp h_le_1780 hhi
  have h_loc_25005 : (Fintype.card σ : ℝ) ≤ sc.T := h_loc_4613.card_le.trans (by
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
      _ = sc.T := Real.rpow_one _)
  have h_loc_15213 : ∑ α, Real.log (Q α) ≤ Fintype.card σ * (sc.T / 100) := by
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => h_loc_4613.pointwise_pos α
      _ = Fintype.card σ * (sc.T / 100) := by simp
  have h_loc_5194 : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have h_loc_544 : 0 ≤ ∑ α, Real.log (Q α) := Finset.sum_nonneg fun α _ =>
    (add_nonneg (mul_nonneg hm0 (Real.log_nonneg one_le_two)) zero_le_one).trans (h_loc_2990 α)
  have h_mem_2233 : (Fintype.card σ : ℝ) = 0 ∨ (1 ≤ (Fintype.card σ : ℝ) ∧ 1 ≤ Θ ∧ (m : ℝ) ≤ sc.T / 69) := by
    rcases isEmpty_or_nonempty σ with h_loc_19962 | ⟨⟨α₀⟩⟩
    · left; simp
    · right
      have h1 := (h_loc_2990 α₀).trans (h_loc_4613.pointwise_pos α₀)
      have h2 : (m : ℝ) * 0.69 ≤ (m : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_left h_loc_5194.le hm0
      refine ⟨by exact_mod_cast Fintype.card_pos_iff.2 ⟨α₀⟩, ?_, by linarith⟩
      have h3 := (h_loc_2990 α₀).trans (hΘ α₀)
      have h4 : 0 ≤ (m : ℝ) * Real.log 2 := mul_nonneg hm0 (Real.log_nonneg one_le_two)
      linarith
  have h_le_4992 : sc.T ^ 2 = sc.T * sc.T := by ring
  have h_loc_10516 : sc.T * 100 ≤ sc.T * sc.T := mul_le_mul_of_nonneg_left hT (by linarith)
  have h_loc_17881 : stage_measure_bound sc.n st + Fintype.card σ ≤ sc.T ^ 2 / 4 := by
    rcases h_mem_2233 with h0 | ⟨h1, -, hm⟩
    · rw [h0] at hsq ⊢; simp only [zero_mul] at hsq; linarith
    · have h2 : (Fintype.card σ : ℝ) * m ≤ sc.T * (sc.T / 69) :=
        mul_le_mul h_loc_25005 hm hm0 (by linarith)
      have h3 : sc.T * (sc.T / 69) = sc.T ^ 2 / 69 := by ring
      linarith
  have sqrt_le_of_one_le : ∀ a b : ℝ, 0 ≤ b → a ≤ b ^ 2 → √a ≤ b := fun a b hb h =>
    (Real.sqrt_le_sqrt h).trans (le_of_eq (Real.sqrt_sq hb))
  set rank_bound := √(stage_measure_bound sc.n st + Fintype.card σ) with h_le_854
  set h_loc_21576 := √(2 * stage_measure_bound sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) with h_arg_501
  set SiegelGeometryCoreHypotheses := √(2 * stage_measure_bound sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ + 2) with h_le_6741
  set scale_separation_condition := √(2 * ∑ α, Real.log (Q α)) with h_loc_14905
  have h_le_4414 : 0 ≤ stage_measure_bound sc.n st := by
    unfold stage_measure_bound profile_comparison
    refine Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun j _ => setIntegral_nonneg measurableSet_Ioi fun μ hμ => ?_
    have : (0 : ℝ) < μ := hμ
    positivity
  have h_le_7682 : isi_100 y ≤ rank_bound := by
    rcases isEmpty_or_nonempty σ with h_loc_19962 | h_loc_5199
    · have hy0 : y = 0 := by
        show Inv_100.evaluate_siegel_family J' _ = 0
        simp [Inv_100.evaluate_siegel_family, prime_power_fiber_scaling_finset_sum, Finset.univ_eq_empty]
      rw [hy0, prime_local_map_zero]; exact Real.sqrt_nonneg _
    · have h1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
      exact Real.le_sqrt_of_sq_le (by linarith)
  have h_le_6297 : rank_bound ≤ sc.T := sqrt_le_of_one_le _ _ (by linarith) (by linarith)
  have h_le_5570 : SiegelGeometryCoreHypotheses ≤ sc.T := by
    apply sqrt_le_of_one_le _ _ (by linarith)
    have h1 : ∑ α, Real.log (Q α) ≤ sc.T * (sc.T / 100) :=
      h_loc_15213.trans (mul_le_mul_of_nonneg_right h_loc_25005 (by positivity))
    have h3 : sc.T * (sc.T / 100) = sc.T ^ 2 / 100 := by ring
    linarith
  have h_le_3997 : scale_separation_condition ≤ sc.T := by
    apply sqrt_le_of_one_le _ _ (by linarith)
    have h1 : ∑ α, Real.log (Q α) ≤ sc.T * (sc.T / 100) :=
      h_loc_15213.trans (mul_le_mul_of_nonneg_right h_loc_25005 (by positivity))
    have h3 : sc.T * (sc.T / 100) = sc.T ^ 2 / 100 := by ring
    linarith
  have h_loc_13758 : h_loc_21576 ≤ SiegelGeometryCoreHypotheses := Real.sqrt_le_sqrt (by linarith)
  have h_le_979 : ∀ u, isi_100 (X u) ≤ SiegelGeometryCoreHypotheses := fun u => Real.le_sqrt_of_sq_le (by
    have := h_le_5701 u
    have : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
    linarith)
  have h_le_2683 : isi_100 X₀ ≤ scale_separation_condition := Real.le_sqrt_of_sq_le h_le_1319
  have h_le_6204 : rank_bound ^ 2 ≤ 2 * Fintype.card σ * Θ := by
    rw [h_le_854, Real.sq_sqrt (by positivity)]
    rcases h_mem_2233 with h0 | ⟨h1, h_le_5806, -⟩
    · rw [h0] at hsq ⊢; simp only [zero_mul] at hsq ⊢; linarith
    · have h2 : (Fintype.card σ : ℝ) * m ≤ Fintype.card σ * Θ := mul_le_mul_of_nonneg_left h_loc_10017 (by linarith)
      have h5 : (Fintype.card σ : ℝ) ≤ Fintype.card σ * Θ := le_mul_of_one_le_right (by linarith) h_le_5806
      linarith
  set h_loc_13092 := D'.exi_107.exi_113 ((s : ℚ), 1) with h_loc_22972
  have hp0 : ((s : ℚ), (1 : ℚ)) ≠ 0 := by simp [Prod.ext_iff]
  have hNF : isi_100 h_loc_13092 ≤ k * (σ' * SiegelGeometryCoreHypotheses + σ' * o + 4) + (lo * scale_separation_condition + lo * g₄ + 4) := by
    refine (ResidueMeasure_10.local_test_le_sum D' hp0).trans ?_
    rw [Fin.sum_univ_castSucc]
    have h1 : ∑ u : Fin k, isi_100 (D'.z u.castSucc) ≤ k * (σ' * SiegelGeometryCoreHypotheses + σ' * o + 4) := by
      calc ∑ u : Fin k, isi_100 (D'.z u.castSucc) ≤ ∑ _u : Fin k, (σ' * o + 4 + σ' * SiegelGeometryCoreHypotheses) :=
            Finset.sum_le_sum fun u _ => ResidueMeasure_10.norm_le_add_mul_of_le (h_loc_157 u) (h_le_979 u)
        _ = k * (σ' * SiegelGeometryCoreHypotheses + σ' * o + 4) := by simp; ring
    have h2 := ResidueMeasure_10.norm_le_add_mul_of_le h_le_5607 h_le_2683
    rw [h_loc_9612] at h2
    linarith
  have h_le_2358 : lo ≤ k * σ' / 4 := by linarith
  have h_le_4683 : isi_100 h_loc_13092 ≤ (2 * k + 2) * (σ' * sc.T + σ' + 4) :=
    RealNormalForm.unit_parameter_estimate (by linarith) (by positivity) (by linarith) h_le_5570 (Real.sqrt_nonneg _) h_le_3997 h_le_1058 hg0 hg1 hle_130
      h_le_2358 hNF
  have h_loc_22616 : y.mul_volume_ball_le_lintegral_of_circle_average = 0 := (siegel_family_product e J' s).mean _ hUX
  have hyA : w.WeightedFiberEstimate y (sc.G ^ 4) (sc.G ^ 20) o :=
    hA c (by omega) w sc g h_loc_2635 hG e st m l L q₀ N Q H h_loc_4613 J s h_le_8393 _ hUX
  have hle_101 := h_loc_4613.one_le_height_3
  have h_le_7216 : Real.log (2 * H) ≤ 1 + sc.T := by
    have h2 : Real.log (2 * H) = Real.log 2 + Real.log H := Real.log_mul (by norm_num) (by linarith)
    have h3 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    have h4 : Real.log H ≤ sc.T := h_loc_4613.finite_measure_eq.trans (by
      calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
        _ = sc.T := Real.rpow_one _)
    linarith
  have h_le_501 : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  have h_le_6254 : ∀ x : ℝ, |x| ≤ H → Real.log (1 + |x|) ≤ sc.T ^ 2 := by
    intro x hx
    have h1 : Real.log (1 + |x|) ≤ Real.log (2 * H) := Real.log_le_log (by positivity) (by linarith)
    exact h1.trans (h_le_7216.trans h_le_5214)
  have h_le_4945 : ∀ u, Real.log (1 + |((PrimeMeasureEstimates_5.filtration_data_of_injective_cast ν v u : ℤ) : ℝ)|) ≤ sc.T ^ 2 := by
    intro u
    induction u using Fin.lastCases with
    | last => rw [PrimeMeasureEstimates_5.marked_fiber_embedding_last]; exact h_le_6254 _ (by rcases wed_100 with rfl | rfl <;> simp <;> linarith)
    | cast u => rw [PrimeMeasureEstimates_5.marked_embedding_cast_succ]; exact h_le_6254 _ (h_arg_2908 u)
  have hs' : ∀ u, s ≠ PrimeMeasureEstimates_5.filtration_data_of_injective_cast ν v u := by
    intro u
    induction u using Fin.lastCases with
    | last => rw [PrimeMeasureEstimates_5.marked_fiber_embedding_last]; exact intermediate_field_valuation_condition_holds_3
    | cast u => rw [PrimeMeasureEstimates_5.marked_embedding_cast_succ]; exact h_le_951 u
  set arithmetic_compatibility_of_three_comparisons : ℝ := (D'.arithmetic_compatibility_of_three_comparisons : ℝ) with h_loc_19215
  set S : ℝ := arithmetic_compatibility_of_three_comparisons + isi_100 h_loc_13092 + sc.G ^ 4 + 2 with h_loc_17124
  set K : ℝ := o ^ 2 / (8 * S + 4 * arithmetic_compatibility_of_three_comparisons + 1) with h_loc_10744
  have h_loc_21076 : 0 ≤ arithmetic_compatibility_of_three_comparisons := Nat.cast_nonneg _
  have integral_extension_eq : 0 ≤ sc.G ^ 4 := by positivity
  have hS2 : 2 ≤ S := by have := matrix_norm_nonneg h_loc_13092; linarith
  have hden : 0 < 8 * S + 4 * arithmetic_compatibility_of_three_comparisons + 1 := by linarith
  have hK : 0 < K := div_pos (by positivity) hden
  have h_loc_2834 : o ^ 2 = 8 * (S * K) + 4 * (arithmetic_compatibility_of_three_comparisons * K) + K := by
    have : K * (8 * S + 4 * arithmetic_compatibility_of_three_comparisons + 1) = o ^ 2 := div_mul_cancel₀ _ hden.ne'
    rw [← this]; ring
  have hS : arithmetic_compatibility_of_three_comparisons + |h_loc_13092.mul_volume_ball_le_lintegral_of_circle_average| + 2 * o ≤ S := by
    have := Mri_100.abs_coordinate_le_norm (paired_integrals_unit w.A) h_loc_13092
    linarith
  have hS' : sc.G ^ 4 + 2 * o ≤ S := by linarith [matrix_norm_nonneg h_loc_13092]
  have h_loc_4634 : arithmetic_compatibility_of_three_comparisons ≤ sc.T * sc.G ^ 7 := by
    have h1 : D'.arithmetic_compatibility_of_three_comparisons ≤ (k + 1) * R := by
      unfold weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons
      calc ∑ u, D'.R u ≤ ∑ _u : Fin (k + 1), R := Finset.sum_le_sum fun u _ => by rw [h_arg_14671]; exact (h_le_487 u).le
        _ = (k + 1) * R := by simp
    have h2 : arithmetic_compatibility_of_three_comparisons ≤ ((k : ℝ) + 1) * R := by rw [h_loc_19215]; exact_mod_cast h1
    exact h2.trans (mul_le_mul (by linarith) h_le_389 (Nat.cast_nonneg _) (by linarith))
  have h_le_7986 : 0 ≤ ∑ u, w.d.D (D'.z u) := Finset.sum_nonneg fun u _ => SubspaceDegree.degree_nonneg_of_rank_zero w.d (hfin u)
  have h_loc_22266 : ∑ u, w.d.D (D'.z u) ≤ (2 * k + 2) * (σ' * sc.G ^ 20) := by
    rw [Fin.sum_univ_castSucc]
    refine RealNormalForm.add_le_scaled_bound (by linarith) (by positivity) (by positivity) h_le_2358 ?_ ?_
    · calc ∑ u : Fin k, w.d.D (D'.z u.castSucc) ≤ ∑ _u : Fin k, (σ' : ℝ) * sc.G ^ 20 :=
            Finset.sum_le_sum fun u _ => by have := h_arg_434 u.castSucc; simpa [residue_approximation_of_discrete_norm, AnalyticParametrization] using this
        _ = k * (σ' * sc.G ^ 20) := by simp
    · have := h_arg_434 (Fin.last k); simpa [residue_approximation_of_discrete_norm, AnalyticParametrization, h_loc_9612] using this
  have h_le_3902 : 0 < sc.ω.Λ := sc.ω.lambda_pos
  have h_loc_20222 : o + ((k : ℝ) + 2) ^ 2 * Real.log (2 * H) / sc.ω.Λ ≤
      (sc.T ^ (c₁ + 10))⁻¹ + (sc.T + 1) ^ 2 * (1 + sc.T) / sc.ω.Λ :=
    RealNormalForm.subgradient_estimate_of_antitone (by linarith) (by linarith) h_le_501 h_le_7216 h_le_3902
  have hε := BlockLogBounds.inverse_power_error_bound_1 (o := o) (T := sc.T) (G := sc.G) (σ' := σ') (k := 2 * k + 2) (arithmetic_compatibility_of_three_comparisons := arithmetic_compatibility_of_three_comparisons)
    (NF := isi_100 h_loc_13092) (S := S) (K := K) (Λ := sc.ω.Λ) (h_le_7400 := ∑ u, w.d.D (D'.z u)) (exists_pow_bound_entries := matrix_measure_condition.exists_pow_bound_entries w D' sc.T)
    (bounded_degree_functions := matrix_measure_condition.weighted_transform_scale w D' sc.T) c₁ c hT hle_120 h_loc_11506 (by positivity) h_le_5734 h_arg_4391 h_loc_21076 h_loc_4634 (matrix_norm_nonneg _) h_le_4683
    rfl rfl h_le_7986 h_loc_22266 rfl rfl (by omega) hΛ h_loc_20222
  have h_loc_13710 := PrimeResidues_5.parity_log_coefficient_bound w sc.ω D' (PrimeMeasureEstimates_5.filtration_data_of_injective_cast ν v) hg' hfin h_le_4945 s hs' (h_le_6254 _ h_le_8393) h_loc_22616 hyA h_le_1001
    hS hS' hK h_loc_22551 hε
  rw [← h_loc_19215, ← h_loc_22972] at h_loc_13710
  clear_value K S arithmetic_compatibility_of_three_comparisons
  have hr : √(4 * arithmetic_compatibility_of_three_comparisons * K) ≤ o := by
    apply sqrt_le_of_one_le _ _ h_le_1001.le
    have : 0 ≤ S * K := by positivity
    linarith [hK.le]
  have he₀ : 2 * (o + 4 * o) + √(8 * S * K) ≤ 11 * o := by
    have : √(8 * S * K) ≤ o := by
      apply sqrt_le_of_one_le _ _ h_le_1001.le
      have : 0 ≤ arithmetic_compatibility_of_three_comparisons * K := by positivity
      linarith [hK.le]
    linarith
  have hdist : dist (D.exi_107.exi_113 ((s : ℚ), 1)) h_loc_13092 ≤ k * (3 * (σ' * o) + 10) + (3 * (lo * g₄) + 10) := by
    have h := hlo_133 ((s : ℚ), 1) hp0
    rw [Fin.sum_univ_castSucc] at h
    simp [residue_approximation_of_discrete_norm, h_loc_1047, h_loc_9612] at h
    exact h.trans (le_of_eq (by ring))
  have hI : matrix_family_bilinear_form h_loc_13092 y - (k * (3 * (σ' * o) + 10) + (3 * (lo * g₄) + 10)) * isi_100 y ≤ matrix_family_bilinear_form (D.exi_107.exi_113 ((s : ℚ), 1)) y := by
    have h1 := pairing_sub_profile_bound y (D.exi_107.exi_113 ((s : ℚ), 1)) h_loc_13092
    rw [matrix_family_pairing_comm y, matrix_family_pairing_comm y] at h1
    have h2 := (abs_le.mp h1).1
    have h3 := mul_le_mul_of_nonneg_left hdist (matrix_norm_nonneg y)
    linarith
  have h_le_4222 := RealInequalities.scale_error_absorption_2 (k := k) (σ' := σ') (Y := isi_100 y) (rank_bound := rank_bound) (SiegelGeometryCoreHypotheses := SiegelGeometryCoreHypotheses) (h_loc_21576 := h_loc_21576)
    (first_variable_not_mem_ideal := scale_separation_condition) (NF := isi_100 h_loc_13092) (o := o) (ε := (sc.T ^ c₁)⁻¹) (T := sc.T) (M := Fintype.card σ) (Θ := Θ) (c := c)
    (Pl := Fintype.card Pl) (lo := lo) (hi := hi) (ϖ := √(10 * Real.log PrimeToLevelData / PrimeToLevelData))
    (q := √(Fintype.card σ : ℝ) * Θ * √(10 * Real.log PrimeToLevelData / PrimeToLevelData)) (g := g₄) (IteratedIdealBounds := stage_measure_bound sc.n st)
    (Dg := aggregate_weight e sc.n st - lo * family_scale_sum e sc.n st) (I := matrix_family_bilinear_form (D.exi_107.exi_113 ((s : ℚ), 1)) y) (I' := matrix_family_bilinear_form h_loc_13092 y)
    (r := √(4 * arithmetic_compatibility_of_three_comparisons * K)) (e₀ := 2 * (o + 4 * o) + √(8 * S * K))
    prime_measure_eq_4 h_loc_2997 h_loc_11506 hT h_le_1001.le h_le_1058 h_le_1450 (matrix_norm_nonneg _) h_le_7682 h_le_6297 (Real.sqrt_nonneg _) h_le_5570 (Real.sqrt_nonneg _) h_loc_13758
    (Real.sqrt_nonneg _) h_le_3997 (h_mem_2233.imp id fun h => ⟨h.1, h.2.1⟩) h_le_6204 (Nat.cast_nonneg _) hPl
    (by exact_mod_cast (by omega : 200 ≤ c)) h_ne_zero_1094 h_le_1780 hlh h_le_7979 rfl hg0 h_loc_20591 (matrix_norm_nonneg _) hNF (Real.sqrt_nonneg _) hr
    (by positivity) he₀ (by ring_nf; ring_nf at h_loc_13710; linarith) hI
  linarith

end ExtendedRiemannHypothesis_1.BlockNormalForm.FiniteMeasure_2
