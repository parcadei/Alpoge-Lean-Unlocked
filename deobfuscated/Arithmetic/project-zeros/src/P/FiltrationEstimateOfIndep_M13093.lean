module
public import P.SignOrderDataOfWeights_M46995
public import P.ResidueFrameEstimate_M00577

public import P.SignOrderDataOfWeights_M46995
public import P.ResidueFrameEstimate_M00577
public import P.AffinePrimeModelMatrixCondition_M81233
public import P.PairingResidueWeights_M05742
public import P.OpenSetRatioComparison_M31794
public import P.LowCoordinateEstimate_M33499
public import P.WeightedIntegerAdmissible_M18887
public import P.RealPlaceFactorCongr_M90316
public import P.DistTranslateScaledSum_M08575
public import P.AlgebraicIndependentOfAdjoinEqTop_M62551
public import P.RationalShadowApproximation_M36193
public import P.ExistsBoundedLocalIdealExpansion_M70192
public import P.EnergyGapLePerturbedNormSq_M90292
public import P.FinsetSumCharacterCongr_M50030
public import P.DistTranslateScaledSum_M19375
public import P.DenMulMatrixEqOne_M29024
public import P.ExistsExponentialCountingParameters_M58306
public import P.CompareLocalMeasureProfiles_M75316

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.IntegrableFunctions_6
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeIntegrals

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {r : ℕ}


theorem residue_sample_evaluation_condition {a : SignOrderData r} (ha : sign_order_condition_1 1 a) (ι : ℕ ↪ ℕ) (w : marked_geometric_fiber) :
    (FilteredNilpotentGenerators.extract_weighted_indices (prime_measure_indices (p ^ (0 + 1)) ι (r + 1))).power_series_evaluation_condition (optional_residue_weight S 1 a (residue_sample_1 ι r) w) := by
  have hfix := bounded_optional_residue_weight S ha (PrimeUltrascale.factorial_bound_uniformization (p := p) (ι := ι) (r := r)) w
  have h_linIndep_45 : DependsOn (residue_sample_1 (p := p) ι r) ((prime_measure_indices (p ^ (0 + 1)) ι (r + 1) : Finset prime_measure_index) : Set prime_measure_index) := by
    intro x y h
    funext l
    exact depends_on_of_index_mem (m := 0) (l := (l : ℕ)) (I := prime_measure_indices (p ^ (0 + 1)) ι (r + 1))
      (Finset.mem_image_of_mem _ (Finset.mem_range.2 l.2)) h
  exact PrimeIndexedMeasures.eval_condition_iff_supported.2 (hfix.supported_on_of_depends_on h_linIndep_45)

theorem filtration_estimate_of_indep {a b : SignOrderData r} (ha : sign_order_condition_1 1 a) (hb : sign_order_condition_1 1 b) (ι : ℕ ↪ ℕ) (w : marked_geometric_fiber) {y : W.M.F}
    (hy : (FilteredNilpotentGenerators.extract_weighted_indices (prime_measure_indices (p ^ (0 + 1)) ι (r + 1))).uniform_polynomial_criterion W y) :
    optional_residue_weight S 1 (a + b) (residue_sample_1 ι r) w ⊞₂ y = optional_residue_weight S 1 a (residue_sample_1 ι r) w ⊞₂ (optional_residue_weight S 1 b (residue_sample_1 ι r) w ⊞₂ y) := by
  have int_109 : siegel_uniformization_1 (residue_sample_1 (p := p) ι r) := PrimeUltrascale.factorial_bound_uniformization (p := p) (ι := ι) (r := r)
  have eval2_smul_of_is_homogeneous : ∀ (c : ℝ≥0) (t : SignOrderData r), sign_order_condition_1 1 t → sign_order_condition_1 1 (c • t) := by
    intro c t ht i
    obtain ⟨h1, ⟨B, hB⟩, h3, h4⟩ := ht i
    refine ⟨fun m => (h1 m).const_smul c, ⟨c * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hB m μ) zero_le
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (h3 m μ) zero_le
    · simp only [Pi.smul_apply, h4 m hm, _root_.smul_zero]
  let K : Set W.M.F := {z | ∃ c : SignOrderData r, sign_order_condition_1 1 c ∧ z = optional_residue_weight S 1 c (residue_sample_1 ι r) w}
  have hK : BoxCone K := by
    refine ⟨⟨0 • a, eval2_smul_of_is_homogeneous 0 a ha, ?_⟩, ?_, ?_⟩
    · rw [optional_residue_weight_smul S ha 0 int_109 w, MetricCone.nnreal_zero_smul]
    · rintro c z ⟨t, ht, rfl⟩
      exact ⟨c • t, eval2_smul_of_is_homogeneous c t ht, (optional_residue_weight_smul S ht c int_109 w).symm⟩
    · rintro z ⟨t, ht, rfl⟩ z' ⟨t', ht', rfl⟩
      have h_loc_16547 : sign_order_condition_1 1 (t + t') := by
        intro i
        obtain ⟨h1, ⟨B, hB⟩, h3, h4⟩ := ht i
        obtain ⟨h_loc_21736, ⟨B', hB'⟩, h_loc_24669, h_loc_2751⟩ := ht' i
        refine ⟨fun m => (h1 m).add (h_loc_21736 m), ⟨B + B', fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
        · simp only [Pi.add_apply]
          exact add_le_add (hB m μ) (hB' m μ)
        · simp only [Pi.add_apply]
          exact add_le_add (h3 m μ) (h_loc_24669 m μ)
        · simp only [Pi.add_apply, h4 m hm, h_loc_2751 m hm, add_zero]
      exact ⟨t + t', h_loc_16547, (optional_residue_weight_add_1 S ht ht' int_109 w).symm⟩
  have hN : ∀ x ∈ K, mem_polar_cone_1 x ∧ (FilteredNilpotentGenerators.extract_weighted_indices (prime_measure_indices (p ^ (0 + 1)) ι (r + 1))).power_series_evaluation_condition x := by
    rintro x ⟨t, ht, rfl⟩
    exact ⟨residue_weight_mem_polar_cone S ht int_109 w, residue_sample_evaluation_condition S ht ι w⟩
  have h0 : (FilteredNilpotentGenerators.extract_weighted_indices (prime_measure_indices (p ^ (0 + 1)) ι (r + 1))).uniform_polynomial_criterion W (0 : W.M.F) := (FilteredNilpotentGenerators.polynomial_criterion_closed_box_cone _).1.zero
  have h := (dist_sum_sq_eq_of_box_cone hK hN ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ h0 hy).2.2
  rw [box_zero_eq_top, zero_box_add_1] at h
  rw [optional_residue_weight_add_1 S ha hb int_109 w, h]

theorem sign_order_projected_weights (f f' g g' : ℝ → ℝ≥0) :
    sign_order_data_of_weights r (com_125.Cone.pri_103 1 (f + f')) (com_125.Cone.pri_103 1 (g + g')) =
      sign_order_data_of_weights r (com_125.Cone.pri_103 1 f) (com_125.Cone.pri_103 1 g) + sign_order_data_of_weights r (com_125.Cone.pri_103 1 f') (com_125.Cone.pri_103 1 g') := by
  funext i j μ
  simp only [sign_order_data_of_weights, com_125.Cone.pri_103, Pi.add_apply]
  split_ifs <;> simp [smul_add, Pi.add_apply] <;> ring

theorem pairing_prime_projection_one {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) (hfb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B)
    (hgb : ∃ B : ℝ≥0, ∀ μ, g μ ≤ B) : sign_order_condition_1 1 (sign_order_data_of_weights r (com_125.Cone.pri_103 1 f) (com_125.Cone.pri_103 1 g)) := by
  obtain ⟨ProductCoordinateModel, hBf⟩ := hfb
  obtain ⟨TorsionUniformization_1, hBg⟩ := hgb
  intro i
  refine ⟨fun m => ?_, ⟨(r : ℝ≥0) * ProductCoordinateModel + TorsionUniformization_1, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · simp only [sign_order_data_of_weights, com_125.Cone.pri_103]
    split_ifs
    · exact (hf.const_smul _).add hg
    · exact ((measurable_const).const_smul _).add measurable_const
  · simp only [sign_order_data_of_weights, com_125.Cone.pri_103]
    split_ifs
    · rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
      refine add_le_add (mul_le_mul (by exact_mod_cast Nat.sub_le r i) (hBf μ) zero_le zero_le) (hBg μ)
    · simp
  · have hm' : ¬ m + 1 < 1 := by omega
    simp [sign_order_data_of_weights, com_125.Cone.pri_103, hm']
  · have hm' : ¬ m < 1 := by omega
    simp [sign_order_data_of_weights, com_125.Cone.pri_103, hm']

omit [Fact p.Prime] in
theorem denominator_growth_sign_order_weights (ω c : ℕ → ℝ → ℝ≥0) : denominator_growth_condition p (sign_order_data_of_weights r ω c) := by
  intro i j μ _
  simp only [sign_order_data_of_weights, Pi.add_apply, Pi.smul_apply]
  refine add_le_add (nsmul_le_nsmul_left zero_le ?_) le_rfl
  simp only [Fin.val_succ, Fin.val_castSucc]
  omega

omit [Fact p.Prime] in
theorem exists_uniform_weight_sum_bound {κ : Type} (U : κ → Set ℝ) (hU : ∀ k, IsOpen (U k) ∧ U k ⊆ ima_100 p) (a : κ → ℝ≥0)
    (T : Finset κ) : Measurable (∑ k ∈ T, a k • recursive_weight_bound (U k)) ∧ ∃ B : ℝ≥0, ∀ μ, (∑ k ∈ T, a k • recursive_weight_bound (U k)) μ ≤ B := by
  have hg : ∀ k, Measurable (recursive_weight_bound (U k)) := fun k =>
    measurable_real_toNNReal.indicator (hU k).1.measurableSet
  have hb : ∀ k μ, recursive_weight_bound (U k) μ ≤ (p : ℝ≥0) := by
    intro k μ
    by_cases hμ : μ ∈ U k
    · simp only [recursive_weight_bound, Set.indicator_of_mem hμ]
      have h := ((hU k).2 hμ).2
      exact Real.toNNReal_le_iff_le_coe.2 (by exact_mod_cast h.le)
    · simp [recursive_weight_bound, Set.indicator_of_notMem hμ]
  have hm := Finset.measurable_sum T (fun k _ => (hg k).const_smul (a k))
  have e : (∑ k ∈ T, a k • recursive_weight_bound (U k)) = fun μ => ∑ k ∈ T, (a k • recursive_weight_bound (U k)) μ := by
    funext μ
    exact Finset.sum_apply μ T _
  refine ⟨e ▸ hm, ⟨∑ k ∈ T, a k * p, fun μ => ?_⟩⟩
  rw [Finset.sum_apply]
  exact Finset.sum_le_sum fun k _ => by
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hb k μ) zero_le

theorem sum_weights_zero_off_indices {κ : Type} (U : κ → Set ℝ) (hdisj : Pairwise (Function.onFun Disjoint U)) (a : κ → ℝ≥0)
    {T : Finset κ} {k : κ} (hk : k ∉ T) : ∀ μ ∈ U k, (∑ j ∈ T, a j • recursive_weight_bound (U j)) μ = 0 := by
  intro μ hμ
  rw [Finset.sum_apply]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hjk : j ≠ k := fun h => hk (h ▸ hj)
  have h_loc_6509 : μ ∉ U j := fun h' => Set.disjoint_left.1 (hdisj hjk) h' hμ
  simp [recursive_weight_bound, Set.indicator_of_notMem h_loc_6509]

def indicator_sign_order_data (r : ℕ) (U : Set ℝ) : SignOrderData r := fun _ => com_125.Cone.pri_103 1 (recursive_weight_bound U)

omit [W.IsDense] in
theorem indicator_sign_order_condition (hW : com_125.pri_102) {U : Set ℝ} (hUo : IsOpen U) (hUI : U ⊆ ima_100 p) :
    sign_order_condition_1 1 (indicator_sign_order_data r U) := fun _ =>
  com_125.Cone.PrimeMeasures_2.prime_projection_bound (n := 1) hW hUo.measurableSet hUI (j := 1) le_rfl

theorem recursive_weight_low_estimate {U : Set ℝ} {lam : ℝ≥0} (hUI : U ⊆ ima_100 p)
    (h_loc_2816 : AffineRelationSystem p (recursive_weight_bound U) lam) (ι : ℕ ↪ ℕ) :
    com_125.Cone.homogeneous_mem_span_of_degree_gt S 1 (indicator_sign_order_data r U) (residue_sample_1 ι r) = S.irreducibility_scalar (recursive_weight_bound U) ι (low p 0 (r + 1)) := by
  rw [Ari_102.Pri_101.PrimeMass_5.lower_space_eq_shifted_diagonal, S.eval_rational_shift h_loc_2816.pf (fun _ => le_rfl)]
  simp only [com_125.Cone.homogeneous_mem_span_of_degree_gt, DerivationEmbeddingInvariance.sum_norm_dbar_sq_eq_zero_of_not_mem_tsupport]
  refine finset_sum_character_congr_1 fun α _ => ?_
  have hc : com_125.mat_100 p (recursive_weight_bound U) = recursive_weight_bound U := by simpa using com_125.Cone.PrimeMeasures_2.recursive_weight_smul_fixed (p := p) hUI 1
  have hf : (fun ω => residue_sample_1 ι r ω α) = exists_valuation_comparison_family ι (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq (1 : fib_100 p 0) (α : ℕ)) := by
    funext ω
    simp only [residue_sample_1, PrimeLinearIndependence_1.is_algebraic_of_polynomial_relation]
  rw [hf]
  simp [com_125.sum_filtration_increments, com_125.Cone.pri_103, hc, indicator_sign_order_data]

omit [W.IsDense] [Fact p.Prime] in
theorem sign_order_data_decomposition (U : Set ℝ) (δ σ : ℝ≥0) :
    interval_sign_data r U δ σ = δ • sign_order_data r 1 (recursive_weight_bound U) + (σ - δ * (r : ℝ≥0) / 2) • indicator_sign_order_data r U := by
  funext i j μ
  by_cases hj : j < 1
  · simp only [interval_sign_data, sign_order_data, indicator_sign_order_data, com_125.Cone.pri_103, hj, ite_true, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
    ring
  · simp [interval_sign_data, sign_order_data, indicator_sign_order_data, com_125.Cone.pri_103, hj]

theorem residue_sample_smul (hW : com_125.pri_102) {U : Set ℝ} {lam : ℝ≥0} (hUo : IsOpen U) (hUI : U ⊆ ima_100 p)
    (h_loc_2816 : AffineRelationSystem p (recursive_weight_bound U) lam) (ι : ℕ ↪ ℕ) (δ σ : ℝ≥0) (w : marked_geometric_fiber) :
    optional_residue_weight S 1 (interval_sign_data r U δ σ) (residue_sample_1 ι r) w =
      δ • optional_residue_weight S 1 (sign_order_data r 1 (recursive_weight_bound U)) (residue_sample_1 ι r) w ⊞₂ (σ - δ * (r : ℝ≥0) / 2) • S.irreducibility_scalar (recursive_weight_bound U) ι (low p 0 (r + 1)) := by
  have hU := PrimeUltrascale.sign_order_of_open (r := r) hW hUo hUI
  have hK := indicator_sign_order_condition (r := r) hW hUo hUI
  have int_109 : siegel_uniformization_1 (residue_sample_1 (p := p) ι r) := PrimeUltrascale.factorial_bound_uniformization
  have h_loc_23227 : sign_order_condition_1 1 (δ • sign_order_data r 1 (recursive_weight_bound U)) := fun i => com_125.PrimeMeasureEstimates_2.family_bound_smul_1 _ (hU i)
  have h_le_8713 : sign_order_condition_1 1 ((σ - δ * (r : ℝ≥0) / 2) • indicator_sign_order_data r U) := fun i => com_125.PrimeMeasureEstimates_2.family_bound_smul_1 _ (hK i)
  rw [sign_order_data_decomposition, optional_residue_weight_add_1 S h_loc_23227 h_le_8713 int_109, optional_residue_weight_smul S hU _ int_109, optional_residue_weight_smul S hK _ int_109,
    residue_weight_eq_of_constant_order S hK (fun _ => rfl) int_109, recursive_weight_low_estimate S hUI h_loc_2816]

theorem sign_order_scaled_measure (hW : com_125.pri_102) {U : Set ℝ} (hUo : IsOpen U) (hUI : U ⊆ ima_100 p) (δ σ : ℝ≥0) :
    sign_order_condition_1 1 (interval_sign_data r U δ σ) := by
  rw [sign_order_data_decomposition]
  intro i
  have hU := PrimeUltrascale.sign_order_of_open (r := r) hW hUo hUI i
  have hK := indicator_sign_order_condition (r := r) hW hUo hUI i
  simp only [Pi.add_apply, Pi.smul_apply]
  exact com_125.PrimeMeasureEstimates_2.nonnegative_family_bound_add_2 (com_125.PrimeMeasureEstimates_2.family_bound_smul_1 _ hU) (com_125.PrimeMeasureEstimates_2.family_bound_smul_1 _ hK)

omit [Fact p.Prime] in
theorem recursive_weight_bound_le_prime {U : Set ℝ} (hUI : U ⊆ ima_100 p) (μ : ℝ) : (recursive_weight_bound U μ : ℝ) ≤ p := by
  unfold recursive_weight_bound
  by_cases h : μ ∈ U
  · rw [Set.indicator_of_mem h]
    have h2 := (hUI h).2
    simp only [Real.coe_toNNReal']
    exact max_le h2.le (Nat.cast_nonneg p)
  · rw [Set.indicator_of_notMem h]
    simp

omit [Fact p.Prime] in
theorem recursive_weight_zero_off_support {U : Set ℝ} (hUI : U ⊆ ima_100 p) {μ : ℝ} (h : μ ∉ ima_100 p) : recursive_weight_bound U μ = 0 := by
  unfold recursive_weight_bound
  exact Set.indicator_of_notMem (fun hm => h (hUI hm)) _

omit [Fact p.Prime] in
theorem integrable_recursive_weight_sq {U : Set ℝ} (hUo : IsOpen U) (hUI : U ⊆ ima_100 p) :
    Integrable (fun μ => (recursive_weight_bound U μ : ℝ) ^ 2) (rea_101 p) := by
  have : IsFiniteMeasure (rea_101 p) := Pri_101.OrthogonalIdempotentDecomposition_1.is_finite_measure_real_line
  have hm : Measurable (fun μ => (recursive_weight_bound U μ : ℝ) ^ 2) := by
    unfold recursive_weight_bound
    exact ((measurable_real_toNNReal.indicator hUo.measurableSet).coe_nnreal_real).pow_const 2
  refine Integrable.of_bound hm.aestronglyMeasurable ((p : ℝ) ^ 2) (Filter.Eventually.of_forall fun μ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (NNReal.coe_nonneg _) (recursive_weight_bound_le_prime hUI μ) 2

theorem residue_index_shift {δ σ : ℝ≥0} (h : δ * (r : ℝ≥0) / 2 ≤ σ) (i : Fin (r + 1)) :
    ((δ * ((r - (i : ℕ) : ℕ) : ℝ≥0) + (σ - δ * (r : ℝ≥0) / 2) : ℝ≥0) : ℝ) = (δ : ℝ) * PrimeMeasureTheory.lie_representation_of_adjoint_generation r i + σ := by
  have hi : (i : ℕ) ≤ r := Nat.lt_succ_iff.mp i.isLt
  rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_sub h, NNReal.coe_natCast, Nat.cast_sub hi]
  simp only [PrimeMeasureTheory.lie_representation_of_adjoint_generation, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat]
  ring

theorem integral_recursive_weight_sq {U : Set ℝ} (hUI : U ⊆ ima_100 p) {δ σ : ℝ≥0} (h : δ * (r : ℝ≥0) / 2 ≤ σ) :
    sign_order_distance p 1 (interval_sign_data r U δ σ) (interval_sign_data r U δ σ) =
      ∑ i : Fin (r + 1), ((δ : ℝ) * PrimeMeasureTheory.lie_representation_of_adjoint_generation r i + σ) ^ 2 * ∫ μ in ima_100 p, (recursive_weight_bound U μ : ℝ) ^ 2 ∂rea_101 p := by
  unfold sign_order_distance
  refine Finset.sum_congr rfl fun i _ => ?_
  have h_loc_11894 : com_125.mat_100 p (interval_sign_data r U δ σ i 0) =
      (δ * ((r - (i : ℕ) : ℕ) : ℝ≥0) + (σ - δ * (r : ℝ≥0) / 2)) • recursive_weight_bound U := by
    funext μ
    unfold com_125.mat_100 interval_sign_data com_125.Cone.pri_103
    simp only [zero_lt_one, ite_true]
    by_cases hμ : μ ∈ ima_100 p
    · rw [Set.indicator_of_mem hμ]
    · rw [Set.indicator_of_notMem hμ]
      simp [recursive_weight_zero_off_support hUI hμ]
  simp only [com_125.Cone.sum_100, Finset.sum_range_one]
  rw [h_loc_11894]
  unfold pri_101
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun μ hμ => by simp [recursive_weight_zero_off_support hUI hμ]),
    ← residue_index_shift h i, ← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem projective_weight_sum_le_sum (N : Finset (OnePoint (ZMod p))) (a b : OnePoint (ZMod p) → ℝ≥0) :
    projective_weight_sum_2 N a * (r : ℝ≥0) / 2 ≤ ∑ v ∈ N, (b v + (r : ℝ≥0) * a v / 2) := by
  have h1 := projective_weight_sum_le_sum_1 N a
  calc projective_weight_sum_2 N a * (r : ℝ≥0) / 2 ≤ (∑ v ∈ N, a v) * (r : ℝ≥0) / 2 := by gcongr
    _ = ∑ v ∈ N, (r : ℝ≥0) * a v / 2 := by rw [Finset.sum_mul, Finset.sum_div]; simp only [mul_comm]
    _ ≤ ∑ v ∈ N, (b v + (r : ℝ≥0) * a v / 2) := Finset.sum_le_sum fun v _ => le_add_self


theorem projective_weight_sum_zero_2 (N : Finset (OnePoint (ZMod p))) : projective_weight_sum_2 N (fun _ => (0 : ℝ≥0)) = 0 :=
  le_antisymm ((projective_weight_sum_le_sum_1 N _).trans (by simp)) zero_le

theorem sum_disjoint_projective_weights {κ : Type} [Fintype κ] (U : κ → Set ℝ)
    (hdisj : Pairwise (Function.onFun Disjoint U)) (N : Finset (OnePoint (ZMod p))) (a b : OnePoint (ZMod p) → κ → ℝ≥0)
    {μ : ℝ} (hμ : μ ∈ ima_100 p) :
    ∑ i : Fin (r + 1), ((com_125.Cone.fin_112 N (fun v => com_125.Cone.pri_103 1 (∑ k, a v k • recursive_weight_bound (U k))) 0 μ : ℝ) *
        PrimeMeasureTheory.lie_representation_of_adjoint_generation r i + ∑ v ∈ N, (((com_125.Cone.pri_103 1 (∑ k, b v k • recursive_weight_bound (U k))) 0 μ : ℝ) +
          r * ((com_125.Cone.pri_103 1 (∑ k, a v k • recursive_weight_bound (U k))) 0 μ : ℝ) / 2)) ^ 2 =
      ∑ k, ∑ i : Fin (r + 1), ((projective_weight_sum_2 N (fun v => a v k) : ℝ) * PrimeMeasureTheory.lie_representation_of_adjoint_generation r i +
        ((∑ v ∈ N, (b v k + (r : ℝ≥0) * a v k / 2) : ℝ≥0) : ℝ)) ^ 2 * (recursive_weight_bound (U k) μ : ℝ) ^ 2 := by
  classical
  have hm : μ.toNNReal ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]
    exact lt_trans zero_lt_one hμ.1
  simp only [com_125.Cone.fin_112, com_125.Cone.pri_103, zero_lt_one, ite_true, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  by_cases h : ∃ k, μ ∈ U k
  · obtain ⟨com_109, matrix_comparison_of_local_data⟩ := h
    have hg : ∀ k, recursive_weight_bound (U k) μ = if k = com_109 then μ.toNNReal else 0 := by
      intro k
      split_ifs with hk
      · subst hk
        unfold recursive_weight_bound
        rw [Set.indicator_of_mem matrix_comparison_of_local_data]
      · unfold recursive_weight_bound
        exact Set.indicator_of_notMem (fun hk' => Set.disjoint_left.mp (hdisj hk) hk' matrix_comparison_of_local_data) _
    simp only [hg, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hf : (fun v => a v com_109 * μ.toNNReal / μ.toNNReal) = fun v => a v com_109 := by
      funext v
      exact mul_div_cancel_right₀ _ hm
    rw [hf, Finset.sum_eq_single com_109 (fun k _ hk => by simp [hk]) (fun h => absurd (Finset.mem_univ com_109) h)]
    simp only [ite_true]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    have hs : ∑ v ∈ N, ((b v com_109 : ℝ) * μ.toNNReal + r * ((a v com_109 : ℝ) * μ.toNNReal) / 2) =
        (μ.toNNReal : ℝ) * ∑ v ∈ N, ((b v com_109 : ℝ) + r * (a v com_109 : ℝ) / 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      ring
    rw [hs]
    ring
  · simp only [not_exists] at h
    have hg : ∀ k, recursive_weight_bound (U k) μ = 0 := fun k => by
      unfold recursive_weight_bound
      exact Set.indicator_of_notMem (h k) _
    simp only [hg, mul_zero, Finset.sum_const_zero, zero_div, projective_weight_sum_zero_2, NNReal.coe_zero, add_zero,
      zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, mul_zero]

theorem sum_sign_order_distances {κ : Type} [Fintype κ] (U : κ → Set ℝ) (hU : ∀ k, IsOpen (U k) ∧ U k ⊆ ima_100 p)
    (hdisj : Pairwise (Function.onFun Disjoint U)) (N : Finset (OnePoint (ZMod p))) (a b : OnePoint (ZMod p) → κ → ℝ≥0) :
    ∑ k, sign_order_distance p 1 (interval_sign_data r (U k) (projective_weight_sum_2 N fun v => a v k) (∑ v ∈ N, (b v k + (r : ℝ≥0) * a v k / 2)))
        (interval_sign_data r (U k) (projective_weight_sum_2 N fun v => a v k) (∑ v ∈ N, (b v k + (r : ℝ≥0) * a v k / 2))) ≤
      bound p r N (fun v => com_125.Cone.pri_103 1 (∑ k, a v k • recursive_weight_bound (U k)))
        (fun v => com_125.Cone.pri_103 1 (∑ k, b v k • recursive_weight_bound (U k))) 0 := by
  classical
  have h_loc_18809 : MeasurableSet (ima_100 p) := com_125.Cone.mea_101
  have hint : ∀ k (c : ℝ), Integrable (fun μ => c * (recursive_weight_bound (U k) μ : ℝ) ^ 2) ((rea_101 p).restrict (ima_100 p)) :=
    fun k c => ((integrable_recursive_weight_sq (hU k).1 (hU k).2).integrableOn).const_mul c
  apply le_of_eq
  unfold bound
  rw [setIntegral_congr_fun h_loc_18809 (fun μ hμ => sum_disjoint_projective_weights U hdisj N a b hμ),
    integral_finsetSum _ (fun k _ => integrable_finsetSum _ (fun i _ => hint k _))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_recursive_weight_sq (hU k).2 (projective_weight_sum_le_sum N _ _), integral_finsetSum _ (fun i _ => hint k _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul]

end ExtendedRiemannHypothesis_1.IntegrableFunctions_6
