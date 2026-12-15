module
public import P.UniformEncodingSizeBounds_M52649
public import P.PolynomialScaleBoundOfMeasure_M07717
public import P.ExistsFiniteIndexFamilies_M55814
public import P.FiniteBallScaleParameters_M17391
public import P.DyadicIntegralSumBound_M75330
public import P.WittFiltrationFinsetProd_M87557
public import P.SiegelUniformizationCoordinate_M38119
public import P.LinearFunctionalBoundOfThresholds_M01794
public import P.ProfileBoundOfMeasurableBounded_M69371
public import P.IndexedWeightNonneg_M08063

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
namespace ArithmeticAverages
open com_125.ValuativeRankOneBounds

section local_section_analytic_derivative_condition
variable {w : FlatUltrafilterModel} {κ : ℕ} {ω : indexed_polynomial_family_parameter_condition} {g : FiniteSetWithZeroAndFinset} {L m h k Y : ℕ} {ℓ S G wd : ℝ} {r : ℕ → ℝ}
  {iA is_term_binary_apply : ℕ → ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]



theorem local_ball_parameter_bounds (h_le_8075 : MeasureParameterBounds κ ω g L m h k Y ℓ S G wd) :
    (1 : ℝ) ≤ m ∧ ℓ ≤ m ∧ (m : ℝ) ^ 3 ≤ S ∧ (m : ℝ) ^ 3 ≤ wd ∧ ((2 : ℝ) ^ h) ^ 2 ≤ S := by
  have hm : (1 : ℝ) ≤ m := le_trans (by norm_num) h_le_8075.m_ge
  have hκ := h_le_8075.kappa_bound
  have h_le_7570 : (1 : ℝ) ≤ 200 * ℓ := by linarith [h_le_8075.log_bound_3]
  have hℓ : ℓ ≤ m := by
    calc ℓ ≤ 200 * ℓ := by linarith [h_le_8075.log_bound_3]
      _ ≤ (200 * ℓ) ^ κ := le_self_pow₀ h_le_7570 (by omega)
      _ ≤ m := h_le_8075.log_sum_identity
  have root_relations : (m : ℝ) ^ 3 ≤ S := (pow_le_pow_right₀ hm (by omega)).trans h_le_8075.bound_refl
  have hS1 : (1 : ℝ) ≤ S := le_trans (one_le_pow₀ hm) root_relations
  have h_loc_18223 : (m : ℝ) ^ 3 ≤ wd :=
    root_relations.trans ((le_self_pow₀ hS1 (by norm_num)).trans (scale_pow_le_width h_le_8075))
  refine ⟨hm, hℓ, root_relations, h_loc_18223, ?_⟩
  have hA := h_le_8075.generated_subring_le
  have h_ne_zero_861 : (0 : ℝ) ≤ 2 ^ h := by positivity
  calc ((2 : ℝ) ^ h) ^ 2 ≤ (2 * (m : ℝ) ^ 6) ^ 2 := by gcongr
    _ = 4 * (m : ℝ) ^ 12 := by ring
    _ ≤ (m : ℝ) ^ 13 := by
      have : (4 : ℝ) ≤ m := le_trans (by norm_num) h_le_8075.m_ge
      have h12 : (0 : ℝ) ≤ (m : ℝ) ^ 12 := by positivity
      calc 4 * (m : ℝ) ^ 12 ≤ m * (m : ℝ) ^ 12 := by gcongr
        _ = (m : ℝ) ^ 13 := by ring
    _ ≤ (m : ℝ) ^ (40 * κ) := pow_le_pow_right₀ hm (by omega)
    _ ≤ S := h_le_8075.bound_refl

theorem product_le_global_bound (h_le_8075 : MeasureParameterBounds κ ω g L m h k Y ℓ S G wd) :
    ((2 : ℝ) ^ h) ^ 2 * m * (m * wd) * (200 * ℓ) ^ κ ≤ G := by
  obtain ⟨hm, -, -, h_loc_18223, -⟩ := local_ball_parameter_bounds h_le_8075
  have h_loc_20383 : 0 ≤ wd := le_trans (by positivity) h_loc_18223
  have h_ne_zero_134 : 0 ≤ 200 * ℓ := by linarith [h_le_8075.log_bound_3]
  have h_ne_zero_861 : (0 : ℝ) ≤ 2 ^ h := by positivity
  have h7 : (m : ℝ) ^ 7 ≤ wd ^ 3 :=
    calc (m : ℝ) ^ 7 ≤ (m : ℝ) ^ 9 := pow_le_pow_right₀ hm (by norm_num)
      _ = ((m : ℝ) ^ 3) ^ 3 := by ring
      _ ≤ wd ^ 3 := by gcongr
  calc ((2 : ℝ) ^ h) ^ 2 * m * (m * wd) * (200 * ℓ) ^ κ
      ≤ (2 * (m : ℝ) ^ 6) ^ 2 * m * (m * wd) * m := by
        gcongr
        · exact h_le_8075.generated_subring_le
        · exact h_le_8075.log_sum_identity
    _ = 4 * (m : ℝ) ^ 8 * wd * (m : ℝ) ^ 7 := by ring
    _ ≤ 4 * (m : ℝ) ^ 8 * wd * wd ^ 3 := by gcongr
    _ ≤ (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 := by
      have : 0 ≤ (m : ℝ) ^ 8 * wd ^ 4 := by positivity
      nlinarith
    _ ≤ G := h_le_8075.fourth_pow_le_power

theorem local_ball_family_estimate (h_le_8075 : MeasureParameterBounds κ ω g L m h k Y ℓ S G wd) {ι : Type} [Fintype ι]
    {a : Nat.Primes → ι → ℕ → ℝ → ℝ≥0} (hc : (Fintype.card ι : ℝ) ≤ ((2 : ℝ) ^ h) ^ 2)
    (hst : ∀ P ∈ ω.S, ∀ x, nonnegative_function_family_bound (2 * m) (a P x)) (hle : ∀ P x i μ, (a P x i μ : ℝ) ≤ 1) :
    prime_family_estimate ω S (2 * m) a := by
  obtain ⟨hm, hℓ, root_relations, -, h_le_13⟩ := local_ball_parameter_bounds h_le_8075
  have hS1 : (1 : ℝ) ≤ S := le_trans (one_le_pow₀ hm) root_relations
  refine ⟨fun P hP => ⟨hst P hP, fun x i μ => (hle P x i μ).trans hS1⟩, hc.trans h_le_13, fun P hP => ?_⟩
  have exh_100 := h_le_8075.log_prime_pow_le_sq P hP
  have hle_124 : 0 ≤ Real.log (P : ℕ) := Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
  push_cast
  calc 2 * (m : ℝ) * Real.log (P : ℕ) ≤ 2 * m * m := by gcongr; exact exh_100.trans hℓ
    _ ≤ (m : ℝ) ^ 3 := by
      have : (2 : ℝ) ≤ m := le_trans (by norm_num) h_le_8075.m_ge
      have : (0 : ℝ) ≤ m * m := by positivity
      nlinarith
    _ ≤ S := root_relations

theorem projector_mono (A α : ℕ) {x y : ℝ} (hxy : x ≤ y) : conjugate_projector_intertwining A α x ≤ conjugate_projector_intertwining A α y := by
  unfold conjugate_projector_intertwining
  exact min_le_min le_rfl (max_le_max (by gcongr) le_rfl)

theorem eq_zero_of_min_sum_eq_zero {x y z : ℝ≥0} (h : min 1 (x + y + z) = 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  have h1 : x + y + z = 0 := by
    rcases min_choice (1 : ℝ≥0) (x + y + z) with h' | h'
    · rw [h'] at h; exact absurd h one_ne_zero
    · rwa [h'] at h
  obtain ⟨hxy, hz⟩ := add_eq_zero.mp h1
  obtain ⟨hx, hy⟩ := add_eq_zero.mp hxy
  exact ⟨hx, hy, hz⟩

theorem measure_threshold_nonneg (B₁ : ℕ) : 0 ≤ measure_threshold B₁ := by
  unfold measure_threshold
  have : (1 : ℝ) ≤ (finite_measure_bound_3 B₁ : ℝ) := by unfold finite_measure_bound_3; norm_cast; omega
  have := Real.log_nonneg this
  linarith

theorem normalized_weight_bound_1 (hT : FiniteBallScaleParameters g L m (2 ^ h) k wd r iA is_term_binary_apply) (α a : Fin (2 ^ h)) :
    nonnegative_function_family_bound (2 * m) (fun i μ =>
      (conjugate_projector_intertwining (2 ^ h) a (indexed_weight m k wd (r α) μ i / measure_threshold (measure_index_bound m))).toNNReal) := by
  refine ⟨fun i => ?_, ⟨1, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · have hc : Continuous (conjugate_projector_intertwining (2 ^ h) a) := by
      unfold conjugate_projector_intertwining; fun_prop
    exact (hc.measurable.comp ((measurable_indexed_weight m k wd (r α) i).div_const _)).real_toNNReal
  · have : conjugate_projector_intertwining (2 ^ h) a (indexed_weight m k wd (r α) μ i / measure_threshold (measure_index_bound m)) ≤ 1 := by
      unfold conjugate_projector_intertwining; exact min_le_left _ _
    simpa using this
  · apply Real.toNNReal_le_toNNReal
    apply projector_mono
    exact div_le_div_of_nonneg_right (indexed_weight_antitone m k wd (r α) μ (Nat.le_succ i))
      (measure_threshold_nonneg _)
  · funext μ
    have hj := congrFun ((tower_weight_bound (ℓ := 0) hT α a).2.2.2 i hi) μ
    exact (eq_zero_of_min_sum_eq_zero hj).1

theorem local_ball_estimate_of_fin_family (h_le_8075 : MeasureParameterBounds κ ω g L m h k Y ℓ S G wd)
    (hT : FiniteBallScaleParameters g L m (2 ^ h) k wd r iA is_term_binary_apply) (h_loc_2624 : σ ≃ Fin (2 ^ h) × Fin (2 ^ h)) {q : ℕ} [NeZero q]
    (hq : polynomial_scale_bound κ ω m ℓ S wd (2 * m) q)
    (H : ∀ α : Fin (2 ^ h), w.BaseChangeCompatibility ω S (2 * m) (fun (_ : Nat.Primes) (a : Fin (2 ^ h)) i μ =>
          (conjugate_projector_intertwining (2 ^ h) a (indexed_weight m k wd (r α) μ i / measure_threshold (measure_index_bound m))).toNNReal) (fun _ => q)
        ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) ((m : ℝ) ^ 30)⁻¹) :
    w.BaseChangeCompatibility ω S (2 * m) (fun (_ : Nat.Primes) (x : σ) i μ =>
              (conjugate_projector_intertwining (2 ^ h) (h_loc_2624 x).2 (indexed_weight m k wd (r (h_loc_2624 x).1) μ i / measure_threshold (measure_index_bound m))).toNNReal)
        (fun _ => q) ((2 : ℝ) ^ h * ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) + S ^ 31)
        ((2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S) := by
  obtain ⟨hm, -, -, h_loc_18223, h_le_13⟩ := local_ball_parameter_bounds h_le_8075
  have h_loc_20383 : 0 ≤ wd := le_trans (by positivity) h_loc_18223
  have h_ne_zero_134 : 0 ≤ 200 * ℓ := by linarith [h_le_8075.log_bound_3]
  have hA1 : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
  have h_loc_19150 := product_le_global_bound h_le_8075
  have hB1 : (2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ ≤ G := by
    refine le_trans ?_ h_loc_19150
    have : 0 ≤ (2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ := by positivity
    nlinarith
  have hcast : ((2 ^ h : ℕ) : ℝ) = (2 : ℝ) ^ h := by push_cast; rfl
  have h_loc_16756 : ∑ _a : Fin (2 ^ h), (2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ =
      (2 : ℝ) ^ h * ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h_loc_5952 : ∑ _a : Fin (2 ^ h), ((m : ℝ) ^ 30)⁻¹ = (2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hBs : ∑ _a : Fin (2 ^ h), (2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ ≤ G := by
    rw [h_loc_16756]; refine le_trans (le_of_eq ?_) h_loc_19150; ring
  have he : ((m : ℝ) ^ 30)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hm)
  have h_loc_17243 : ∀ (α : Fin (2 ^ h)) (P : Nat.Primes) (a : Fin (2 ^ h)) (i : ℕ) (μ : ℝ),
      (((conjugate_projector_intertwining (2 ^ h) a (indexed_weight m k wd (r α) μ i / measure_threshold (measure_index_bound m))).toNNReal : ℝ≥0) : ℝ) ≤ 1 := by
    intro α P a i μ
    have : conjugate_projector_intertwining (2 ^ h) a (indexed_weight m k wd (r α) μ i / measure_threshold (measure_index_bound m)) ≤ 1 := by
      unfold conjugate_projector_intertwining; exact min_le_left _ _
    simpa using this
  have h_le_6905 : (((2 ^ h : ℕ) : ℝ)) ^ 2 ≤ S := by rw [hcast]; exact h_le_13
  have height_bound_prod := FlatUltrafilterModel.BaseChangeCompatibility.witt_filtration_finset_prod (w := w) h_le_8075.ultrafilter_scale_of_bounds (n := 2 * m) (A := 2 ^ h) h_le_6905
    (s := fun α (_ : Nat.Primes) (a : Fin (2 ^ h)) i μ =>
      (conjugate_projector_intertwining (2 ^ h) a (indexed_weight m k wd (r α) μ i / measure_threshold (measure_index_bound m))).toNNReal)
    (q := fun _ _ => q) (B := fun _ => (2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ)
    (e := fun _ => ((m : ℝ) ^ 30)⁻¹) (fun _ => hB1) hBs (fun _ => he)
    (fun α _ _ a => normalized_weight_bound_1 hT α a) h_loc_17243 (uniform_encoding_size_bounds h_le_8075 hq _).1 H
  have hst : prime_family_estimate ω S (2 * m) (fun (_ : Nat.Primes) (x : Fin (2 ^ h) × Fin (2 ^ h)) i μ =>
      (conjugate_projector_intertwining (2 ^ h) x.1 (indexed_weight m k wd (r x.2) μ i / measure_threshold (measure_index_bound m))).toNNReal) := by
    refine local_ball_family_estimate h_le_8075 ?_ (fun _ _ x => normalized_weight_bound_1 hT x.2 x.1) (fun P x => h_loc_17243 x.2 P x.1)
    simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; rw [sq]
  have twisted_real_part_cosine_bound := PrimeMeasure_5.reindex_prime_family (w := w) ((Equiv.prodComm _ _).trans h_loc_2624.symm) (q := fun _ : σ => q)
    (p := fun _ => q) (fun _ => rfl)
    (a' := fun (_ : Nat.Primes) (x : σ) i μ =>
      (conjugate_projector_intertwining (2 ^ h) (h_loc_2624 x).2 (indexed_weight m k wd (r (h_loc_2624 x).1) μ i / measure_threshold (measure_index_bound m))).toNNReal)
    hst (fun P _ y => by simp [Equiv.prodComm]) height_bound_prod
  refine FlatUltrafilterModel.BaseChangeCompatibility.mono' twisted_real_part_cosine_bound ?_ ?_
  · rw [h_loc_16756]
  · rw [h_loc_5952]

theorem disjoint_log_balls_of_lt (g : FiniteSetWithZeroAndFinset) {i j : ℕ} (hij : i < j) : Disjoint (g.tendsto_centered_value_log i) (g.tendsto_centered_value_log j) := by
  unfold FiniteSetWithZeroAndFinset.tendsto_centered_value_log
  rw [Set.disjoint_left]
  rintro μ ⟨-, h1⟩ ⟨h2, -⟩
  have hij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
  have : g.β * Real.exp ((i + 1) * g.η) ≤ g.β * Real.exp (j * g.η) := by
    have := g.beta_condition
    have := g.inv_sq_pos
    gcongr
  linarith

theorem measure_profile_le_one_1 {L : ℕ} (t : Tow_100 g L) (iA d : ℕ) (μ : ℝ) :
    t.measure_profile iA d μ ≤ 1 := by
  unfold Tow_100.measure_profile
  calc ∑ i ∈ Finset.range iA, (if d < t.linear_functional_bound_of_thresholds i then (g.tendsto_centered_value_log i).indicator 1 μ else 0)
      ≤ ∑ i ∈ Finset.range iA, (g.tendsto_centered_value_log i).indicator (1 : ℝ → ℝ≥0) μ :=
        Finset.sum_le_sum fun i _ => by split_ifs <;> simp
    _ ≤ 1 := by
      by_cases hμ : ∃ i ∈ Finset.range iA, μ ∈ g.tendsto_centered_value_log i
      · obtain ⟨i₀, hi₀, h_arg_13947⟩ := hμ
        have eva_108 : ∀ j ∈ Finset.range iA, j ≠ i₀ → (g.tendsto_centered_value_log j).indicator (1 : ℝ → ℝ≥0) μ = 0 := by
          intro j _ hj
          apply Set.indicator_of_notMem
          intro h_loc_6509
          rcases lt_or_gt_of_ne hj with h' | h'
          · exact Set.disjoint_left.mp (disjoint_log_balls_of_lt g h') h_loc_6509 h_arg_13947
          · exact Set.disjoint_left.mp (disjoint_log_balls_of_lt g h') h_arg_13947 h_loc_6509
        rw [Finset.sum_eq_single_of_mem i₀ hi₀ eva_108]
        simp [Set.indicator_of_mem h_arg_13947]
      · push Not at hμ
        rw [Finset.sum_eq_zero (fun i hi => Set.indicator_of_notMem (hμ i hi) _)]
        exact zero_le_one

theorem tower_measure_profile_bound (hT : FiniteBallScaleParameters g L m (2 ^ h) k wd r iA is_term_binary_apply) (α a : Fin (2 ^ h)) :
    nonnegative_function_family_bound (2 * m) ((tower_constants_at hT α a α.isLt).measure_profile L) := by
  refine ⟨fun d => ?_, ⟨1, fun d μ => measure_profile_le_one_1 _ _ _ _⟩, fun d μ => ?_, fun d hd => ?_⟩
  · unfold Tow_100.measure_profile
    refine Finset.measurable_sum _ (fun i _ => ?_)
    split_ifs
    · exact measurable_one.indicator (by unfold FiniteSetWithZeroAndFinset.tendsto_centered_value_log; exact measurableSet_Ioc)
    · exact measurable_const
  · unfold Tow_100.measure_profile
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h1 : d + 1 < (tower_constants_at hT α a α.isLt).linear_functional_bound_of_thresholds i
    · have h2 : d < (tower_constants_at hT α a α.isLt).linear_functional_bound_of_thresholds i := by omega
      simp [h1, h2]
    · simp [h1]
  · funext μ
    have hj := congrFun ((tower_weight_bound (ℓ := 0) hT α a).2.2.2 d hd) μ
    exact (eq_zero_of_min_sum_eq_zero hj).2.2

theorem local_ball_estimate_of_base_change (h_le_8075 : MeasureParameterBounds κ ω g L m h k Y ℓ S G wd)
    (hT : FiniteBallScaleParameters g L m (2 ^ h) k wd r iA is_term_binary_apply) (h_loc_2624 : σ ≃ Fin (2 ^ h) × Fin (2 ^ h)) {q : ℕ} [NeZero q]
    (hq : polynomial_scale_bound κ ω m ℓ S wd (2 * m) q)
    (H : ∀ x : σ, w.BaseChangeCompatibility ω S (2 * m) (fun (_ : Nat.Primes) (_ : Unit) =>
        (tower_constants_at hT (h_loc_2624 x).1 (h_loc_2624 x).2 (h_loc_2624 x).1.isLt).measure_profile L) (fun _ => q) (m * wd) ((m : ℝ) ^ 38)⁻¹) :
    w.BaseChangeCompatibility ω S (2 * m) (fun (_ : Nat.Primes) (x : σ) =>
        (tower_constants_at hT (h_loc_2624 x).1 (h_loc_2624 x).2 (h_loc_2624 x).1.isLt).measure_profile L) (fun _ => q)
      (Fintype.card σ * (m * wd) + S ^ 31) (Fintype.card σ * ((m : ℝ) ^ 38)⁻¹ + 1 / S) := by
  obtain ⟨hm, -, -, h_loc_18223, h_le_13⟩ := local_ball_parameter_bounds h_le_8075
  have h_loc_20383 : 0 ≤ wd := le_trans (by positivity) h_loc_18223
  have h_le_7570 : (1 : ℝ) ≤ (200 * ℓ) ^ κ := one_le_pow₀ (by linarith [h_le_8075.log_bound_3])
  have hA1 : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
  have h_loc_19150 := product_le_global_bound h_le_8075
  have hcard : (Fintype.card σ : ℝ) = ((2 : ℝ) ^ h) ^ 2 := by
    rw [Fintype.card_congr h_loc_2624, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hsum : ∑ _x : σ, (m : ℝ) * wd = Fintype.card σ * (m * wd) := by
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_loc_5952 : ∑ _x : σ, ((m : ℝ) ^ 38)⁻¹ = Fintype.card σ * ((m : ℝ) ^ 38)⁻¹ := by
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hBs : ∑ _x : σ, (m : ℝ) * wd ≤ G := by
    rw [hsum, hcard]
    refine le_trans ?_ h_loc_19150
    have h0 : 0 ≤ ((2 : ℝ) ^ h) ^ 2 * (m * wd) := by positivity
    calc ((2 : ℝ) ^ h) ^ 2 * (m * wd) = ((2 : ℝ) ^ h) ^ 2 * (m * wd) * 1 * 1 := by ring
      _ ≤ ((2 : ℝ) ^ h) ^ 2 * (m * wd) * m * (200 * ℓ) ^ κ := by gcongr
      _ = ((2 : ℝ) ^ h) ^ 2 * m * (m * wd) * (200 * ℓ) ^ κ := by ring
  have hB : (m : ℝ) * wd ≤ G := by
    refine le_trans ?_ hBs
    rw [hsum, hcard]
    have : (1 : ℝ) ≤ ((2 : ℝ) ^ h) ^ 2 := one_le_pow₀ hA1
    have h0 : 0 ≤ (m : ℝ) * wd := by positivity
    nlinarith
  have he : ((m : ℝ) ^ 38)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hm)
  have hσ : (Fintype.card σ : ℝ) ≤ S := hcard ▸ h_le_13
  have hsg := FlatUltrafilterModel.BaseChangeCompatibility.prime_family_scale_bound (w := w) h_le_8075.ultrafilter_scale_of_bounds (n := 2 * m) hσ
    (s := fun x (_ : Nat.Primes) => (tower_constants_at hT (h_loc_2624 x).1 (h_loc_2624 x).2 (h_loc_2624 x).1.isLt).measure_profile L)
    (q := fun _ => q) (B := fun _ => (m : ℝ) * wd) (e := fun _ => ((m : ℝ) ^ 38)⁻¹)
    (fun _ => hB) hBs (fun _ => he) (fun x _ _ => tower_measure_profile_bound hT (h_loc_2624 x).1 (h_loc_2624 x).2)
    (fun x _ d μ => by exact_mod_cast measure_profile_le_one_1 _ L d μ) (uniform_encoding_size_bounds h_le_8075 hq σ).1 H
  refine FlatUltrafilterModel.BaseChangeCompatibility.mono' hsg ?_ ?_
  · rw [hsum]
  · rw [h_loc_5952]

end local_section_analytic_derivative_condition

end ArithmeticAverages
end com_125
