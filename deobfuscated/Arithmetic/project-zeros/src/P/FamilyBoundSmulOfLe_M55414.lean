module
public import P.BilinearOperationBound_M26065
public import P.LatticePointHeightEstimate_M82320
public import P.ProjectiveValueComparison_M47090
public import P.PairingResidueWeights_M05742

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.Full_1.LocalPlaceEstimates
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.Full_1

variable {w : com_125.FlatUltrafilterModel}

private lemma interval_index_unique_1 {g : FiniteSetWithZeroAndFinset} {i j : ℕ} {μ : ℝ} (hi : μ ∈ g.tendsto_centered_value_log i) (hj : μ ∈ g.tendsto_centered_value_log j) : i = j := by
  have key : ∀ {a b : ℕ}, μ ∈ g.tendsto_centered_value_log a → μ ∈ g.tendsto_centered_value_log b → a ≤ b := by
    intro a b ha hb
    simp only [FiniteSetWithZeroAndFinset.tendsto_centered_value_log, Set.mem_Ioc] at ha hb
    have h1 : g.β * Real.exp (a * g.η) < g.β * Real.exp ((b + 1) * g.η) := lt_of_lt_of_le ha.1 hb.2
    have h2 : Real.exp (a * g.η) < Real.exp ((b + 1) * g.η) := lt_of_mul_lt_mul_left h1 g.beta_condition.le
    have h3 : (a : ℝ) * g.η < (b + 1) * g.η := Real.exp_lt_exp.mp h2
    have h4 : (a : ℝ) < b + 1 := lt_of_mul_lt_mul_right h3 g.inv_sq_pos.le
    have h5 : a < b + 1 := by exact_mod_cast h4
    omega
  exact le_antisymm (key hi hj) (key hj hi)

private lemma ball_weight_sequence_of_mem {g : FiniteSetWithZeroAndFinset} {f : ℕ → ℕ} {i₀ : ℕ} (hi₀ : i₀ < g.K) {μ : ℝ} (hμ : μ ∈ g.tendsto_centered_value_log i₀)
    (j : ℕ) : ball_weight_sequence g f j μ = if j < f i₀ then 1 else 0 := by
  unfold ball_weight_sequence
  rw [Finset.sum_eq_single i₀]
  · split_ifs <;> simp [hμ]
  · intro i _ eva_108
    have hn : μ ∉ g.tendsto_centered_value_log i := fun h => eva_108 (interval_index_unique_1 h hμ)
    split_ifs <;> simp [hn]
  · intro h
    exact absurd (Finset.mem_range.mpr hi₀) h

private lemma ball_weight_sequence_of_not_mem {g : FiniteSetWithZeroAndFinset} {f : ℕ → ℕ} {μ : ℝ} (h : ∀ i < g.K, μ ∉ g.tendsto_centered_value_log i) (j : ℕ) :
    ball_weight_sequence g f j μ = 0 := by
  unfold ball_weight_sequence
  refine Finset.sum_eq_zero fun i hi => ?_
  have hn := h i (Finset.mem_range.mp hi)
  split_ifs <;> simp [hn]

private lemma ball_scale_eq_of_mem {g : FiniteSetWithZeroAndFinset} {f : ℕ → ℕ} {i₀ : ℕ} (hi₀ : i₀ < g.K) {μ : ℝ} (hμ : μ ∈ g.tendsto_centered_value_log i₀) :
    ball_scale_bound_1 g f μ = f i₀ := by
  unfold ball_scale_bound_1
  rw [Finset.sum_eq_single i₀]
  · simp [hμ]
  · intro i _ eva_108
    have hn : μ ∉ g.tendsto_centered_value_log i := fun h => eva_108 (interval_index_unique_1 h hμ)
    simp [hn]
  · intro h
    exact absurd (Finset.mem_range.mpr hi₀) h

private lemma ball_scale_zero_of_not_mem {g : FiniteSetWithZeroAndFinset} {f : ℕ → ℕ} {μ : ℝ} (h : ∀ i < g.K, μ ∉ g.tendsto_centered_value_log i) :
    ball_scale_bound_1 g f μ = 0 := by
  unfold ball_scale_bound_1
  refine Finset.sum_eq_zero fun i hi => ?_
  simp [h i (Finset.mem_range.mp hi)]

private lemma ball_scale_residual_eq_weight (g : FiniteSetWithZeroAndFinset) (f : ℕ → ℕ) (j : ℕ) (μ : ℝ) :
    IsSaturated_1.algebraic_independent_of_adjoin_eq_top (ball_scale_bound_1 g f) j μ = ball_weight_sequence g f j μ := by
  by_cases h : ∃ i < g.K, μ ∈ g.tendsto_centered_value_log i
  · obtain ⟨i₀, hi₀, hμ⟩ := h
    rw [ball_weight_sequence_of_mem hi₀ hμ, IsSaturated_1.algebraic_independent_of_adjoin_eq_top, ball_scale_eq_of_mem hi₀ hμ]
  · push_neg at h
    rw [ball_weight_sequence_of_not_mem h, IsSaturated_1.algebraic_independent_of_adjoin_eq_top, ball_scale_zero_of_not_mem h]
    simp

private lemma ball_weight_le_one (g : FiniteSetWithZeroAndFinset) (f : ℕ → ℕ) (j : ℕ) (μ : ℝ) : ball_weight_sequence g f j μ ≤ 1 := by
  by_cases h : ∃ i < g.K, μ ∈ g.tendsto_centered_value_log i
  · obtain ⟨i₀, hi₀, hμ⟩ := h
    rw [ball_weight_sequence_of_mem hi₀ hμ]
    split_ifs <;> simp
  · push_neg at h
    rw [ball_weight_sequence_of_not_mem h]
    exact zero_le_one

private lemma nonnegative_ball_weight_sequence (g : FiniteSetWithZeroAndFinset) {f : ℕ → ℕ} {n : ℕ} (hf : ∀ i, f i ≤ n) : nonnegative_function_family_bound n (ball_weight_sequence g f) := by
  refine ⟨fun j => ?_, ⟨1, ball_weight_le_one g f⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold ball_weight_sequence
    refine Finset.measurable_sum _ fun i _ => ?_
    split_ifs
    · exact measurable_const.indicator (show MeasurableSet (g.tendsto_centered_value_log i) from measurableSet_Ioc)
    · exact measurable_const
  · unfold ball_weight_sequence
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with h1 h2 <;> first | exact le_rfl | positivity | (exfalso; omega)
  · funext μ
    unfold ball_weight_sequence
    refine Finset.sum_eq_zero fun i _ => ?_
    have : ¬ j < f i := by have := hf i; omega
    simp [this]

private lemma family_bound_smul_of_le {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (c : ℝ≥0) : nonnegative_function_family_bound n (c • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hmono, hz⟩ := ha
  refine ⟨fun j => ?_, ⟨c * B, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · exact measurable_const.mul (hm j)
  · simpa [Pi.smul_apply, smul_eq_mul] using mul_le_mul_of_nonneg_left (hB j μ) (zero_le : (0 : ℝ≥0) ≤ c)
  · simpa [Pi.smul_apply, smul_eq_mul] using mul_le_mul_of_nonneg_left (hmono j μ) (zero_le : (0 : ℝ≥0) ≤ c)
  · funext μ
    simp [Pi.smul_apply, hz j hj]

private lemma nat_eq_of_zmod_eq {P a b : ℕ} (ha : a < P) (hb : b < P) (h : ((a : ZMod P)) = b) : a = b := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h

open Classical in
theorem uniform_prime_weight_bound (g : FiniteSetWithZeroAndFinset) (f : ℕ → ℕ) {n : ℕ} (pairing_neg_left : ∀ i, f i ≤ n) (m k : ℕ) {ϖ : ℝ≥0} (hϖ : 0 < ϖ)
    (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) {E : characteristic_locus → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n)} (hE : siegel_uniformization_1 E) :
    ultrafilter_prime_weight (w := w) n ϖ m k g f P E = (3 : ℝ≥0) • ((((3 : ℕ) : ℝ≥0) * ϖ)⁻¹ •
      real_place_factor (P : ℕ) (Finset.univ.image fun i => marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) i)))
        (complex_period_condition.extended_residue_parameter (w := w) (r := m) P n (![0, 1, 2] : Fin 3 → ℤ) marked_fiber_triple ϖ (fun i => bounded_weighted_family_estimate (marked_fiber_triple i))
          (fun i => marked_fiber_weight_1 k (marked_fiber_triple i)) (fun _ _ => ball_weight_sequence g f) E)
        (complex_period_condition.projective_reduction_1 (P : ℕ) (1, 0))) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have h7 : 7 ≤ (P : ℕ) := hP
  set Z : characteristic_locus → Fin (m + 1) → ZMod ((P : ℕ) ^ n) := fun o l => E o ((), l) with h_arg_7554
  have int_109 : siegel_uniformization_1 Z :=
    Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.siegel_uniformization_comp_equiv hE (Equiv.arrowCongr (Equiv.punitProd (Fin (m + 1))) (Equiv.refl _))
  have hc : (3 : ℝ≥0) * (((3 : ℕ) : ℝ≥0) * ϖ)⁻¹ = ϖ⁻¹ := by
    rw [mul_inv, ← mul_assoc, Nat.cast_ofNat, mul_inv_cancel₀ (by norm_num), one_mul]
  rw [smul_smul, hc]
  unfold ultrafilter_prime_weight
  rw [dif_pos h7]
  unfold IsSaturated_1.exists_congruent_factor
  have hP2 : (P : ℕ) ≠ 2 := by omega
  have h_loc_2541 : (Finset.univ.image fun i => marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) i))) =
      {((0 : ZMod P) : OnePoint (ZMod P)), ((1 : ZMod P) : OnePoint (ZMod P)),
        ((2 : ZMod P) : OnePoint (ZMod P))} := by
    ext u
    simp [Fin.exists_fin_succ, marked_geometric_fiber.exists_multiple_of_eigenvalue_mem, eq_comm]
  have exists_ad_nilpotent_eigenvector_of_row_pairings : complex_period_condition.projective_reduction_1 (P : ℕ) (1, 0) = OnePoint.infty := by
    simp [complex_period_condition.projective_reduction_1]
  have hn3 : IsSaturated_1.projective_residue_finset (P : ℕ) = {((-1 : ZMod P) : OnePoint (ZMod P)), ((-2 : ZMod P) : OnePoint (ZMod P)),
      OnePoint.infty} := by
    unfold IsSaturated_1.projective_residue_finset
    simp [marked_geometric_fiber.exists_multiple_of_eigenvalue_mem]
  have h_loc_8439 : marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (P : ℕ) (some 0) = ((0 : ZMod P) : OnePoint (ZMod P)) := by
    simp [marked_geometric_fiber.exists_multiple_of_eigenvalue_mem]
  have hch : ∀ j u : Fin 3, marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) j)) =
      marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) u)) → j = u := by
    intro j u h
    simp only [marked_geometric_fiber.exists_multiple_of_eigenvalue_mem, OnePoint.some_eq_iff] at h
    have h' : (((![0, 1, 2] : Fin 3 → ℕ) j : ℕ) : ZMod P) = (((![0, 1, 2] : Fin 3 → ℕ) u : ℕ) : ZMod P) := by
      fin_cases j <;> fin_cases u <;> simpa using h
    have hlt : ∀ v : Fin 3, (![0, 1, 2] : Fin 3 → ℕ) v < (P : ℕ) := by
      intro v; fin_cases v <;> simp <;> omega
    have := nat_eq_of_zmod_eq (hlt j) (hlt u) h'
    fin_cases j <;> fin_cases u <;> simp_all
  have outside_exceptional_primes : ∀ u : Fin 3, complex_period_condition.extended_residue_parameter (w := w) (r := m) P n ![0, 1, 2] marked_fiber_triple ϖ (fun i => bounded_weighted_family_estimate (marked_fiber_triple i))
      (fun i => marked_fiber_weight_1 k (marked_fiber_triple i)) (fun _ _ => ball_weight_sequence g f) E
      (marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) u))) =
      (ϖ * bounded_weighted_family_estimate (marked_fiber_triple u)) • optional_residue_weight (w.sys P h7) n
        (complex_period_condition.sign_order_of_weights (r := m) (marked_fiber_weight_1 k (marked_fiber_triple u)) (fun _ : Unit × Fin (m + 1) => ball_weight_sequence g f) ()) Z
        (marked_fiber_triple u) := by
    intro u
    have hex : ∃ i, marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) i)) =
        marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) u)) := ⟨u, rfl⟩
    unfold complex_period_condition.extended_residue_parameter
    rw [dif_pos hex]
    have hcu := hch _ _ hex.choose_spec
    rw [hcu]
    unfold complex_period_condition.marked_fiber_observable
    rw [dif_pos h7, Finset.univ_unique, finset_sum_character_singleton]
  have h_loc_18475 : ∀ u : Fin 3, u ≠ 0 → ((ϖ * bounded_weighted_family_estimate (marked_fiber_triple u)) •
      complex_period_condition.sign_order_of_weights (r := m) (marked_fiber_weight_1 k (marked_fiber_triple u)) (fun _ : Unit × Fin (m + 1) => ball_weight_sequence g f) () : SignOrderData m) =
      ϖ • IsSaturated_1.sign_order_data_of_coefficients (m := m) (fun i => 3 * (m - i)) (ball_scale_bound_1 g f) := by
    intro u hu
    have hcu : bounded_weighted_family_estimate (marked_fiber_triple u) = 3 ∧ marked_fiber_weight_1 k (marked_fiber_triple u) = 0 := by
      fin_cases u
      · exact absurd rfl hu
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
    rw [hcu.1, hcu.2]
    funext i j μ
    simp only [complex_period_condition.sign_order_of_weights, Pi.smul_apply, smul_eq_mul, IsSaturated_1.sign_order_data_of_coefficients, nsmul_eq_mul, Pi.mul_apply,
      Pi.natCast_apply, ball_scale_residual_eq_weight, add_zero]
    push_cast
    try simp only [ball_scale_residual_eq_weight]
    ring
  have h_loc_5537 : ((ϖ * bounded_weighted_family_estimate (marked_fiber_triple 0)) •
      complex_period_condition.sign_order_of_weights (r := m) (marked_fiber_weight_1 k (marked_fiber_triple 0)) (fun _ : Unit × Fin (m + 1) => ball_weight_sequence g f) () : SignOrderData m) =
      ϖ • IsSaturated_1.sign_order_data_of_coefficients (m := m) (fun i => 4 * (m - i + k)) (ball_scale_bound_1 g f) := by
    have hcu : bounded_weighted_family_estimate (marked_fiber_triple 0) = 4 ∧ marked_fiber_weight_1 k (marked_fiber_triple 0) = k := ⟨rfl, rfl⟩
    rw [hcu.1, hcu.2]
    funext i j μ
    simp only [complex_period_condition.sign_order_of_weights, Pi.smul_apply, smul_eq_mul, IsSaturated_1.sign_order_data_of_coefficients, nsmul_eq_mul, Pi.mul_apply,
      Pi.natCast_apply, ball_scale_residual_eq_weight]
    push_cast
    try simp only [ball_scale_residual_eq_weight]
    ring
  have hT : ∀ u : Fin 3, sign_order_condition_1 n
      (complex_period_condition.sign_order_of_weights (r := m) (marked_fiber_weight_1 k (marked_fiber_triple u)) (fun _ : Unit × Fin (m + 1) => ball_weight_sequence g f) ()) :=
    fun u i => family_bound_smul_of_le (nonnegative_ball_weight_sequence g pairing_neg_left) _
  have h_le_4147 : ((-1 : ZMod P) : OnePoint (ZMod P)) ≠ ((-2 : ZMod P) : OnePoint (ZMod P)) := by
    intro h
    have h' : (-1 : ZMod P) = -2 := OnePoint.coe_injective h
    have h'' : (1 : ZMod P) = 0 := by linear_combination h'
    exact one_ne_zero h''
  rw [h_loc_2541, exists_ad_nilpotent_eigenvector_of_row_pairings, complex_period_condition.projective_value_comparison (P : ℕ) hP2 _ _ ?_ ?_ ?_, hn3, h_loc_8439]
  · rw [show ((2 : ZMod P) : OnePoint (ZMod P)) = marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) 2)) by
      simp [marked_geometric_fiber.exists_multiple_of_eigenvalue_mem], outside_exceptional_primes 2, ← optional_residue_weight_smul (w.sys P h7) (hT 2) _ int_109, h_loc_18475 2 (by decide)]
    unfold IsSaturated_1.theta_triple_profile
    simp [marked_geometric_fiber.exists_multiple_of_eigenvalue_mem, h_le_4147]
    rfl
  · rw [show ((1 : ZMod P) : OnePoint (ZMod P)) = marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) 1)) by
      simp [marked_geometric_fiber.exists_multiple_of_eigenvalue_mem], outside_exceptional_primes 1, ← optional_residue_weight_smul (w.sys P h7) (hT 1) _ int_109, h_loc_18475 1 (by decide)]
    unfold IsSaturated_1.theta_triple_profile
    simp [marked_geometric_fiber.exists_multiple_of_eigenvalue_mem]
    rfl
  · rw [show ((0 : ZMod P) : OnePoint (ZMod P)) = marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) 0)) by
      simp [marked_geometric_fiber.exists_multiple_of_eigenvalue_mem], outside_exceptional_primes 0, ← optional_residue_weight_smul (w.sys P h7) (hT 0) _ int_109, h_loc_5537]
    unfold IsSaturated_1.theta_triple_profile
    simp [marked_geometric_fiber.exists_multiple_of_eigenvalue_mem]
    rfl

end ExtendedRiemannHypothesis_1.Full_1.LocalPlaceEstimates
