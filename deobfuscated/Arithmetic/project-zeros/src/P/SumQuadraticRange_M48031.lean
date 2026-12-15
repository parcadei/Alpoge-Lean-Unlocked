module

public import P.EvalValuationSubringCompatibility_M82553
public import P.OneLtAndLtPrimeOfMem_M51629
public import P.InvariantPairPrimeApproximation_M04327

@[expose] public section

open MeasureTheory Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.PolynomialMoments

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.ring_lift_compatible ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.Filter.NormalizedActionData

theorem integral_real_line_measure_1 {p : ℕ} [Fact p.Prime] (hW : com_125.pri_102) {U : Set ℝ} (h_subset_43 : U ⊆ ima_100 p)
    {g : ℝ → ℝ} (hg : ∀ μ, μ ∉ U → g μ = 0) : ∫ μ, g μ ∂rea_101 p = ∫ μ in U, g μ / μ := by
  have hIoo : ∀ μ ∈ U, 1 < μ ∧ μ < p := fun μ hμ => com_125.Cone.one_lt_and_lt_prime_of_mem hW (h_subset_43 hμ)
  rw [com_125.integral_real_line_eq_mellin (fun μ hμ => hIoo μ (by by_contra h; exact hμ (hg μ h)))]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (fun μ hμ => show (0 : ℝ) < μ by linarith [(hIoo μ hμ).1]) (fun μ hμ => ?_)
  rw [hg μ hμ.2, zero_div]

theorem pairing_indicator_eq_integral {p : ℕ} [Fact p.Prime] (hW : com_125.pri_102) {U : Set ℝ} (hU : MeasurableSet U)
    (h_subset_43 : U ⊆ ima_100 p) (f : ℝ → ℝ≥0) :
    pri_101 p (com_125.mat_100 p f) (com_125.mat_100 p (U.indicator 1)) = ∫ μ in U, (f μ : ℝ) / μ := by
  unfold pri_101
  rw [integral_real_line_measure_1 hW h_subset_43 (g := fun μ => (com_125.mat_100 p f μ : ℝ) * com_125.mat_100 p (U.indicator 1) μ)
    (fun μ hμ => by simp [com_125.mat_100, hμ])]
  refine setIntegral_congr_fun hU (fun μ hμ => ?_)
  simp [com_125.mat_100, hμ, h_subset_43 hμ]

theorem pairing_eq_log_integral {p : ℕ} [Fact p.Prime] (hW : com_125.pri_102) {U : Set ℝ} (hU : MeasurableSet U)
    (h_subset_43 : U ⊆ ima_100 p) (f : ℝ → ℝ≥0) :
    pri_101 p (com_125.mat_100 p (U.indicator 1)) (com_125.mat_100 p f) = ∫ μ in U, (f μ : ℝ) / μ := by
  unfold pri_101
  rw [integral_real_line_measure_1 hW h_subset_43 (g := fun μ => (com_125.mat_100 p (U.indicator 1) μ : ℝ) * com_125.mat_100 p f μ)
    (fun μ hμ => by simp [com_125.mat_100, hμ])]
  refine setIntegral_congr_fun hU (fun μ hμ => ?_)
  simp [com_125.mat_100, hμ, h_subset_43 hμ]

theorem indicator_pairing_eq_log_integral {p : ℕ} [Fact p.Prime] (hW : com_125.pri_102) {U : Set ℝ} (hU : MeasurableSet U)
    (h_subset_43 : U ⊆ ima_100 p) : prime_profile_value p (com_125.mat_100 p (U.indicator 1)) = ∫ μ in U, 1 / μ := by
  unfold prime_profile_value
  rw [integral_real_line_measure_1 hW h_subset_43 (g := fun μ => (com_125.mat_100 p (U.indicator 1) μ : ℝ))
    (fun μ hμ => by simp [com_125.mat_100, hμ])]
  refine setIntegral_congr_fun hU (fun μ hμ => ?_)
  simp [com_125.mat_100, hμ, h_subset_43 hμ]

theorem sum_range_ite_lt {m n : ℕ} (h : m ≤ n) (c : ℝ) :
    ∑ j ∈ Finset.range n, (if j < m then c else 0) = m * c := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hf : (Finset.range n).filter (fun j => j < m) = Finset.range m := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hf, Finset.card_range]

theorem sum_quadratic_range_2 (r : ℕ) (a b c : ℝ) :
    ∑ i ∈ Finset.range (r + 1), (a + b * i + c * (i : ℝ) ^ 2) =
      a * (r + 1) + b * (r * (r + 1) / 2) + c * (r * (r + 1) * (2 * r + 1) / 6) := by
  induction r with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem sum_triangular_numbers (r : ℕ) : (rational_matrix_point_condition r : ℝ) = r * (r + 1) * (r + 2) / 6 := by
  have e1 : (r + 1) * r = (r + 1).choose 2 * 2 := by
    have := Nat.add_one_mul_choose_eq r 1
    rwa [Nat.choose_one_right] at this
  have e2 : (r + 2) * (r + 1).choose 2 = (r + 2).choose 3 * 3 := Nat.add_one_mul_choose_eq (r + 1) 2
  have h_loc_19995 : ((r : ℝ) + 1) * r = ((r + 1).choose 2 : ℝ) * 2 := by exact_mod_cast e1
  have h_loc_9570 : ((r : ℝ) + 2) * ((r + 1).choose 2 : ℝ) = ((r + 2).choose 3 : ℝ) * 3 := by exact_mod_cast e2
  have nor_101 : ((r + 1).choose 2 : ℝ) = ((r : ℝ) + 1) * r / 2 := by linarith
  rw [nor_101] at h_loc_9570
  unfold rational_matrix_point_condition
  linarith

theorem prime_projection_smul_bound {p : ℕ} [Fact p.Prime] (hW : com_125.pri_102) {U : Set ℝ} (hU : MeasurableSet U)
    (h_subset_43 : U ⊆ ima_100 p) {r n m k : ℕ} (hm : m ≤ r) (hmn : m ≤ n) (γ : ℝ → ℝ≥0) :
    com_125.Cone.sum_100 p n (k • com_125.Cone.pri_103 r γ) (com_125.bal_100 m U) =
      m * (k * ∫ μ in U, (γ μ : ℝ) / μ) := by
  unfold com_125.Cone.sum_100
  rw [← sum_range_ite_lt hmn]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases hj : j < m
  · have h_loc_17545 : j < r := lt_of_lt_of_le hj hm
    rw [if_pos hj]
    simp only [com_125.bal_100, if_pos hj, Pi.smul_apply, com_125.Cone.pri_103, if_pos h_loc_17545]
    rw [pairing_indicator_eq_integral hW hU h_subset_43, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
    simp [nsmul_eq_mul, mul_div_assoc]
  · rw [if_neg hj]
    simp [com_125.bal_100, if_neg hj, pri_101, com_125.mat_100]

theorem balanced_weight_mass {p : ℕ} [Fact p.Prime] (hW : com_125.pri_102) {U : Set ℝ} (hU : MeasurableSet U)
    (h_subset_43 : U ⊆ ima_100 p) {n m : ℕ} (hmn : m ≤ n) :
    com_125.Cone.paired_integrals_eq_diagonal p n (com_125.bal_100 m U) = m * ∫ μ in U, 1 / μ := by
  unfold com_125.Cone.paired_integrals_eq_diagonal
  rw [← sum_range_ite_lt hmn]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases hj : j < m
  · rw [if_pos hj]
    simp only [com_125.bal_100, if_pos hj]
    exact indicator_pairing_eq_log_integral hW hU h_subset_43
  · rw [if_neg hj]
    simp [com_125.bal_100, if_neg hj, prime_profile_value, com_125.mat_100]

theorem balanced_coordinate_pairing {p : ℕ} [Fact p.Prime] (hW : com_125.pri_102) {U : Set ℝ} (hU : MeasurableSet U)
    (h_subset_43 : U ⊆ ima_100 p) {n m : ℕ} (hmn : m ≤ n) :
    ∑ j ∈ Finset.range n, pri_101 p (com_125.mat_100 p (com_125.bal_100 m U j)) (com_125.mat_100 p fun μ => μ.toNNReal) =
      m * ∫ μ in U, μ / μ := by
  rw [← sum_range_ite_lt hmn]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases hj : j < m
  · rw [if_pos hj]
    simp only [com_125.bal_100, if_pos hj]
    rw [pairing_eq_log_integral hW hU h_subset_43]
    refine setIntegral_congr_fun hU (fun μ hμ => ?_)
    have hμ0 : (0 : ℝ) < μ := by linarith [(com_125.Cone.one_lt_and_lt_prime_of_mem hW (h_subset_43 hμ)).1]
    simp only [Real.coe_toNNReal _ hμ0.le]
  · rw [if_neg hj]
    simp [com_125.bal_100, if_neg hj, pri_101, com_125.mat_100]

theorem balanced_indices_mono {U : Set ℝ} {m m' j j' : ℕ} (h : j < m → j' < m') (μ : ℝ) :
    com_125.bal_100 m U j μ ≤ com_125.bal_100 m' U j' μ := by
  unfold com_125.bal_100
  by_cases h1 : j < m
  · rw [if_pos h1, if_pos (h h1)]
  · rw [if_neg h1]
    exact zero_le

theorem sign_order_distance_indicator (hW : com_125.pri_102) {p : ℕ} [Fact p.Prime] {r n : ℕ} (hrn : r ≤ n) {U : Set ℝ} (hU : MeasurableSet U)
    (h_subset_43 : U ⊆ ima_100 p) {γ : ℝ → ℝ≥0} (hγ : Measurable γ) :
    sign_order_distance p n (sign_order_data r r γ) (sign_order_of_set r U) =
        ((r : ℝ) * ((r : ℝ) * (r + 1) / 2) + rational_matrix_point_condition r) / 2 * ∫ μ in U, (γ μ : ℝ) / μ ∧
      sign_order_pairing p n (sign_order_data r r γ) (sign_order_of_set r U) =
        ((r : ℝ) * ((r : ℝ) * (r + 1) / 2) - rational_matrix_point_condition r) / 2 * ∫ μ in U, (γ μ : ℝ) / μ ∧
      sign_order_measure p n (sign_order_of_set r U) = (rational_matrix_point_condition r : ℝ) * ∫ μ in U, μ / μ ∧
      sign_weight p n (sign_order_of_set r U) = (r : ℝ) * (r + 1) / 2 * ∫ μ in U, 1 / μ ∧
      sign_order_condition_1 n (sign_order_of_set r U) ∧ prime_sign_condition p (sign_order_of_set r U) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold sign_order_distance
    have hi : ∀ i : Fin (r + 1), com_125.Cone.sum_100 p n (sign_order_data r r γ i) (sign_order_of_set r U i) =
        ((r - (i : ℕ) : ℕ) : ℝ) * (((r - (i : ℕ) : ℕ) : ℝ) * ∫ μ in U, (γ μ : ℝ) / μ) := fun i =>
      prime_projection_smul_bound hW hU h_subset_43 (Nat.sub_le _ _) (le_trans (Nat.sub_le _ _) hrn) γ
    rw [Finset.sum_congr rfl (fun i _ => hi i)]
    rw [Fin.sum_univ_eq_sum_range
      (fun i : ℕ => ((r - i : ℕ) : ℝ) * (((r - i : ℕ) : ℝ) * ∫ μ in U, (γ μ : ℝ) / μ)) (r + 1)]
    rw [Finset.sum_congr rfl (fun (i : ℕ) hi => show ((r - i : ℕ) : ℝ) * (((r - i : ℕ) : ℝ) * ∫ μ in U, (γ μ : ℝ) / μ) =
        ((r : ℝ) ^ 2 + (-2 * r) * i + 1 * (i : ℝ) ^ 2) * ∫ μ in U, (γ μ : ℝ) / μ by
      rw [Nat.cast_sub (by have := Finset.mem_range.mp hi; omega)]; ring)]
    rw [← Finset.sum_mul, sum_quadratic_range_2, sum_triangular_numbers]
    ring
  · unfold sign_order_pairing sign_order_distance
    have hi : ∀ i : Fin (r + 1), com_125.Cone.sum_100 p n (sign_order_data r r γ i) ((sign_order_of_set r U ∘ Fin.rev) i) =
        ((i : ℕ) : ℝ) * (((r - (i : ℕ) : ℕ) : ℝ) * ∫ μ in U, (γ μ : ℝ) / μ) := by
      intro i
      have hlt := i.isLt
      have h_loc_12697 : r - ((Fin.rev i : Fin (r + 1)) : ℕ) = i := by rw [Fin.val_rev]; omega
      rw [Function.comp_apply]
      unfold sign_order_of_set
      rw [h_loc_12697]
      exact prime_projection_smul_bound hW hU h_subset_43 (by omega) (by omega) γ
    rw [Finset.sum_congr rfl (fun i _ => hi i)]
    rw [Fin.sum_univ_eq_sum_range
      (fun i : ℕ => (i : ℝ) * (((r - i : ℕ) : ℝ) * ∫ μ in U, (γ μ : ℝ) / μ)) (r + 1)]
    rw [Finset.sum_congr rfl (fun (i : ℕ) hi => show (i : ℝ) * (((r - i : ℕ) : ℝ) * ∫ μ in U, (γ μ : ℝ) / μ) =
        (0 + (r : ℝ) * i + (-1) * (i : ℝ) ^ 2) * ∫ μ in U, (γ μ : ℝ) / μ by
      rw [Nat.cast_sub (by have := Finset.mem_range.mp hi; omega)]; ring)]
    rw [← Finset.sum_mul, sum_quadratic_range_2, sum_triangular_numbers]
    ring
  · unfold sign_order_measure
    have hi : ∀ i : Fin (r + 1), lie_representation_of_adjoint_generation r i * ∑ j ∈ Finset.range n,
        pri_101 p (com_125.mat_100 p (sign_order_of_set r U i j)) (com_125.mat_100 p fun μ => μ.toNNReal) =
        ((r : ℝ) / 2 - ((i : ℕ) : ℝ)) * (((r - (i : ℕ) : ℕ) : ℝ) * ∫ μ in U, μ / μ) := fun i =>
      congrArg (lie_representation_of_adjoint_generation r i * ·) (balanced_coordinate_pairing hW hU h_subset_43 (le_trans (Nat.sub_le _ _) hrn))
    rw [Finset.sum_congr rfl (fun i _ => hi i)]
    rw [Fin.sum_univ_eq_sum_range
      (fun i : ℕ => ((r : ℝ) / 2 - (i : ℝ)) * (((r - i : ℕ) : ℝ) * ∫ μ in U, μ / μ)) (r + 1)]
    rw [Finset.sum_congr rfl (fun (i : ℕ) hi => show ((r : ℝ) / 2 - (i : ℝ)) * (((r - i : ℕ) : ℝ) * ∫ μ in U, μ / μ) =
        ((r : ℝ) ^ 2 / 2 + (-3 * r / 2) * i + 1 * (i : ℝ) ^ 2) * ∫ μ in U, μ / μ by
      rw [Nat.cast_sub (by have := Finset.mem_range.mp hi; omega)]; ring)]
    rw [← Finset.sum_mul, sum_quadratic_range_2, sum_triangular_numbers]
    ring
  · unfold sign_weight
    have hi : ∀ i : Fin (r + 1), com_125.Cone.paired_integrals_eq_diagonal p n (sign_order_of_set r U i) =
        ((r - (i : ℕ) : ℕ) : ℝ) * ∫ μ in U, 1 / μ := fun i =>
      balanced_weight_mass hW hU h_subset_43 (le_trans (Nat.sub_le _ _) hrn)
    rw [Finset.sum_congr rfl (fun i _ => hi i)]
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => ((r - i : ℕ) : ℝ) * ∫ μ in U, 1 / μ) (r + 1)]
    rw [Finset.sum_congr rfl (fun (i : ℕ) hi => show ((r - i : ℕ) : ℝ) * ∫ μ in U, 1 / μ =
        ((r : ℝ) + (-1) * i + 0 * (i : ℝ) ^ 2) * ∫ μ in U, 1 / μ by
      rw [Nat.cast_sub (by have := Finset.mem_range.mp hi; omega)]; ring)]
    rw [← Finset.sum_mul, sum_quadratic_range_2]
    ring
  · exact fun i => family_bound_component (le_trans (Nat.sub_le _ _) hrn) hU
  · refine ⟨fun i j μ _ => ?_, fun i j μ _ => ?_⟩
    · exact balanced_indices_mono (fun h => by simp only [Fin.val_succ, Fin.coe_castSucc] at h ⊢; omega) μ
    · exact balanced_indices_mono (fun h => by simp only [Fin.val_succ, Fin.coe_castSucc] at h ⊢; omega) μ

end ExtendedRiemannHypothesis_1.Filter.PolynomialMoments
