module
public import P.BilinearOperationBound_M26065
public import P.InvariantPairEstimate_M07945
public import P.MatrixFactorZero_M50049

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.Full_1.LocalPlaceEstimates
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.Full_1

variable {w : com_125.FlatUltrafilterModel}

section h_arg_6720

private theorem index_eq_of_shared_scale {g : FiniteSetWithZeroAndFinset} {i j : ℕ} {μ : ℝ} (hi : μ ∈ g.tendsto_centered_value_log i) (hj : μ ∈ g.tendsto_centered_value_log j) : i = j := by
  have key : ∀ {a b : ℕ}, a < b → μ ∈ g.tendsto_centered_value_log a → μ ∈ g.tendsto_centered_value_log b → False := by
    intro a b hab ha hb
    unfold FiniteSetWithZeroAndFinset.tendsto_centered_value_log at ha hb
    have hab' : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
    have h1 : Real.exp (((a : ℝ) + 1) * g.η) ≤ Real.exp ((b : ℝ) * g.η) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hab' g.inv_sq_pos.le)
    have h2 := mul_le_mul_of_nonneg_left h1 g.beta_condition.le
    linarith [ha.2, hb.1]
  rcases lt_trichotomy i j with h | h | h
  · exact (key h hi hj).elim
  · exact h
  · exact (key h hj hi).elim

open Classical in
private theorem weighted_column_eq (g : FiniteSetWithZeroAndFinset) (f : ℕ → ℕ) {r : ℕ} (hr : 1 ≤ r) (l : Fin (r + 1)) (j : ℕ) (μ : ℝ) :
    (10 * r : ℝ≥0) * finite_ball_weight_2 g f r l j μ = IsSaturated_1.WeightedColumnData r (ball_scale_bound_1 g f) l j μ := by
  have hlo_156 : (10 * r : ℝ≥0) ≠ 0 := by
    have : (1 : ℝ≥0) ≤ r := by exact_mod_cast hr
    positivity
  unfold finite_ball_weight_2 IsSaturated_1.WeightedColumnData ball_scale_bound_1
  by_cases hμ : ∃ i ∈ Finset.range g.K, μ ∈ g.tendsto_centered_value_log i
  · obtain ⟨i₀, hi₀, hμ₀⟩ := hμ
    have hoff : ∀ i ∈ Finset.range g.K, i ≠ i₀ → μ ∉ g.tendsto_centered_value_log i := fun i _ eva_108 h_loc_12518 =>
      eva_108 (index_eq_of_shared_scale h_loc_12518 hμ₀)
    rw [Finset.sum_eq_single i₀ (fun i hi eva_108 => by
      split_ifs
      · rw [Set.indicator_of_notMem (hoff i hi eva_108), _root_.smul_zero]
      · rfl) (fun h => absurd hi₀ h)]
    rw [Finset.sum_eq_single i₀ (fun i hi eva_108 => by rw [if_neg (hoff i hi eva_108)]) (fun h => absurd hi₀ h)]
    rw [if_pos hμ₀]
    split_ifs with hj
    · rw [Set.indicator_of_mem hμ₀, Pi.one_apply, smul_eq_mul, mul_one, mul_div_cancel₀ _ hlo_156]
    · exact mul_zero _
  · push_neg at hμ
    have h0 : ∀ i ∈ Finset.range g.K, (if μ ∈ g.tendsto_centered_value_log i then f i else 0) = 0 := fun i hi => by
      rw [if_neg (hμ i hi)]
    rw [Finset.sum_eq_zero h0, Finset.sum_eq_zero (fun i hi => by
      split_ifs
      · rw [Set.indicator_of_notMem (hμ i hi), _root_.smul_zero]
      · rfl)]
    simp

open Classical in
private theorem ball_weight_column_data (g : FiniteSetWithZeroAndFinset) (f : ℕ → ℕ) {r n : ℕ} (pairing_neg_left : ∀ i, f i ≤ n) (l : Fin (r + 1)) :
    nonnegative_function_family_bound n (IsSaturated_1.WeightedColumnData r (ball_scale_bound_1 g f) l) := by
  have hmeas : Measurable (ball_scale_bound_1 g f) := by
    unfold ball_scale_bound_1
    refine Finset.measurable_sum _ fun i _ => ?_
    exact Measurable.ite (by unfold FiniteSetWithZeroAndFinset.tendsto_centered_value_log; exact measurableSet_Ioc) measurable_const measurable_const
  have hle : ∀ μ, ball_scale_bound_1 g f μ ≤ n := by
    intro μ
    unfold ball_scale_bound_1
    by_cases hμ : ∃ i ∈ Finset.range g.K, μ ∈ g.tendsto_centered_value_log i
    · obtain ⟨i₀, hi₀, hμ₀⟩ := hμ
      rw [Finset.sum_eq_single i₀ (fun i _ eva_108 => by
        rw [if_neg (fun h_loc_12518 => eva_108 (index_eq_of_shared_scale h_loc_12518 hμ₀))]) (fun h => absurd hi₀ h), if_pos hμ₀]
      exact pairing_neg_left i₀
    · push_neg at hμ
      rw [Finset.sum_eq_zero fun i hi => by rw [if_neg (hμ i hi)]]
      exact Nat.zero_le _
  refine ⟨fun j => ?_, ⟨(6 * r : ℝ≥0), fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold IsSaturated_1.WeightedColumnData
    exact (measurable_from_nat (f := fun d : ℕ => if j < d then
      (((5 * r + (r - ((l : ℕ) + j)) - ((l : ℕ) + j + 1 - d) : ℕ) : ℝ≥0)) else 0)).comp hmeas
  · unfold IsSaturated_1.WeightedColumnData
    split_ifs
    · have : (5 * r + (r - ((l : ℕ) + j)) - ((l : ℕ) + j + 1 - ball_scale_bound_1 g f μ) : ℕ) ≤ 6 * r := by omega
      exact_mod_cast this
    · exact zero_le'
  · unfold IsSaturated_1.WeightedColumnData
    split_ifs with h1 h2
    · have : (5 * r + (r - ((l : ℕ) + (j + 1))) - ((l : ℕ) + (j + 1) + 1 - ball_scale_bound_1 g f μ) : ℕ) ≤
          5 * r + (r - ((l : ℕ) + j)) - ((l : ℕ) + j + 1 - ball_scale_bound_1 g f μ) := by omega
      exact_mod_cast this
    · exact absurd (by omega) h2
    · exact zero_le'
    · exact le_rfl
  · funext μ
    unfold IsSaturated_1.WeightedColumnData
    rw [if_neg (by have := hle μ; omega)]
    rfl

private theorem finite_ball_weight_nonnegative (g : FiniteSetWithZeroAndFinset) (f : ℕ → ℕ) {r n : ℕ} (hr : 1 ≤ r) (pairing_neg_left : ∀ i, f i ≤ n)
    (l : Fin (r + 1)) : nonnegative_function_family_bound n (finite_ball_weight_2 g f r l) := by
  have hlo_156 : (10 * r : ℝ≥0) ≠ 0 := by
    have : (1 : ℝ≥0) ≤ r := by exact_mod_cast hr
    positivity
  have heq : finite_ball_weight_2 g f r l = fun j μ => (10 * r : ℝ≥0)⁻¹ * IsSaturated_1.WeightedColumnData r (ball_scale_bound_1 g f) l j μ := by
    funext j μ
    rw [← weighted_column_eq g f hr l j μ, ← mul_assoc, inv_mul_cancel₀ hlo_156, one_mul]
  obtain ⟨h1, ⟨B, hB⟩, h3, h4⟩ := ball_weight_column_data g f pairing_neg_left l
  rw [heq]
  refine ⟨fun j => (h1 j).const_mul _, ⟨(10 * r : ℝ≥0)⁻¹ * B, fun j μ => mul_le_mul_of_nonneg_left (hB j μ) zero_le'⟩,
    fun j μ => mul_le_mul_of_nonneg_left (h3 j μ) zero_le', fun j hj => ?_⟩
  funext μ
  show (10 * r : ℝ≥0)⁻¹ * IsSaturated_1.WeightedColumnData r (ball_scale_bound_1 g f) l j μ = 0
  rw [h4 j hj]
  simp

end h_arg_6720

theorem marked_fiber_smul_bound (g : FiniteSetWithZeroAndFinset) (f : ℕ → ℕ) {r n : ℕ} (hr : 1 ≤ r) (pairing_neg_left : ∀ i, f i ≤ n) (P : Nat.Primes)
    {E : characteristic_locus → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n)} (hE : siegel_uniformization_1 E) :
    (10 * r : ℝ≥0) • complex_period_condition.marked_fiber_observable (w := w) P n (fun _ : Unit => fun l : Fin (r + 1) => finite_ball_weight_2 g f r l) E (some 0) =
      residue_field_value (w := w) n (IsSaturated_1.WeightedColumnData r (ball_scale_bound_1 g f)) P E := by
  unfold complex_period_condition.marked_fiber_observable residue_field_value
  split_ifs with h7
  · have height_bound_scaled_monomial : ∀ u : Unit → (w.core P).W'.M.F, prime_power_fiber_scaling_finset_sum Finset.univ u = u () := by
      intro u
      unfold prime_power_fiber_scaling_finset_sum
      rw [Finset.univ_unique, Finset.toList_singleton]
      simp [MetricCone.box_zero_eq_top]
    rw [height_bound_scaled_monomial]
    show (10 * r : ℝ≥0) • theta_signed_value (w.sys P h7) n (fun l : Fin (r + 1) => finite_ball_weight_2 g f r l)
      (fun o l => E o ((), l)) 0 = _
    unfold theta_signed_value
    have h_loc_8952 : (fun ω => exists_unique_power_series_lift (((0 : ℤ) : ZMod ((P : ℕ) ^ n))) (fun l : Fin (r + 1) => E ω ((), l))) =
        fun ω l => E ω ((), l) := by
      funext ω
      rw [Int.cast_zero]
      unfold exists_unique_power_series_lift
      rw [ExtendedRiemannHypothesis_1.PrimeMeasureTheory.matrix_factor_zero, Matrix.one_mulVec]
    rw [h_loc_8952]
    let e : (Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) ≃ (Fin (r + 1) → ZMod ((P : ℕ) ^ n)) :=
      { toFun := fun z l => z ((), l), invFun := fun z x => z x.2,
        left_inv := fun z => funext fun x => by cases x; rfl, right_inv := fun z => rfl }
    have hF : siegel_uniformization_1 fun ω l => E ω ((), l) := FiniteMeasureModels.siegel_uniformization_comp_equiv hE e
    rw [← com_125.Cone.weighted_span_nnreal_smul (S := w.sys P h7) (hA := fun l => finite_ball_weight_nonnegative g f hr pairing_neg_left l) (t := (10 * r : ℝ≥0)) (hF := hF)]
    congr 1
    funext l j μ
    exact weighted_column_eq g f hr l j μ
  · simp

end ExtendedRiemannHypothesis_1.Full_1.LocalPlaceEstimates
