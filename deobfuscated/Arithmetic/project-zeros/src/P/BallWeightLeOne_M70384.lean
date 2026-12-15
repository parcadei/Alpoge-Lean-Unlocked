module
public import P.BilinearOperationBound_M26065
public import P.InvariantPairEstimate_M07945
public import P.BallScaleLe_M13136
public import P.LocalExponentSumSubCorrection_M52190
public import P.BallScaleIndependenceEq_M73284
public import P.SignOrderOfMeasurableDepth_M69373
public import P.MatrixFactorZero_M50049
public import P.UniformizationRowSum_M01645

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.Full_1.PrimeDensity_9
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.Full_1

variable {w : com_125.FlatUltrafilterModel}

open Classical in
theorem nonnegative_coordinate_complexity {r m k n : ℕ} {d : ℝ → ℕ} (hdm : Measurable d) (hdn : ∀ μ, d μ ≤ n) (i : Fin (m + 1)) :
    nonnegative_function_family_bound n (IsSaturated_1.CoordinateComplexityBounds r m k d i) := by
  refine ⟨fun j => ?_, ⟨((5 * r + m : ℕ) : ℝ≥0), fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold IsSaturated_1.CoordinateComplexityBounds
    exact (measurable_from_nat (f := fun e : ℕ => if (i : ℕ) + j < e then
      ((5 * r - k + (m - i - j) : ℕ) : ℝ≥0) else 0)).comp hdm
  · unfold IsSaturated_1.CoordinateComplexityBounds
    split_ifs
    · exact_mod_cast (by omega : 5 * r - k + (m - (i : ℕ) - j) ≤ 5 * r + m)
    · exact zero_le'
  · unfold IsSaturated_1.CoordinateComplexityBounds
    split_ifs with h1 h2
    · exact_mod_cast (by omega : 5 * r - k + (m - (i : ℕ) - (j + 1)) ≤ 5 * r - k + (m - (i : ℕ) - j))
    · exact absurd (by omega) h2
    · exact zero_le'
    · exact le_rfl
  · funext μ
    unfold IsSaturated_1.CoordinateComplexityBounds
    rw [if_neg (by have := hdn μ; omega)]
    rfl

theorem sign_order_of_measurable_depth {r m k n : ℕ} {d : ℝ → ℕ} (hdm : Measurable d) (hdn : ∀ μ, d μ ≤ n) :
    sign_order_condition_1 n (IsSaturated_1.CoordinateComplexityBounds r m k d) := fun i => nonnegative_coordinate_complexity hdm hdn i

theorem nonnegative_family_bound_div {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (c : ℝ≥0) :
    nonnegative_function_family_bound n (fun j μ => a j μ / c) := by
  obtain ⟨h1, ⟨B, hB⟩, h3, h4⟩ := ha
  refine ⟨fun j => ?_, ⟨B / c, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · simp only [div_eq_mul_inv]
    exact (h1 j).mul_const _
  · simp only [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hB j μ) zero_le'
  · simp only [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (h3 j μ) zero_le'
  · funext μ
    simp [h4 j hj]

theorem saturated_coordinate_complexity {r n : ℕ} (k : ℕ) (g : FiniteSetWithZeroAndFinset) {f : ℕ → ℕ} (pairing_neg_left : ∀ i, f i ≤ n) :
    sign_order_condition_1 n (IsSaturated_1.finite_relation_data_of_height_bound r k (IsSaturated_1.CoordinateComplexityBounds r (r - k) k (ball_scale_bound_1 g f))) :=
  IsSaturated_1.sign_order_condition_restrict (sign_order_of_measurable_depth (PrimeGrowthEstimates.measurable_ball_scale g f) (PrimeGrowthEstimates.ball_scale_le g pairing_neg_left))

def finite_ball_weights (r k : ℕ) (g : FiniteSetWithZeroAndFinset) (f : ℕ → ℕ) : Unit × Fin (r + 1) → ℕ → ℝ → ℝ≥0 :=
  fun α j μ => IsSaturated_1.finite_relation_data_of_height_bound r k (IsSaturated_1.CoordinateComplexityBounds r (r - k) k (ball_scale_bound_1 g f)) α.2 j μ / (10 * r : ℝ≥0)

theorem indexed_ball_family_bound {r n : ℕ} (k : ℕ) (g : FiniteSetWithZeroAndFinset) {f : ℕ → ℕ} (pairing_neg_left : ∀ i, f i ≤ n) (α : Unit × Fin (r + 1)) :
    nonnegative_function_family_bound n (finite_ball_weights r k g f α) := by
  exact nonnegative_family_bound_div (saturated_coordinate_complexity k g pairing_neg_left α.2) (10 * r : ℝ≥0)

theorem indexed_ball_weight_le_one {r k : ℕ} (hr : 1 ≤ r) (hk : k ≤ r) (g : FiniteSetWithZeroAndFinset) (f : ℕ → ℕ) (α : Unit × Fin (r + 1)) (j : ℕ)
    (μ : ℝ) : finite_ball_weights r k g f α j μ ≤ 1 := by
  have hlo_156 : (0 : ℝ≥0) < 10 * r := by
    have : (1 : ℝ≥0) ≤ r := by exact_mod_cast hr
    positivity
  have h_loc_6280 : ∀ i j μ, IsSaturated_1.CoordinateComplexityBounds r (r - k) k (ball_scale_bound_1 g f) i j μ ≤ ((6 * r : ℕ) : ℝ≥0) := by
    intro i j μ
    unfold IsSaturated_1.CoordinateComplexityBounds
    split_ifs
    · exact_mod_cast (by omega : 5 * r - k + (r - k - (i : ℕ) - j) ≤ 6 * r)
    · exact zero_le'
  have mat_106 : IsSaturated_1.finite_relation_data_of_height_bound r k (IsSaturated_1.CoordinateComplexityBounds r (r - k) k (ball_scale_bound_1 g f)) α.2 j μ ≤ ((6 * r : ℕ) : ℝ≥0) := by
    unfold IsSaturated_1.finite_relation_data_of_height_bound
    split_ifs
    · exact h_loc_6280 _ _ _
    · exact zero_le'
  unfold finite_ball_weights
  rw [div_le_one hlo_156]
  exact mat_106.trans (by exact_mod_cast (by omega : 6 * r ≤ 10 * r))

theorem is_ball_bound_coordinate (r k : ℕ) (g : FiniteSetWithZeroAndFinset) (f : ℕ → ℕ) (α : Unit × Fin (r + 1)) : g.is_ball_bound (finite_ball_weights r k g f α) := by
  constructor
  · intro m i hi μ hμ μ' hμ'
    unfold finite_ball_weights IsSaturated_1.finite_relation_data_of_height_bound IsSaturated_1.CoordinateComplexityBounds
    rw [ExtendedRiemannHypothesis_1.PrimeDistribution_2.ball_scale_on_cell g f hi hμ, ExtendedRiemannHypothesis_1.PrimeDistribution_2.ball_scale_on_cell g f hi hμ']
  · intro m μ hμ
    unfold finite_ball_weights IsSaturated_1.finite_relation_data_of_height_bound IsSaturated_1.CoordinateComplexityBounds
    rw [ExtendedRiemannHypothesis_1.PrimeDistribution_2.ball_scale_eq_zero_off_grid g f hμ]
    simp

theorem smul_marked_fiber_observable {r k n : ℕ} (hr : 1 ≤ r) (hk : k ≤ r) (g : FiniteSetWithZeroAndFinset) {f : ℕ → ℕ} (pairing_neg_left : ∀ i, f i ≤ n)
    (P : Nat.Primes) {E : characteristic_locus → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n)} (hE : siegel_uniformization_1 E) :
    (10 * r : ℝ≥0) • complex_period_condition.marked_fiber_observable (w := w) P n (fun φ l => finite_ball_weights r k g f (φ, l)) E (some 0) =
      residue_field_value (w := w) n (IsSaturated_1.finite_relation_data_of_height_bound r k (IsSaturated_1.CoordinateComplexityBounds r (r - k) k (ball_scale_bound_1 g f))) P E := by
  have hlo_156 : (10 * r : ℝ≥0) ≠ 0 := by
    have : (1 : ℝ≥0) ≤ r := by exact_mod_cast hr
    positivity
  unfold complex_period_condition.marked_fiber_observable residue_field_value
  split_ifs with h7
  · have height_bound_scaled_monomial : ∀ u : Unit → (w.core P).W'.M.F, prime_power_fiber_scaling_finset_sum Finset.univ u = u () := by
      intro u
      unfold prime_power_fiber_scaling_finset_sum
      rw [Finset.univ_unique, Finset.toList_singleton]
      simp [MetricCone.box_zero_eq_top]
    rw [height_bound_scaled_monomial]
    show (10 * r : ℝ≥0) • theta_signed_value (w.sys P h7) n (fun l : Fin (r + 1) => finite_ball_weights r k g f ((), l))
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
    rw [← com_125.Cone.weighted_span_nnreal_smul (S := w.sys P h7) (hA := fun l => indexed_ball_family_bound k g pairing_neg_left ((), l))
      (t := (10 * r : ℝ≥0)) (hF := hF)]
    congr 1
    funext l j μ
    show (10 * r : ℝ≥0) * finite_ball_weights r k g f ((), l) j μ = _
    unfold finite_ball_weights
    exact mul_div_cancel₀ _ hlo_156
  · simp

theorem prime_residue_family_equiv {r k n : ℕ} (g : FiniteSetWithZeroAndFinset) {f : ℕ → ℕ} (pairing_neg_left : ∀ i, f i ≤ n) (P : Nat.Primes) :
    Eqv (residue_field_value (w := w) n (IsSaturated_1.finite_relation_data_of_height_bound r k (IsSaturated_1.CoordinateComplexityBounds r (r - k) k (ball_scale_bound_1 g f))) P) := by
  intro γ E hE
  by_cases h : 7 ≤ (P : ℕ)
  · simp only [residue_field_value, dif_pos h]
    exact (com_125.Cone.equivariant_of_nonnegative_bounds (w.sys P h) (saturated_coordinate_complexity k g pairing_neg_left)).eqv γ _ (PrimeGrowthEstimates.uniformization_unit_prod hE)
  · simp only [residue_field_value, dif_neg h]
    first
    | exact pri_109 γ
    | simp

theorem ball_weight_sequence_bound_1 (g : FiniteSetWithZeroAndFinset) {f : ℕ → ℕ} {n : ℕ} (pairing_neg_left : ∀ i, f i ≤ n) : nonnegative_function_family_bound n (ball_weight_sequence g f) := by
  exact ExtendedRiemannHypothesis_1.PrimeDistribution_2.ball_weight_sequence_bound g f pairing_neg_left

theorem ball_weight_le_one (g : FiniteSetWithZeroAndFinset) (f : ℕ → ℕ) (j : ℕ) (μ : ℝ) : ball_weight_sequence g f j μ ≤ 1 := by
  rw [ExtendedRiemannHypothesis_1.PrimeDistribution_2.ball_scale_independence_eq]
  unfold IsSaturated_1.algebraic_independent_of_adjoin_eq_top
  split_ifs <;> simp

end ExtendedRiemannHypothesis_1.Full_1.PrimeDensity_9
