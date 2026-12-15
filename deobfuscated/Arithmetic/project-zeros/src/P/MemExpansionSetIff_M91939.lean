module

public import P.NonnegativeBoundProfile_M19487
public import P.MeasurableSetBoundedAdjointIndices_M34132

@[expose] public section

open MeasureTheory Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.PrimePolynomialMeasure

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.DiscreteScaleBounds

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def mem_expansion_set_iff (a : ℝ≥0) (U : Set ℝ) (e' : ℕ) (μ : ℝ) : ℝ≥0 := U.indicator (fun μ => (min (a : ℝ) (e' * μ)).toNNReal) μ

def sign_order_of_weights_3 (r : ℕ) (a : ℝ≥0) (U : Set ℝ) (e' : ℕ) (b : ℕ → ℝ → ℝ≥0) : SignOrderData r := fun i j μ =>
  ((r - (i : ℕ) : ℕ) : ℝ≥0) * mem_expansion_set_iff a U e' μ * b j μ

def sign_order_of_bounds_1 (r : ℕ) (a : ℝ≥0) (U : Set ℝ) (e' : ℕ) (b c : ℕ → ℝ → ℝ≥0) : SignOrderData r := fun i j μ =>
  ((r - (i : ℕ) : ℕ) : ℝ≥0) * (a - mem_expansion_set_iff a U e' μ) * b j μ + a * c j μ

end ExtendedRiemannHypothesis_1.PrimePolynomialMeasure

namespace ExtendedRiemannHypothesis_1.PrimePolynomialMeasure.PolynomialLoci

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.DiscreteScaleBounds ExtendedRiemannHypothesis_1.PrimePolynomialMeasure

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem expansion_weight_le_1 (a : ℝ≥0) (U : Set ℝ) (e' : ℕ) (μ : ℝ) : mem_expansion_set_iff a U e' μ ≤ a := by
  classical
  unfold mem_expansion_set_iff
  by_cases hμ : μ ∈ U
  · simp only [Set.indicator_apply, if_pos hμ]
    exact Real.toNNReal_le_iff_le_coe.2 (min_le_left _ _)
  · simp [Set.indicator_apply, hμ]

theorem expansion_weight_le (a : ℝ≥0) (U : Set ℝ) (e' : ℕ) (μ : ℝ) : mem_expansion_set_iff a U e' μ ≤ ((e' : ℝ) * μ).toNNReal := by
  classical
  unfold mem_expansion_set_iff
  by_cases hμ : μ ∈ U
  · simp only [Set.indicator_apply, if_pos hμ]
    exact Real.toNNReal_le_toNNReal (min_le_right _ _)
  · simp [Set.indicator_apply, hμ]

theorem measurable_expansion_weight (a : ℝ≥0) {U : Set ℝ} (hU : MeasurableSet U) (e' : ℕ) : Measurable (mem_expansion_set_iff a U e') := by
  unfold mem_expansion_set_iff
  exact (Measurable.real_toNNReal (measurable_const.min (measurable_const.mul measurable_id))).indicator hU

theorem sign_order_of_weights_2 (L : Non_100 p n) {U : Set ℝ} (hU : MeasurableSet U) (r e' : ℕ) :
    sign_order_condition_1 n (sign_order_of_weights_3 r L.a U e' L.b) := by
  intro i
  refine ⟨fun j => ?_, ⟨(r : ℝ≥0) * L.a, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · exact (measurable_const.mul (measurable_expansion_weight L.a hU e')).mul (L.nonnegative_family_bound_at_b.1 j)
  · simp only [sign_order_of_weights_3]
    calc ((r - (i : ℕ) : ℕ) : ℝ≥0) * mem_expansion_set_iff L.a U e' μ * L.b j μ ≤ (r : ℝ≥0) * L.a * 1 :=
          mul_le_mul' (mul_le_mul' (Nat.cast_le.2 (Nat.sub_le r i)) (expansion_weight_le_1 _ _ _ _)) (L.weight_le_one j μ)
      _ = (r : ℝ≥0) * L.a := mul_one _
  · simp only [sign_order_of_weights_3]
    exact mul_le_mul' le_rfl (L.nonnegative_family_bound_at_b.2.2.1 j μ)
  · funext μ
    simp [sign_order_of_weights_3, L.nonnegative_family_bound_at_b.2.2.2 j (L.generation_degree_le.trans hj)]

theorem sign_order_of_bounds_2 (L : Non_100 p n) {U : Set ℝ} (hU : MeasurableSet U) (r e' : ℕ) :
    sign_order_condition_1 n (sign_order_of_bounds_1 r L.a U e' L.b L.c) := by
  intro i
  obtain ⟨Int_101, hBc⟩ := L.nonnegative_family_bound_at_c.2.1
  refine ⟨fun j => ?_, ⟨(r : ℝ≥0) * L.a + L.a * Int_101, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · exact ((measurable_const.mul (measurable_const.sub (measurable_expansion_weight L.a hU e'))).mul
      (L.nonnegative_family_bound_at_b.1 j)).add (measurable_const.mul (L.nonnegative_family_bound_at_c.1 j))
  · simp only [sign_order_of_bounds_1]
    refine add_le_add ?_ (mul_le_mul' le_rfl (hBc j μ))
    calc ((r - (i : ℕ) : ℕ) : ℝ≥0) * (L.a - mem_expansion_set_iff L.a U e' μ) * L.b j μ ≤ (r : ℝ≥0) * L.a * 1 :=
          mul_le_mul' (mul_le_mul' (Nat.cast_le.2 (Nat.sub_le r i)) tsub_le_self) (L.weight_le_one j μ)
      _ = (r : ℝ≥0) * L.a := mul_one _
  · simp only [sign_order_of_bounds_1]
    exact add_le_add (mul_le_mul' le_rfl (L.nonnegative_family_bound_at_b.2.2.1 j μ)) (mul_le_mul' le_rfl (L.nonnegative_family_bound_at_c.2.2.1 j μ))
  · funext μ
    simp [sign_order_of_bounds_1, L.nonnegative_family_bound_at_b.2.2.2 j (L.generation_degree_le.trans hj), L.nonnegative_family_bound_at_c.2.2.2 j (L.generation_degree_le.trans hj)]

theorem pderiv_representation (r : ℕ) (i : Fin r) : ExtendedRiemannHypothesis_1.PrimeMeasureTheory.lie_representation_of_adjoint_generation r i.succ = ExtendedRiemannHypothesis_1.PrimeMeasureTheory.lie_representation_of_adjoint_generation r i.castSucc - 1 := by
  simp only [ExtendedRiemannHypothesis_1.PrimeMeasureTheory.lie_representation_of_adjoint_generation, Fin.val_succ, Fin.coe_castSucc]
  push_cast
  ring

end ExtendedRiemannHypothesis_1.PrimePolynomialMeasure.PolynomialLoci

namespace ExtendedRiemannHypothesis_1.PrimePolynomialMeasure

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.DiscreteScaleBounds

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem adjoint_denominator_bounds (L : Non_100 p n) {B : Set ℝ} (hB : profile_set_condition L B) {r : ℕ} (hrp : r < p) {e : ℕ} (he : Odd e)
    (e' : ℕ) :
    sign_order_condition_1 n (sign_order_of_weights_3 r L.a (bou_104 L.a B e) e' L.b) ∧ sign_order_condition_1 n (sign_order_of_bounds_1 r L.a (bou_104 L.a B e) e' L.b L.c) ∧
      denominator_growth_condition p (sign_order_of_weights_3 r L.a (bou_104 L.a B e) e' L.b) ∧ denominator_growth_condition p (sign_order_of_bounds_1 r L.a (bou_104 L.a B e) e' L.b L.c) ∧
      (sign_order_of_weights_3 r L.a (bou_104 L.a B e) e' L.b + sign_order_of_bounds_1 r L.a (bou_104 L.a B e) e' L.b L.c = L.a • sign_order_of_bounds r L.b L.c) ∧
      (e' = 0 → sign_order_of_weights_3 r L.a (bou_104 L.a B e) e' L.b = 0) ∧
      (∀ (i : Fin r) (j : ℕ), ∀ μ ∈ Ari_102.Pri_101.ima_100 p,
        sign_order_of_weights_3 r L.a (bou_104 L.a B e) e' L.b i.castSucc j μ ≤
          sign_order_of_weights_3 r L.a (bou_104 L.a B e) e' L.b i.succ j μ + ((e' : ℝ) * μ).toNNReal) ∧
      prime_sign_condition p (sign_order_data_of_real_set r L.a L.c L.Gen_100 B e) := by
  classical
  have hU : MeasurableSet (bou_104 L.a B e) := ResidueCones.measurable_set_bounded_adjoint_indices _ hB.1 e
  refine ⟨PolynomialLoci.sign_order_of_weights_2 L hU r e', PolynomialLoci.sign_order_of_bounds_2 L hU r e', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j μ _
    simp only [sign_order_of_weights_3]
    refine mul_le_mul' (mul_le_mul' (Nat.cast_le.2 (Nat.sub_le_sub_left ?_ r)) le_rfl) le_rfl
    simp [Fin.val_succ]
  · intro i j μ _
    simp only [sign_order_of_bounds_1]
    refine add_le_add (mul_le_mul' (mul_le_mul' (Nat.cast_le.2 (Nat.sub_le_sub_left ?_ r)) le_rfl) le_rfl) le_rfl
    simp [Fin.val_succ]
  · funext i j μ
    have h := add_tsub_cancel_of_le (PolynomialLoci.expansion_weight_le_1 L.a (bou_104 L.a B e) e' μ)
    simp only [sign_order_of_weights_3, sign_order_of_bounds_1, sign_order_of_bounds, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc _ = ((r - (i : ℕ) : ℕ) : ℝ≥0) * (mem_expansion_set_iff L.a (bou_104 L.a B e) e' μ + (L.a - mem_expansion_set_iff L.a (bou_104 L.a B e) e' μ)) *
          L.b j μ + L.a * L.c j μ := by ring
      _ = _ := by rw [h]; ring
  · rintro rfl
    funext i j μ
    simp [sign_order_of_weights_3, mem_expansion_set_iff, Set.indicator_apply, min_eq_right L.a.coe_nonneg]
  · intro i j μ _
    simp only [sign_order_of_weights_3]
    have hi : r - (i.castSucc : ℕ) = r - (i.succ : ℕ) + 1 := by
      have := i.isLt
      simp only [Fin.val_succ, Fin.coe_castSucc]
      omega
    rw [hi, Nat.cast_add, Nat.cast_one, add_mul, add_mul, one_mul, add_le_add_iff_left]
    calc mem_expansion_set_iff L.a (bou_104 L.a B e) e' μ * L.b j μ ≤ mem_expansion_set_iff L.a (bou_104 L.a B e) e' μ * 1 :=
          mul_le_mul' le_rfl (L.weight_le_one j μ)
      _ = mem_expansion_set_iff L.a (bou_104 L.a B e) e' μ := mul_one _
      _ ≤ _ := PolynomialLoci.expansion_weight_le _ _ _ _
  · refine ⟨fun i j μ _ => ?_, fun i j μ _ => ?_⟩
    · by_cases hμ : μ ∈ bou_104 (L.a : ℝ) B e
      · by_cases hj : j < L.Gen_100
        · simp only [sign_order_data_of_real_set, Set.indicator_apply, if_pos hμ, if_pos hj]
          refine Real.toNNReal_le_toNNReal (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (le_max_left _ _)))
          rw [PolynomialLoci.pderiv_representation]
          linarith
        · simp [sign_order_data_of_real_set, Set.indicator_apply, hμ, hj]
      · simp [sign_order_data_of_real_set, Set.indicator_apply, hμ]
    · by_cases hμ : μ ∈ bou_104 (L.a : ℝ) B e
      · by_cases hj1 : j + 1 < L.Gen_100
        · have hj : j < L.Gen_100 := by omega
          simp only [sign_order_data_of_real_set, Set.indicator_apply, if_pos hμ, if_pos hj, if_pos hj1]
          apply Real.toNNReal_le_toNNReal
          have hB' : μ ∈ B := hμ.1.1
          have hhi : μ ∉ real_parameter_region (L.a    : ℝ) := hμ.1.2
          have hb1 : L.b j μ = 1 :=      by rw [hB.2 j μ hhi, if_pos ⟨hj, hB'⟩]
          have h_loc_19363 := L.cost_add_tail_le j μ
          rw [hb1] at h_loc_19363
          have hc : (1 : ℝ) + (L.c (j    + 1) μ : ℝ) ≤ (L.c j μ : ℝ) := by exact_mod_cast h_loc_19363
          have hlt : μ < 0.76 * (L.a     : ℝ) := by
            simp only [real_parameter_region, Set.mem_setOf_eq, not_le] at hhi
            exact hhi
          have ha : (0 : ℝ) < L.a :=     L.a_pos
          have hg : growth_coordinate_locus (L.a : ℝ) e μ ≤ 3 * L.a := by
            refine max_le (by positivity) ?_
            have := abs_nonneg ((L.a     : ℝ) - e * μ)
            linarith
          rw [PolynomialLoci.pderiv_representation]
          nlinarith
        · simp [sign_order_data_of_real_set, Set.indicator_apply, hμ, hj1]
      · simp [sign_order_data_of_real_set, Set.indicator_apply, hμ]

end ExtendedRiemannHypothesis_1.PrimePolynomialMeasure
