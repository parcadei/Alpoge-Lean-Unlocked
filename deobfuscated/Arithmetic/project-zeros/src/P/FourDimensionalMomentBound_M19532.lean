module

public import P.SignOrderOfBounds_M93675

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.PrimeResidueWeight

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory

variable {p : ℕ}

private theorem representation_cast_succ {r : ℕ} (i : Fin r) : ExtendedRiemannHypothesis_1.PrimeMeasureTheory.lie_representation_of_adjoint_generation r i.castSucc = ExtendedRiemannHypothesis_1.PrimeMeasureTheory.lie_representation_of_adjoint_generation r i.succ + 1 := by
  simp only [ExtendedRiemannHypothesis_1.PrimeMeasureTheory.lie_representation_of_adjoint_generation]
  rw [show ((i.castSucc : Fin (r + 1)) : ℕ) = (i : ℕ) from rfl,
    show ((i.succ : Fin (r + 1)) : ℕ) = (i : ℕ) + 1 from rfl]
  push_cast
  ring

private theorem adjacent_weight_comparison {r : ℕ} {k : ℝ} (matrix_comparison_of_local_data : 0 ≤ k) (i : Fin r) :
    ((r : ℝ) / 2 + k * ExtendedRiemannHypothesis_1.PrimeMeasureTheory.lie_representation_of_adjoint_generation r i.succ).toNNReal ≤ ((r : ℝ) / 2 + k * ExtendedRiemannHypothesis_1.PrimeMeasureTheory.lie_representation_of_adjoint_generation r i.castSucc).toNNReal := by
  apply Real.toNNReal_le_toNNReal
  rw [representation_cast_succ]
  have : k * (ExtendedRiemannHypothesis_1.PrimeMeasureTheory.lie_representation_of_adjoint_generation r i.succ + 1) = k * ExtendedRiemannHypothesis_1.PrimeMeasureTheory.lie_representation_of_adjoint_generation r i.succ + k := by ring
  linarith

private theorem four_dimensional_moment_bound {r : ℕ} {k : ℝ} (val_151 : k ≤ 1) (i : Fin r) :
    ((r : ℝ) / 2 + k * ExtendedRiemannHypothesis_1.PrimeMeasureTheory.lie_representation_of_adjoint_generation r i.castSucc).toNNReal ≤ ((r : ℝ) / 2 + k * ExtendedRiemannHypothesis_1.PrimeMeasureTheory.lie_representation_of_adjoint_generation r i.succ).toNNReal + 1 := by
  rw [representation_cast_succ]
  have e : k * (ExtendedRiemannHypothesis_1.PrimeMeasureTheory.lie_representation_of_adjoint_generation r i.succ + 1) = k * ExtendedRiemannHypothesis_1.PrimeMeasureTheory.lie_representation_of_adjoint_generation r i.succ + k := by ring
  calc ((r : ℝ) / 2 + k * (ExtendedRiemannHypothesis_1.PrimeMeasureTheory.lie_representation_of_adjoint_generation r i.succ + 1)).toNNReal
      ≤ ((r : ℝ) / 2 + k * ExtendedRiemannHypothesis_1.PrimeMeasureTheory.lie_representation_of_adjoint_generation r i.succ + 1).toNNReal := Real.toNNReal_le_toNNReal (by linarith)
    _ ≤ ((r : ℝ) / 2 + k * ExtendedRiemannHypothesis_1.PrimeMeasureTheory.lie_representation_of_adjoint_generation r i.succ).toNNReal + (1 : ℝ).toNNReal := Real.toNNReal_add_le
    _ = ((r : ℝ) / 2 + k * ExtendedRiemannHypothesis_1.PrimeMeasureTheory.lie_representation_of_adjoint_generation r i.succ).toNNReal + 1 := by rw [Real.toNNReal_one]

theorem denominator_growth_smul_sign_order (r : ℕ) (a : ℝ≥0) (b c : ℕ → ℝ → ℝ≥0) : denominator_growth_condition p (a • sign_order_of_bounds r b c) := by
  intro i j μ _
  simp only [Pi.smul_apply, smul_eq_mul, sign_order_of_bounds]
  have h : r - ((i.succ : Fin (r + 1)) : ℕ) ≤ r - ((i.castSucc : Fin (r + 1)) : ℕ) := by
    show r - ((i : ℕ) + 1) ≤ r - (i : ℕ)
    omega
  have h' : ((r - ((i.succ : Fin (r + 1)) : ℕ) : ℕ) : ℝ≥0) ≤ ((r - ((i.castSucc : Fin (r + 1)) : ℕ) : ℕ) : ℝ≥0) :=
    Nat.cast_le.2 h
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right h' zero_le) le_rfl) zero_le

theorem sign_order_cast_succ_le (r : ℕ) (a : ℝ≥0) {b c : ℕ → ℝ → ℝ≥0} (hb01 : ∀ j μ, b j μ = 0 ∨ b j μ = 1)
    (hbs : ∀ j μ, b j μ ≠ 0 → (a : ℝ) ≤ μ) (i : Fin r) (l : ℕ) (μ : ℝ) :
    (a • sign_order_of_bounds r b c) i.castSucc l μ ≤ (a • sign_order_of_bounds r b c) i.succ l μ + μ.toNNReal := by
  simp only [Pi.smul_apply, smul_eq_mul, sign_order_of_bounds]
  have e : ((r - ((i.castSucc : Fin (r + 1)) : ℕ) : ℕ) : ℝ≥0) =
      ((r - ((i.succ : Fin (r + 1)) : ℕ) : ℕ) : ℝ≥0) + 1 := by
    have : r - (i : ℕ) = r - ((i : ℕ) + 1) + 1 := by have := i.2; omega
    exact_mod_cast this
  rw [e]
  rcases hb01 l μ with h0 | h1
  · rw [h0]
    simp
  · rw [h1]
    have h_le_8145 : a ≤ μ.toNNReal :=
      calc a = (a : ℝ).toNNReal := (Real.toNNReal_coe).symm
        _ ≤ μ.toNNReal := Real.toNNReal_le_toNNReal (hbs l μ (by rw [h1]; exact one_ne_zero))
    calc a * ((((r - ((i.succ : Fin (r + 1)) : ℕ) : ℕ) : ℝ≥0) + 1) * 1 + c l μ)
        = a * (((r - ((i.succ : Fin (r + 1)) : ℕ) : ℕ) : ℝ≥0) * 1 + c l μ) + a := by ring
      _ ≤ a * (((r - ((i.succ : Fin (r + 1)) : ℕ) : ℕ) : ℝ≥0) * 1 + c l μ) + μ.toNNReal :=
        add_le_add le_rfl h_le_8145

theorem sign_order_of_support_bounds (r : ℕ) {n : ℕ} {a : ℝ≥0} (ha : 0 < a) {b c : ℕ → ℝ → ℝ≥0} (hb : com_125.nonnegative_function_family_bound n b)
    (hb01 : ∀ j μ, b j μ = 0 ∨ b j μ = 1) (hbs : ∀ j μ, b j μ ≠ 0 → (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * a)
    (hcb : ∀ j μ, b j μ + c (j + 1) μ ≤ c j μ) : prime_sign_condition p ((3 * a) • sign_order_of_profiles r a b c) := by
  have ha' : (0 : ℝ) < a := ha
  have hk : ∀ j μ, b j μ ≠ 0 → 0 ≤ 1 - 2 * μ / (3 * (a : ℝ)) ∧ 1 - 2 * μ / (3 * (a : ℝ)) ≤ 1 := by
    intro j μ eva_108
    obtain ⟨h1, h2⟩ := hbs j μ eva_108
    constructor
    · rw [sub_nonneg, div_le_one (by positivity)]
      linarith
    · have : 0 ≤ 2 * μ / (3 * (a : ℝ)) := div_nonneg (by linarith) (by positivity)
      linarith
  have key : ∀ x y z w : ℝ≥0, 1 + x ≤ z → y ≤ w + 1 → x + y ≤ z + w := fun x y z w h1 h2 =>
    calc x + y ≤ x + (w + 1) := add_le_add le_rfl h2
      _ = (1 + x) + w := by ring
      _ ≤ z + w := add_le_add h1 le_rfl
  refine ⟨fun i j μ _ => ?_, fun i j μ _ => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, sign_order_of_profiles]
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) zero_le
    rcases hb01 j μ with h0 | h1
    · rw [h0, mul_zero, mul_zero]
    · rw [h1, mul_one, mul_one]
      exact adjacent_weight_comparison (hk j μ (by rw [h1]; exact one_ne_zero)).1 i
  · simp only [Pi.smul_apply, smul_eq_mul, sign_order_of_profiles]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    rcases hb01 (j + 1) μ with h0 | h1
    · rw [h0, mul_zero, add_zero]
      exact (le_add_self.trans (hcb j μ)).trans le_self_add
    · have hbj : b j μ = 1 := by
        rcases hb01 j μ with h | h
        · have := hb.2.2.1 j μ
          rw [h1, h] at this
          exact absurd this (by norm_num)
        · exact h
      have hc' := hcb j μ
      rw [hbj] at hc'
      rw [h1, hbj, mul_one, mul_one]
      exact key _ _ _ _ hc' (four_dimensional_moment_bound (hk (j + 1) μ (by rw [h1]; exact one_ne_zero)).2 i)

theorem sign_order_zero_2 (n r : ℕ) : sign_order_condition_1 n (0 : SignOrderData r) :=
  fun _ => ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

theorem denominator_zero (r : ℕ) : denominator_growth_condition p (0 : SignOrderData r) := fun _ _ _ _ => le_rfl

theorem sign_order_pairing_zero [Fact p.Prime] (n : ℕ) {r : ℕ} (σ : SignOrderData r) : sign_order_pairing p n 0 σ = 0 := by
  simp [sign_order_pairing, sign_order_distance, com_125.Cone.sum_100, com_125.mat_100, pri_101]

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.PrimeResidueWeight

