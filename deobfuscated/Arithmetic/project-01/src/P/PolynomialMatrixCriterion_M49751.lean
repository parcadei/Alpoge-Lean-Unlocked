import Mathlib
import P.DifferentialHeightData_M94773
import P.MatrixFinitenessHolds_M05009
set_option autoImplicit false

noncomputable section
namespace SiegelGeometry
open Matrix Complex

variable {g : ℕ}

private lemma period_matrix_block_formula (τ : WittCoordinateLift g) :
    finite_type_of_open_fiber_point τ = fromBlocks (τ.map im)⁻¹ (-((τ.map im)⁻¹ * τ.map re)) (-(τ.map re * (τ.map im)⁻¹))
      (τ.map im + τ.map re * (τ.map im)⁻¹ * τ.map re) := by
  simp only [finite_type_of_open_fiber_point, complex_of_rooted_direction_system, J, fromBlocks_multiply, fromBlocks_neg]
  congr 1 <;> noncomm_ring

private lemma inverse_period_matrix_blocks (τ : WittCoordinateLift g) :
    complex_of_rooted_direction_system τ + aeval_zero_of_universal_vanishing (τ.map im) = fromBlocks (τ.map re * (τ.map im)⁻¹)
      (-(τ.map re * (τ.map im)⁻¹ * τ.map re)) (τ.map im)⁻¹ (-((τ.map im)⁻¹ * τ.map re)) := by
  simp only [complex_of_rooted_direction_system, aeval_zero_of_universal_vanishing, fromBlocks_add, add_zero]
  congr 1
  abel

private lemma abs_mul_apply_le_card_mul {A B : Matrix (Fin g) (Fin g) ℝ} {i j : Fin g} {α β : ℝ}
    (hA : ∀ k, |A i k| ≤ α) (hB : ∀ k, |B k j| ≤ β) : |(A * B) i j| ≤ g * (α * β) := by
  rw [mul_apply]
  calc |∑ k, A i k * B k j| ≤ ∑ k, |A i k * B k j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin g, α * β := Finset.sum_le_sum fun k _ => by
        rw [abs_mul]; exact mul_le_mul (hA k) (hB k) (abs_nonneg _) ((abs_nonneg _).trans (hA k))
    _ = g * (α * β) := by simp

private lemma dot_mul_vec_of_symmetric {S : Matrix (Fin g) (Fin g) ℝ} (hS : S.IsSymm)
    (u v : Fin g → ℝ) : u ⬝ᵥ S *ᵥ v = (S *ᵥ u) ⬝ᵥ v := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hS.eq]

private lemma block_quadratic_form_complete_square {x y W : Matrix (Fin g) (Fin g) ℝ} (hx : x.IsSymm) (hW : W.IsSymm)
    (a b : Fin g → ℝ) :
    Sum.elim a b ⬝ᵥ fromBlocks W (-(W * x)) (-(x * W)) (y + x * W * x) *ᵥ Sum.elim a b =
      (a - x *ᵥ b) ⬝ᵥ W *ᵥ (a - x *ᵥ b) + b ⬝ᵥ y *ᵥ b := by
  rw [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, sumElim_dotProduct_sumElim]
  have h1 : a ⬝ᵥ W *ᵥ (x *ᵥ b) = (x *ᵥ b) ⬝ᵥ W *ᵥ a := by
    rw [dot_mul_vec_of_symmetric hW, dotProduct_comm]
  have h2 : b ⬝ᵥ x *ᵥ (W *ᵥ a) = (x *ᵥ b) ⬝ᵥ W *ᵥ a := dot_mul_vec_of_symmetric hx _ _
  have h3 : b ⬝ᵥ x *ᵥ (W *ᵥ (x *ᵥ b)) = (x *ᵥ b) ⬝ᵥ W *ᵥ (x *ᵥ b) :=
    dot_mul_vec_of_symmetric hx _ _
  simp only [add_mulVec, neg_mulVec, ← mulVec_mulVec, mulVec_sub, dotProduct_add, dotProduct_neg,
    sub_dotProduct, dotProduct_sub]
  rw [h1, h2, h3]
  ring

private def matrix_estimate_constant_1 (g : ℕ) (c c₁ : ℝ) : ℝ :=
  (c₁⁻¹ + g * c₁⁻¹ + g * c₁⁻¹ * c⁻¹ ^ 2 + c⁻¹ + g ^ 2 * c₁⁻¹ * c⁻¹ ^ 2) +
    (c₁⁻¹ * c⁻¹ + g * c₁⁻¹ * c⁻¹ + g ^ 2 * c₁⁻¹ * c⁻¹) + 2 * c₁⁻¹ + (g ^ 2 * c⁻¹ ^ 2 / 2 + 1) * c⁻¹

private lemma matrix_constant_bounds {c c₁ : ℝ} (hc : 0 < c) (hc₁ : 0 < c₁) :
    0 < matrix_estimate_constant_1 g c c₁ ∧ c₁⁻¹ ≤ matrix_estimate_constant_1 g c c₁ ∧ g * c₁⁻¹ ≤ matrix_estimate_constant_1 g c c₁ ∧
      g * c₁⁻¹ * c⁻¹ ^ 2 ≤ matrix_estimate_constant_1 g c c₁ ∧ c⁻¹ + g ^ 2 * c₁⁻¹ * c⁻¹ ^ 2 ≤ matrix_estimate_constant_1 g c c₁ ∧
      c₁⁻¹ * c⁻¹ ≤ matrix_estimate_constant_1 g c c₁ ∧ g * c₁⁻¹ * c⁻¹ ≤ matrix_estimate_constant_1 g c c₁ ∧
      g ^ 2 * c₁⁻¹ * c⁻¹ ≤ matrix_estimate_constant_1 g c c₁ ∧ 2 * c₁⁻¹ ≤ matrix_estimate_constant_1 g c c₁ ∧
      (g ^ 2 * c⁻¹ ^ 2 / 2 + 1) * c⁻¹ ≤ matrix_estimate_constant_1 g c c₁ := by
  have hu := inv_pos.2 hc₁
  have wed_100 := inv_pos.2 hc
  have t0 : 0 ≤ (g : ℝ) * c₁⁻¹ := by positivity
  have t1 : 0 ≤ (g : ℝ) * c₁⁻¹ * c⁻¹ ^ 2 := by positivity
  have t2 : 0 ≤ (g : ℝ) ^ 2 * c₁⁻¹ * c⁻¹ ^ 2 := by positivity
  have matrix_submodule_bound_combined : 0 ≤ c₁⁻¹ * c⁻¹ := by positivity
  have integral_base_of_positive_level : 0 ≤ (g : ℝ) * c₁⁻¹ * c⁻¹ := by positivity
  have valuation_of_lie_reduction_1 : 0 ≤ (g : ℝ) ^ 2 * c₁⁻¹ * c⁻¹ := by positivity
  have polynomial_criterion_of_valuation_reduction : 0 ≤ ((g : ℝ) ^ 2 * c⁻¹ ^ 2 / 2 + 1) * c⁻¹ := by positivity
  unfold matrix_estimate_constant_1
  refine ⟨by positivity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

private lemma scaled_matrix_entry_bound {c c₁ : ℝ} (hc : 0 < c) (hc₁ : 0 < c₁) {x y W : Matrix (Fin g) (Fin g) ℝ}
    {d : Fin g → ℝ} (hx : ∀ i j, |x i j| ≤ 1 / 2) (hd : ∀ i, c ≤ d i)
    (h_arg_8599 : ∀ i j, c * |y i j| ≤ d i) (h_loc_18538 : ∀ i j, c₁ * |W i j| ≤ (d i)⁻¹) :
    (∀ i k, |W i k| ≤ c₁⁻¹ * (d i)⁻¹) ∧ (∀ k l, |W k l| ≤ c₁⁻¹ * c⁻¹) ∧
      (∀ i j, |y i j| ≤ c⁻¹ * d i) ∧ (∀ i j, |(x * W) i j| ≤ g * (1 / 2 * (c₁⁻¹ * c⁻¹))) ∧
      (∀ i j, |(W * x) i j| ≤ g * (c₁⁻¹ * (d i)⁻¹ * (1 / 2))) ∧
      ∀ i j, |(x * W * x) i j| ≤ g * (g * (1 / 2 * (c₁⁻¹ * c⁻¹)) * (1 / 2)) := by
  have h_le_583 : ∀ i k, |W i k| ≤ c₁⁻¹ * (d i)⁻¹ := fun i k => by
    calc |W i k| = c₁⁻¹ * (c₁ * |W i k|) := by rw [← mul_assoc, inv_mul_cancel₀ hc₁.ne', one_mul]
      _ ≤ c₁⁻¹ * (d i)⁻¹ := mul_le_mul_of_nonneg_left (h_loc_18538 i k) (inv_pos.2 hc₁).le
  have h_le_1685 : ∀ k l, |W k l| ≤ c₁⁻¹ * c⁻¹ := fun k l =>
    (h_le_583 k l).trans (mul_le_mul_of_nonneg_left (inv_anti₀ hc (hd k)) (inv_pos.2 hc₁).le)
  have hxW : ∀ i j, |(x * W) i j| ≤ g * (1 / 2 * (c₁⁻¹ * c⁻¹)) := fun i j =>
    abs_mul_apply_le_card_mul (fun k => hx i k) (fun k => h_le_1685 k j)
  refine ⟨h_le_583, h_le_1685, fun i j => ?_, hxW, fun i j => abs_mul_apply_le_card_mul (fun k => h_le_583 i k)
    (fun k => hx k j), fun i j => abs_mul_apply_le_card_mul (fun k => hxW i k) (fun k => hx k j)⟩
  calc |y i j| = c⁻¹ * (c * |y i j|) := by rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
    _ ≤ c⁻¹ * d i := mul_le_mul_of_nonneg_left (h_arg_8599 i j) (inv_pos.2 hc).le

private lemma inv_mul_le_of_le_mul_1 {R X K w : ℝ} (hR : 0 < R) (hw : 0 ≤ w) (h : X ≤ K * w)
    (hK : K ≤ R) : R⁻¹ * X ≤ w := by
  calc R⁻¹ * X ≤ R⁻¹ * (K * w) := mul_le_mul_of_nonneg_left h (inv_nonneg.2 hR.le)
    _ = (R⁻¹ * K) * w := by ring
    _ ≤ 1 * w := mul_le_mul_of_nonneg_right (by rw [inv_mul_le_iff₀ hR, mul_one]; exact hK) hw
    _ = w := one_mul w

private lemma period_block_entry_bound {c c₁ : ℝ} (hc : 0 < c) (hc₁ : 0 < c₁) {x y W : Matrix (Fin g) (Fin g) ℝ}
    {d : Fin g → ℝ} (hx : ∀ i j, |x i j| ≤ 1 / 2) (hd : ∀ i, c ≤ d i)
    (h_arg_8599 : ∀ i j, c * |y i j| ≤ d i) (h_loc_18538 : ∀ i j, c₁ * |W i j| ≤ (d i)⁻¹) (p q : Fin g ⊕ Fin g) :
    (matrix_estimate_constant_1 g c c₁)⁻¹ * |fromBlocks W (-(W * x)) (-(x * W)) (y + x * W * x) p q| ≤
      Sum.elim (fun i => (d i)⁻¹) d p := by
  obtain ⟨hlo_118, -, h_le_389, h_loc_21996, h_le_7490, -⟩ := matrix_constant_bounds (g := g) hc hc₁
  obtain ⟨h_le_583, -, h_arg_7519, hxW, hWx, h_arg_3331⟩ := scaled_matrix_entry_bound hc hc₁ hx hd h_arg_8599 h_loc_18538
  have has_matrix_derivative_at_ratio : ∀ i, 0 < d i := fun i => hc.trans_le (hd i)
  have h_loc_15804 : ∀ i, 1 ≤ c⁻¹ * d i := fun i => by
    rw [inv_mul_eq_div, le_div_iff₀ hc, one_mul]; exact hd i
  have hu := inv_pos.2 hc₁
  have wed_100 := inv_pos.2 hc
  rcases p with i | i <;> rcases q with j | j <;>
    simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Sum.elim_inl, Sum.elim_inr, Matrix.neg_apply, Matrix.add_apply, abs_neg]
  · exact inv_mul_le_of_le_mul_1 hlo_118 (inv_pos.2 (has_matrix_derivative_at_ratio i)).le (h_le_583 i j) (matrix_constant_bounds hc hc₁).2.1
  · refine inv_mul_le_of_le_mul_1 hlo_118 (inv_pos.2 (has_matrix_derivative_at_ratio i)).le ((hWx i j).trans ?_) h_le_389
    have h : 0 ≤ (g : ℝ) * c₁⁻¹ * (d i)⁻¹ := by have := has_matrix_derivative_at_ratio i; positivity
    have h' : (g : ℝ) * (c₁⁻¹ * (d i)⁻¹ * (1 / 2)) = 1 / 2 * (g * c₁⁻¹ * (d i)⁻¹) := by ring
    linarith
  · refine inv_mul_le_of_le_mul_1 hlo_118 (has_matrix_derivative_at_ratio i).le ((hxW i j).trans ?_) h_loc_21996
    have h : 0 ≤ (g : ℝ) * c₁⁻¹ * c⁻¹ := by positivity
    have h1 := mul_le_mul_of_nonneg_left (h_loc_15804 i) h
    have h' : (g : ℝ) * (1 / 2 * (c₁⁻¹ * c⁻¹)) = 1 / 2 * (g * c₁⁻¹ * c⁻¹) := by ring
    have h'' : (g : ℝ) * c₁⁻¹ * c⁻¹ * (c⁻¹ * d i) = g * c₁⁻¹ * c⁻¹ ^ 2 * d i := by ring
    linarith
  · refine inv_mul_le_of_le_mul_1 hlo_118 (has_matrix_derivative_at_ratio i).le ((abs_add_le _ _).trans ?_) h_le_7490
    have h : 0 ≤ (g : ℝ) ^ 2 * c₁⁻¹ * c⁻¹ := by positivity
    have h1 := mul_le_mul_of_nonneg_left (h_loc_15804 i) h
    have h' : (g : ℝ) * (g * (1 / 2 * (c₁⁻¹ * c⁻¹)) * (1 / 2)) = 1 / 4 * (g ^ 2 * c₁⁻¹ * c⁻¹) := by ring
    have h'' : (g : ℝ) ^ 2 * c₁⁻¹ * c⁻¹ * (c⁻¹ * d i) = g ^ 2 * c₁⁻¹ * c⁻¹ ^ 2 * d i := by ring
    have h3 : (c⁻¹ + g ^ 2 * c₁⁻¹ * c⁻¹ ^ 2) * d i = c⁻¹ * d i + g ^ 2 * c₁⁻¹ * c⁻¹ ^ 2 * d i := by ring
    linarith [h_arg_7519 i j, h_arg_3331 i j]

private lemma inverse_period_block_entry_bound {c c₁ : ℝ} (hc : 0 < c) (hc₁ : 0 < c₁) {x y W : Matrix (Fin g) (Fin g) ℝ}
    {d : Fin g → ℝ} (hx : ∀ i j, |x i j| ≤ 1 / 2) (hd : ∀ i, c ≤ d i)
    (h_arg_8599 : ∀ i j, c * |y i j| ≤ d i) (h_loc_18538 : ∀ i j, c₁ * |W i j| ≤ (d i)⁻¹) (p q : Fin g ⊕ Fin g) :
    (matrix_estimate_constant_1 g c c₁)⁻¹ * |fromBlocks (x * W) (-(x * W * x)) W (-(W * x)) p q| ≤ 1 := by
  obtain ⟨hlo_118, -, -, -, -, h_loc_20317, h_loc_13756, h_loc_20930, -⟩ := matrix_constant_bounds (g := g) hc hc₁
  obtain ⟨-, h_le_1685, -, hxW, hWx, h_arg_3331⟩ := scaled_matrix_entry_bound hc hc₁ hx hd h_arg_8599 h_loc_18538
  have key : ∀ X, X ≤ matrix_estimate_constant_1 g c c₁ → (matrix_estimate_constant_1 g c c₁)⁻¹ * X ≤ 1 := fun X h => by
    rw [inv_mul_le_iff₀ hlo_118, mul_one]; exact h
  have hu := inv_pos.2 hc₁
  have wed_100 := inv_pos.2 hc
  have h0 : 0 ≤ (g : ℝ) * c₁⁻¹ * c⁻¹ := by positivity
  rcases p with i | i <;> rcases q with j | j <;>
    simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Matrix.neg_apply, abs_neg]
  · have h : (g : ℝ) * (1 / 2 * (c₁⁻¹ * c⁻¹)) = 1 / 2 * (g * c₁⁻¹ * c⁻¹) := by ring
    exact key _ ((hxW i j).trans (by linarith))
  · have h1 : 0 ≤ (g : ℝ) ^ 2 * c₁⁻¹ * c⁻¹ := by positivity
    have h : (g : ℝ) * (g * (1 / 2 * (c₁⁻¹ * c⁻¹)) * (1 / 2)) = 1 / 4 * (g ^ 2 * c₁⁻¹ * c⁻¹) := by ring
    exact key _ ((h_arg_3331 i j).trans (by linarith))
  · exact key _ ((h_le_1685 i j).trans h_loc_20317)
  · have has_matrix_derivative_at_ratio : 0 < d i := hc.trans_le (hd i)
    have h1 := mul_le_mul_of_nonneg_left (inv_anti₀ hc (hd i)) (by positivity : (0 : ℝ) ≤ g * c₁⁻¹)
    have h : (g : ℝ) * (c₁⁻¹ * (d i)⁻¹ * (1 / 2)) = 1 / 2 * (g * c₁⁻¹ * (d i)⁻¹) := by ring
    exact key _ ((hWx i j).trans (by linarith))

private lemma period_quadratic_form_lower_bound {c c₁ : ℝ} (hc : 0 < c) (hc₁ : 0 < c₁) {x y W : Matrix (Fin g) (Fin g) ℝ}
    {d : Fin g → ℝ} (hxs : x.IsSymm) (hWs : W.IsSymm) (hx : ∀ i j, |x i j| ≤ 1 / 2)
    (hd : ∀ i, c ≤ d i) (h_loc_14805 : ∀ m : Fin g → ℝ, c * ∑ i, d i * m i ^ 2 ≤ m ⬝ᵥ y *ᵥ m)
    (h_lt_1284 : ∀ m : Fin g → ℝ, c₁ * ∑ i, (d i)⁻¹ * m i ^ 2 ≤ m ⬝ᵥ W *ᵥ m) (m : Fin g ⊕ Fin g → ℝ) :
    (matrix_estimate_constant_1 g c c₁)⁻¹ * ∑ p, Sum.elim (fun i => (d i)⁻¹) d p * m p ^ 2 ≤
      m ⬝ᵥ fromBlocks W (-(W * x)) (-(x * W)) (y + x * W * x) *ᵥ m := by
  obtain ⟨hlo_118, -, -, -, -, -, -, -, h_le_8852, h_arg_3535⟩ := matrix_constant_bounds (g := g) hc hc₁
  obtain ⟨a, b, rfl⟩ : ∃ a b, m = Sum.elim a b := ⟨m ∘ Sum.inl, m ∘ Sum.inr, by ext (i | i) <;> rfl⟩
  rw [block_quadratic_form_complete_square hxs hWs, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  have height_cons_one_le_sum := inv_pos.2 hc
  have has_matrix_derivative_at_ratio : ∀ i, 0 < d i := fun i => hc.trans_le (hd i)
  have h_loc_17015 : ∀ i, (d i)⁻¹ ≤ c⁻¹ := fun i => inv_anti₀ hc (hd i)
  have h_loc_15804 : ∀ i, 1 ≤ c⁻¹ * d i := fun i => by
    rw [inv_mul_eq_div, le_div_iff₀ hc, one_mul]; exact hd i
  have h_loc_4569 := h_lt_1284 (a - x *ᵥ b)
  have hyb := h_loc_14805 b
  generalize he : a - x *ᵥ b = e at h_loc_4569 ⊢
  generalize h_loc_16074 : ∑ i, (d i)⁻¹ * e i ^ 2 = matrix_transform_bound at h_loc_4569
  generalize h_le_6888 : ∑ i, d i * b i ^ 2 = RootCorootAxioms at hyb ⊢
  have h_le_611 : 0 ≤ matrix_transform_bound := h_loc_16074 ▸ Finset.sum_nonneg fun i _ => mul_nonneg (inv_pos.2 (has_matrix_derivative_at_ratio i)).le (sq_nonneg _)
  have h_le_6324 : 0 ≤ RootCorootAxioms := h_le_6888 ▸ Finset.sum_nonneg fun i _ => mul_nonneg (has_matrix_derivative_at_ratio i).le (sq_nonneg _)
  have h_ne_zero_1195 : ∑ k, b k ^ 2 ≤ c⁻¹ * RootCorootAxioms := by
    rw [← h_le_6888, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have h := mul_le_mul_of_nonneg_right (h_loc_15804 k) (sq_nonneg (b k))
    have h' : c⁻¹ * d k * b k ^ 2 = c⁻¹ * (d k * b k ^ 2) := by ring
    linarith
  have hxb : ∀ i, (x *ᵥ b) i ^ 2 ≤ g / 4 * (c⁻¹ * RootCorootAxioms) := fun i => by
    have hx2 : ∑ k, x i k ^ 2 ≤ g / 4 := by
      calc ∑ k, x i k ^ 2 ≤ ∑ _k : Fin g, (1 / 4 : ℝ) := Finset.sum_le_sum fun k _ => by
            rw [← sq_abs]; nlinarith [hx i k, abs_nonneg (x i k)]
        _ = g / 4 := by simp; ring
    calc (x *ᵥ b) i ^ 2 = (∑ k, x i k * b k) ^ 2 := rfl
      _ ≤ (∑ k, x i k ^ 2) * ∑ k, b k ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ g / 4 * (c⁻¹ * RootCorootAxioms) :=
        mul_le_mul hx2 h_ne_zero_1195 (Finset.sum_nonneg fun k _ => sq_nonneg _) (by positivity)
  have h_lt_1192 : ∑ i, (d i)⁻¹ * a i ^ 2 ≤ 2 * matrix_transform_bound + g ^ 2 * c⁻¹ ^ 2 / 2 * RootCorootAxioms := by
    calc ∑ i, (d i)⁻¹ * a i ^ 2 ≤ ∑ i, (2 * ((d i)⁻¹ * e i ^ 2) + g * c⁻¹ ^ 2 / 2 * RootCorootAxioms) :=
          Finset.sum_le_sum fun i _ => by
            have hae : a i = e i + (x *ᵥ b) i := by rw [← he]; simp
            have hdi := inv_pos.2 (has_matrix_derivative_at_ratio i)
            have h1 : a i ^ 2 ≤ 2 * e i ^ 2 + 2 * (x *ᵥ b) i ^ 2 := by
              rw [hae]; nlinarith [sq_nonneg (e i - (x *ᵥ b) i)]
            have h2 : (d i)⁻¹ * (x *ᵥ b) i ^ 2 ≤ c⁻¹ * (g / 4 * (c⁻¹ * RootCorootAxioms)) :=
              mul_le_mul (h_loc_17015 i) (hxb i) (sq_nonneg _) height_cons_one_le_sum.le
            have h3 := mul_le_mul_of_nonneg_left h1 hdi.le
            have h4 : (d i)⁻¹ * (2 * e i ^ 2 + 2 * (x *ᵥ b) i ^ 2) =
                2 * ((d i)⁻¹ * e i ^ 2) + 2 * ((d i)⁻¹ * (x *ᵥ b) i ^ 2) := by ring
            have h5 : c⁻¹ * (g / 4 * (c⁻¹ * RootCorootAxioms)) = 1 / 2 * (g * c⁻¹ ^ 2 / 2 * RootCorootAxioms) := by ring
            linarith
      _ = 2 * matrix_transform_bound + g * (g * c⁻¹ ^ 2 / 2 * RootCorootAxioms) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, h_loc_16074, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
      _ = 2 * matrix_transform_bound + g ^ 2 * c⁻¹ ^ 2 / 2 * RootCorootAxioms := by ring
  have hR1 : (matrix_estimate_constant_1 g c c₁)⁻¹ * 2 ≤ c₁ := by
    calc (matrix_estimate_constant_1 g c c₁)⁻¹ * 2 = c₁ * ((matrix_estimate_constant_1 g c c₁)⁻¹ * (2 * c₁⁻¹)) := by
          field_simp
      _ ≤ c₁ * 1 := mul_le_mul_of_nonneg_left
          (by rw [inv_mul_le_iff₀ hlo_118, mul_one]; exact h_le_8852) hc₁.le
      _ = c₁ := mul_one c₁
  have h_le_389 : (matrix_estimate_constant_1 g c c₁)⁻¹ * (g ^ 2 * c⁻¹ ^ 2 / 2 + 1) ≤ c := by
    calc (matrix_estimate_constant_1 g c c₁)⁻¹ * (g ^ 2 * c⁻¹ ^ 2 / 2 + 1) =
          c * ((matrix_estimate_constant_1 g c c₁)⁻¹ * ((g ^ 2 * c⁻¹ ^ 2 / 2 + 1) * c⁻¹)) := by
          field_simp
      _ ≤ c * 1 := mul_le_mul_of_nonneg_left
          (by rw [inv_mul_le_iff₀ hlo_118, mul_one]; exact h_arg_3535) hc.le
      _ = c := mul_one c
  have hr : 0 ≤ (matrix_estimate_constant_1 g c c₁)⁻¹ := inv_nonneg.2 hlo_118.le
  generalize (matrix_estimate_constant_1 g c c₁)⁻¹ = r at hR1 h_le_389 hr ⊢
  calc r * (∑ i, (d i)⁻¹ * a i ^ 2 + RootCorootAxioms) ≤ r * (2 * matrix_transform_bound + g ^ 2 * c⁻¹ ^ 2 / 2 * RootCorootAxioms + RootCorootAxioms) :=
        mul_le_mul_of_nonneg_left (add_le_add h_lt_1192 le_rfl) hr
    _ = r * 2 * matrix_transform_bound + r * (g ^ 2 * c⁻¹ ^ 2 / 2 + 1) * RootCorootAxioms := by ring
    _ ≤ c₁ * matrix_transform_bound + c * RootCorootAxioms :=
        add_le_add (mul_le_mul_of_nonneg_right hR1 h_le_611) (mul_le_mul_of_nonneg_right h_le_389 h_le_6324)
    _ ≤ e ⬝ᵥ W *ᵥ e + b ⬝ᵥ y *ᵥ b := add_le_add h_loc_4569 hyb

private lemma differential_height_pairing_bound {c c₁ : ℝ} (hc : 0 < c) (hc₁ : 0 < c₁) {x y W : Matrix (Fin g) (Fin g) ℝ}
    {d : Fin g → ℝ} (hxs : x.IsSymm) (hx : ∀ i j, |x i j| ≤ 1 / 2) (hd : ∀ i, c ≤ d i)
    (hy : DifferentialHeightData c y d) (hW : DifferentialHeightData c₁ W fun i => (d i)⁻¹) :
    DifferentialHeightData (matrix_estimate_constant_1 g c c₁)⁻¹ (fromBlocks W (-(W * x)) (-(x * W)) (y + x * W * x))
             (Sum.elim (fun i => (d i)⁻¹) d) ∧
      ∀ p q, (matrix_estimate_constant_1 g c c₁)⁻¹ * |fromBlocks (x * W) (-(x * W * x)) W (-(W * x)) p q| ≤ 1 := by
  obtain ⟨uniform_points_of_torsion_orbit_sum, -, h_arg_8599, h_loc_14805⟩ := hy
  obtain ⟨hWs, -, h_loc_18538, h_lt_1284⟩ := hW
  have has_matrix_derivative_at_ratio : ∀ i, 0 < d i := fun i => hc.trans_le (hd i)
  refine ⟨⟨?_, ?_, period_block_entry_bound hc hc₁ hx hd h_arg_8599 h_loc_18538,
    period_quadratic_form_lower_bound hc hc₁ hxs hWs hx hd h_loc_14805 h_lt_1284⟩, inverse_period_block_entry_bound hc hc₁ hx hd h_arg_8599 h_loc_18538⟩
  · refine IsSymm.fromBlocks hWs ?_ ?_
    · rw [transpose_neg, transpose_mul, hxs.eq, hWs.eq]
    · simp only [IsSymm, transpose_add, transpose_mul, hxs.eq, hWs.eq, uniform_points_of_torsion_orbit_sum.eq, Matrix.mul_assoc]
  · rintro (i | i)
    · exact inv_pos.2 (has_matrix_derivative_at_ratio i)
    · exact has_matrix_derivative_at_ratio i

private lemma polynomial_bound_of_matrix_bound (h1 : polynomial_relation_hypothesis_1) : reduced_period_matrix_height_bounds := by
  intro g c hc R₀ hR hκ hcR
  obtain ⟨c₁, evr_100, hc₁, hS1⟩ := h1 (Fin g) c hc R₀ hR (by simpa using hκ) hcR
  refine ⟨(matrix_estimate_constant_1 g c c₁)⁻¹, PolynomialMatrix_4.le_succ_iterate_of_abs_le (k := 1) hR (by rw [inv_inv, matrix_estimate_constant_1]; have := PolynomialMatrix_4.exists_alg_hom_of_relations 1 hκ; have := PolynomialMatrix_4.le_iterated_bound 1 hcR; repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (by with_reducible assumption) | exact PolynomialMatrix_4.abs_le_iterate.is_term_eval_section (by with_reducible assumption) (by positivity) | exact PolynomialMatrix_4.abs_le_iterate.exists_sqrt_congr_or_neg (by with_reducible assumption) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono | apply PolynomialMatrix_4.abs_le_iterate.add | apply PolynomialMatrix_4.abs_le_iterate.mul | apply PolynomialMatrix_4.abs_le_iterate.pow | apply PolynomialMatrix_4.abs_le_iterate.hol_100 | apply PolynomialMatrix_4.abs_le_iterate.fg_adjoin_and_is_transcendence_basis | apply PolynomialMatrix_4.abs_le_iterate.valuation_lifting_of_independent_triple | apply PolynomialMatrix_4.abs_le_iterate.log_abs_eq_neg_weight_mul_ord | apply PolynomialMatrix_4.abs_le_iterate.inverse_product_iterate_bound | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_pow | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_div) | exact PolynomialMatrix_4.Le.exists_exponential_counting_parameters | exact PolynomialMatrix_4.abs_le_iterate.exists_exponential_counting_parameters), inv_pos.2 (matrix_constant_bounds hc hc₁).1, fun τ hτ => ?_⟩
  obtain ⟨⟨h_mem_2368, -⟩, hd, h_loc_576, hei_109, twisted_real_part_cosine_bound⟩ := hτ
  have hy : DifferentialHeightData c (τ.map im) fun i => (τ i i).im :=
    ⟨h_mem_2368.map _, fun i => hc.trans_le (hd i), fun i j => h_loc_576 i j, fun m => hei_109 m⟩
  have hW := (hS1 _ _ hy).2
  rw [period_matrix_block_formula, inverse_period_matrix_blocks]
  exact differential_height_pairing_bound hc hc₁ (h_mem_2368.map _) twisted_real_part_cosine_bound hd hy hW

theorem polynomial_matrix_criterion_2 : reduced_period_matrix_height_bounds :=
  polynomial_bound_of_matrix_bound matrix_finiteness_holds

end SiegelGeometry

