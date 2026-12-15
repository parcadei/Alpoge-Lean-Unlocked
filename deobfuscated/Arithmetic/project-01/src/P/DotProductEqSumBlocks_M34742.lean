module
public import P.ContractingGradedExpansion_M95733

@[expose] public section

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open Matrix w_arith.V.weighted_order_bound
open Fintype (card)

namespace prime_absolute_value_condition_15

variable {ι κ : Type} [Fintype κ] [DecidableEq κ]

theorem vec_mul_jacobian_minor (x : ι → ℚ) (V : Matrix κ ι ℚ) (I : κ → ι) (c : κ → ℚ) (b : κ) :
    (c ᵥ* jacobian_minor x V I) b = (c ᵥ* V) (I b) / x (I b) := by
  simp [jacobian_minor, vecMul, dotProduct, Finset.sum_div, mul_div_assoc]

theorem dual_coordinate_selection (x : ι → ℚ) (V : Matrix κ ι ℚ) (I : κ → ι) (h : (jacobian_minor x V I).det ≠ 0) (c : κ → ℚ)
    (l : ι) : (c ᵥ* V) l / x l = ∑ b, (c ᵥ* jacobian_minor x V I) b * (((jacobian_minor x V I)⁻¹ * V) b l / x l) := by
  have e : (c ᵥ* jacobian_minor x V I) ᵥ* ((jacobian_minor x V I)⁻¹ * V) = c ᵥ* V := by
    rw [vecMul_vecMul, ← Matrix.mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h), Matrix.one_mul]
  rw [← e]
  simp [vecMul, dotProduct, Finset.sum_div, mul_div_assoc]

theorem dot_product_eq_sum_blocks (L : Matrix κ κ ℚ) (h : L.det ≠ 0) (c θ : κ → ℚ) :
    c ⬝ᵥ θ = ∑ b, (c ᵥ* L) b * (θ ᵥ* (Lᵀ)⁻¹) b := by
  have e : θ ᵥ* (Lᵀ)⁻¹ = L⁻¹ *ᵥ θ := by rw [← transpose_nonsing_inv, vecMul_transpose]
  rw [e]
  change c ⬝ᵥ θ = (c ᵥ* L) ⬝ᵥ (L⁻¹ *ᵥ θ)
  rw [← dotProduct_mulVec, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h), one_mulVec]

theorem transpose_mul_entry (L e : Matrix κ κ ℚ) (a b : κ) : (Lᵀ * e) a b = ((fun k => e k b) ᵥ* L) a := by
  simp [mul_apply, vecMul, dotProduct, mul_comm]

theorem transpose_mul_row_eq_vec_mul (e : Matrix κ κ ℚ) (V : Matrix κ ι ℚ) (b : κ) : (eᵀ * V) b = (fun k => e k b) ᵥ* V := by
  ext l
  simp [mul_apply, vecMul, dotProduct]

theorem padic_norm_sum_le (q : Nat.Primes) (y z : κ → ℚ) (hy : ∀ b, padicNorm q (y b) ≤ 1)
    (hz : ∀ b, padicNorm q (z b) ≤ 1) : padicNorm q (∑ b, y b * z b) ≤ 1 := by
  have : Fact (q : ℕ).Prime := ⟨q.2⟩
  refine padicNorm.sum_le' (fun b _ => ?_) zero_le_one
  rw [padicNorm.mul]
  exact (mul_le_mul (hy b) (hz b) (padicNorm.nonneg _) zero_le_one).trans_eq (one_mul 1)

theorem abs_cast_sum_mul_le (y z : κ → ℚ) {R S : ℝ} (hR : 0 ≤ R) (hy : ∀ b, |(y b : ℝ)| ≤ R) (hz : ∀ b, |(z b : ℝ)| ≤ S) :
    |((∑ b, y b * z b : ℚ) : ℝ)| ≤ card κ * (R * S) := by
  push_cast
  calc |∑ b, (y b : ℝ) * z b| ≤ ∑ b, |(y b : ℝ) * z b| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _b : κ, R * S := Finset.sum_le_sum fun b _ => by
        rw [abs_mul]; exact mul_le_mul (hy b) (hz b) (abs_nonneg _) hR
    _ = card κ * (R * S) := by simp [Finset.card_univ]

theorem rational_place_norm_some (q : Nat.Primes) (z : ℚ) : rational_place_norm (some q) z = (padicNorm q z : ℝ) := rfl

theorem rational_place_norm_le_one_iff_padic (q : Nat.Primes) (z : ℚ) : rational_place_norm (some q) z ≤ 1 ↔ padicNorm q z ≤ 1 := by
  rw [rational_place_norm_some, ← Rat.cast_one, Rat.cast_le]

theorem rational_place_norm_none (z : ℚ) : rational_place_norm none z = |(z : ℝ)| := rfl

theorem linear_independent_rows_mul_invertible {V : Matrix κ ι ℚ} [Fintype ι] [DecidableEq ι] (hV : LinearIndependent ℚ V.row)
    {M : Matrix ι ι ℚ} (hM : M.det ≠ 0) : LinearIndependent ℚ (V * M).row := by
  have hinj : Function.Injective fun v : ι → ℚ => v ᵥ* M :=
    vecMul_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hM))
  have e : (V * M).row = vecMulLinear M ∘ V.row := by
    funext a l
    change (V * M) a l = (V a ᵥ* M) l
    simp [mul_apply, vecMul, dotProduct]
  rw [e]
  exact hV.map' (vecMulLinear M) (LinearMap.ker_eq_bot.mpr hinj)

theorem card_le_two_pow_card : (card κ : ℝ) ≤ 2 ^ card κ := by exact_mod_cast Nat.lt_two_pow_self.le

end prime_absolute_value_condition_15

open prime_absolute_value_condition_15 in
theorem prime_absolute_value_condition_holds_1 : prime_absolute_value_condition_15 := by
  intro exists_finsupp_finite_place_exponents short h_arg_9669 exists_integral_tuple_of_valuation_bounds ι κ _ _ _ x V ε hx hV hε
  classical
  obtain ⟨⟨M, h_finite_21, hM⟩, -⟩ := h_arg_9669 ι x hx
  have mat_106 : ∀ w (z : ℚ), is_surjective_mod_prime.exists_alg_closed_valuation_extension w z = rational_place_norm w z := exists_finsupp_finite_place_exponents.1
  choose I hI h_le_1237 using fun q : Nat.Primes => exists_integral_tuple_of_valuation_bounds ℚ ι κ (is_surjective_mod_prime.exists_alg_closed_valuation_extension (some q)) (fun _ => (1 : ℚ))
    (V * M (some q)) (fun _ => one_ne_zero) (linear_independent_rows_mul_invertible hV (hM (some q)).1)
  obtain ⟨I₀, hI₀, h_arg_3447⟩ := exists_integral_tuple_of_valuation_bounds ℚ ι κ (is_surjective_mod_prime.exists_alg_closed_valuation_extension none) x V hx hV
  set L : Nat.Primes → Matrix κ κ ℚ := fun q => jacobian_minor (fun _ => (1 : ℚ)) (V * M (some q)) (I q) with hL
  set L₀ := jacobian_minor x V I₀ with h_lt_952
  have hball : ∀ (q : Nat.Primes) (c : κ → ℚ), filtered_witt_bound (some q) 1 x (c ᵥ* V) ↔ ∀ b, padicNorm q ((c ᵥ* L q) b) ≤ 1 := by
    intro q c
    rw [(hM (some q)).2 (c ᵥ* V)]
    simp only [rational_place_norm_le_one_iff_padic, vecMul_vecMul]
    constructor
    · intro h b
      rw [hL, vec_mul_jacobian_minor, div_one]
      exact h _
    · intro h l
      rw [← div_one ((c ᵥ* (V * M (some q))) l), dual_coordinate_selection _ _ _ (hI q)]
      refine padic_norm_sum_le q _ _ h fun b => ?_
      have := h_le_1237 q b l
      rwa [mat_106, rational_place_norm_le_one_iff_padic] at this
  have hfin : (Set.range fun q => (L q)ᵀ).Finite :=
    ((h_finite_21.prod (Set.finite_univ (α := κ → ι))).image
      fun p => (jacobian_minor (fun _ => (1 : ℚ)) (V * p.1) p.2)ᵀ).subset (by
        rintro _ ⟨q, rfl⟩
        exact ⟨(M (some q), I q), ⟨⟨some q, rfl⟩, trivial⟩, rfl⟩)
  have hε' : 0 < ε / 2 ^ card κ := by positivity
  rcases short κ (fun q => (L q)ᵀ) L₀ᵀ (ε / 2 ^ card κ) hfin (fun q => by simpa using hI q) (by simpa using hI₀) hε'
    with ⟨θ, h_ne_zero_1249, h_arg_13251, h_le_2273⟩ | ⟨e, he0, heq, torsion_points_modular_matrix_property⟩
  · left
    refine ⟨θ, h_ne_zero_1249, fun w c hc => ?_⟩
    rcases w with _ | q
    · rw [dot_product_eq_sum_blocks L₀ hI₀, rational_place_norm_none]
      have hc' : ∀ b, |((c ᵥ* L₀) b : ℝ)| ≤ 1 := fun b => by
        rw [h_lt_952, vec_mul_jacobian_minor]
        exact hc (I₀ b)
      refine (abs_cast_sum_mul_le _ _ zero_le_one hc' h_le_2273).trans ?_
      calc (card κ : ℝ) * (1 * (ε / 2 ^ card κ)) ≤ 2 ^ card κ * (ε / 2 ^ card κ) := by
            rw [one_mul]; exact mul_le_mul_of_nonneg_right card_le_two_pow_card hε'.le
        _ = ε := by field_simp
    · show rational_place_norm (some q) (c ⬝ᵥ θ) ≤ 1
      rw [dot_product_eq_sum_blocks (L q) (hI q), rational_place_norm_le_one_iff_padic]
      exact padic_norm_sum_le q _ _ ((hball q c).1 hc) (h_arg_13251 q)
  · right
    refine ⟨eᵀ, by simpa using he0, fun w b => ?_⟩
    rw [transpose_mul_row_eq_vec_mul]
    rcases w with _ | q
    · intro l
      rw [rational_place_norm_none, dual_coordinate_selection x V I₀ hI₀]
      have hc' : ∀ k, |(((fun k' => e k' b) ᵥ* L₀) k : ℝ)| ≤ 3 ^ card κ / (ε / 2 ^ card κ) := fun k => by
        rw [← transpose_mul_entry]; exact torsion_points_modular_matrix_property k b
      have hT : ∀ k, |(((L₀⁻¹ * V) k l / x l : ℚ) : ℝ)| ≤ 1 := fun k => by
        have := h_arg_3447 k l
        rwa [mat_106, rational_place_norm_none] at this
      refine (abs_cast_sum_mul_le _ _ (by positivity) hc' hT).trans ?_
      have h12 : (12 : ℝ) ^ card κ = 2 ^ card κ * (3 ^ card κ * 2 ^ card κ) := by
        rw [← mul_pow, ← mul_pow]; norm_num
      calc (card κ : ℝ) * (3 ^ card κ / (ε / 2 ^ card κ) * 1)
          = card κ * (3 ^ card κ * 2 ^ card κ) / ε := by field_simp
        _ ≤ 2 ^ card κ * (3 ^ card κ * 2 ^ card κ) / ε := by
            gcongr; exact card_le_two_pow_card
        _ = 12 ^ card κ / ε := by rw [h12]
    · show filtered_witt_bound (some q) 1 x _
      rw [hball]
      intro k
      rw [← transpose_mul_entry]
      exact heq q k b

end w_arith.V.number_field_polynomial_2
