import P.GermEmbedding_M47192
import P.Jump_M35996

open NumberField Module w_arith.V.EffectiveForm_1

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.CartierDivisor

variable {g n r r' : ℕ} {ε ε' B B' : ℝ}

private theorem discriminant_error_absorption (sums_1 : DenseRationalPlaceSystem.number_field_absolute_value_condition_12) (F : Type) [Field F] [NumberField F] (S : Set (FinitePlace F))
    (d : ℕ) (hε : ε ≤ ε') (hB : B ≤ B') : d * ((1 + ε) * (finite_place_set_weight S + Real.log |(discr F : ℝ)|) + B) ≤
      d * ((1 + ε') * (finite_place_set_weight S + Real.log |(discr F : ℝ)|) + B') := by
  have p := (sums_1.1 F S S).1
  have q : 0 ≤ Real.log |(discr F : ℝ)| := by
    rw [Real.log_abs]
    exact Real.log_intCast_nonneg _
  gcongr

theorem bounded_place_condition_mono (sums_1 : DenseRationalPlaceSystem.number_field_absolute_value_condition_12) (h : sharp_mordell_bound_with_epsilon g n r ε B) (hr : r' ≤ r) (hε : ε ≤ ε')
    (hB : B ≤ B') : sharp_mordell_bound_with_epsilon g n r' ε' B' := fun F _ _ hF A χ S hA hχ hS => by
  obtain ⟨E, _, _, _, μ, ν, h₁, h₂, h₃, h₄⟩ := h F (hF.trans hr) A χ S hA hχ hS
  exact ⟨E, inferInstance, inferInstance, inferInstance, μ, ν, h₁, h₂, h₃, h₄.trans (discriminant_error_absorption sums_1 F S _ hε hB)⟩

theorem approximation_bound_mono (sums_1 : DenseRationalPlaceSystem.number_field_absolute_value_condition_12) (h : uniform_approximation_bound_1 g n r ε B) (hr : r' ≤ r) (hε : ε ≤ ε')
    (hB : B ≤ B') : uniform_approximation_bound_1 g n r' ε' B' := fun F _ _ hF A I S hA h₀ hI hn hS => by
  obtain ⟨E, _, _, _, χ, μ, ν, a, b, h₁, h₂, h₃, h₄⟩ := h F (hF.trans hr) A I S hA h₀ hI hn hS
  exact ⟨E, inferInstance, inferInstance, inferInstance, χ, μ, ν, a, b, h₁, h₂, h₃,
    h₄.trans (discriminant_error_absorption sums_1 F S _ hε hB)⟩

theorem iteration_growth_of_lift (sums_1 : DenseRationalPlaceSystem.number_field_absolute_value_condition_12) (submodule_descent : SubmoduleDescent) {G G' : ℕ → ℕ} (hL : Lift G G')
    (h : ∀ s g n : ℕ, 0 < g → g + n ≤ s → sharp_mordell_bound_with_epsilon g n s (1 / (s + 1)) (G s)) : iteration_growth_condition G' := by
  intro s g n pos le
  have hG := hL.1
  refine ⟨bounded_place_condition_mono sums_1 (h s g n pos le) le_rfl le_rfl (Nat.cast_le.2 (hL.le (i := 1) le_rfl (by norm_num))), ?_⟩
  have a : s ≤ s * n.factorial := Nat.le_mul_of_pos_right s n.factorial_pos
  have b : s * n.factorial ≤ G^[2] s :=
    hG.mat_101 (hG.le_iterate_of_growth 1 s) (hG.factorial_mul_exp_pow_le (i := 0) (le_trans (Nat.le_add_left n g) le))
  have c : G (s * n.factorial) + (s * n.factorial + s * n.factorial) ≤ G' s :=
    hL.le (hG.lev_100 (hG.apply_le_iterate_succ b) (hG.lev_100 b b)) (by norm_num)
  refine approximation_bound_mono sums_1 (submodule_descent g n s _ _ pos (by positivity) (div_le_one_of_le₀ (by simp) (by positivity))
    (Nat.cast_nonneg _) (bounded_place_condition_mono sums_1 (h _ g n pos (le.trans a)) le_rfl (ε' := 1 / (s + 1)) (by gcongr) le_rfl))
    le_rfl le_rfl ?_
  rw [mul_assoc, two_mul]
  exact_mod_cast c

theorem sharp_mordell_bounds_of_abs_value_and_growth (sums_1 : DenseRationalPlaceSystem.number_field_absolute_value_condition_12) {G : ℕ → ℕ} (h : iteration_growth_condition G) : sharp_mordell_bound_9 ∧ sharp_mordell_height_condition_2 := by
  constructor <;> intro g n r pos ε hε <;> obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε <;>
    have e : (1 / ((g + n + r + k : ℕ) + 1) : ℝ) ≤ ε := le_trans (by gcongr; omega) hk.le
  exacts [⟨_, bounded_place_condition_mono sums_1 (h _ g n pos (by omega)).1 (by omega) e le_rfl⟩,
    ⟨_, approximation_bound_mono sums_1 (h _ g n pos (by omega)).2 (by omega) e le_rfl⟩]

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.CartierDivisor
