module
public import P.AnalyticTruncationOrder_M64584

@[expose] public section

namespace Corollaries_1.zilber_pink_conjecture_1.ContinuousFamily

open AbcStatement_1 Real Matrix
open scoped Classical

namespace exists_integral_vanishing_combination

lemma eval_sum_smul {p N : ℕ} [NeZero p] (G G' : (Fin 2 → ZMod p) → ℂ → ℂ)
    (c : Fin N → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) (b : Fin N → ℂ) (t s : ℂ) :
    modular_matrix_sum G G' (∑ k, b k • c k) t s = ∑ k, b k * modular_matrix_sum G G' (c k) t s := by
  unfold modular_matrix_sum
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
  ring

lemma first_period_norm_pos (Λ : PeriodPair) : 0 < ‖Λ.ω₁‖ := by
  have h := Λ.indep.ne_zero 0
  simp only [Matrix.cons_val_zero] at h
  exact norm_pos_iff.mpr h

lemma half_period_add_torsion_not_mem_lattice (h_loc_86 : is_analytic_differential) (p : ℕ) [NeZero p] (Λ : PeriodPair) (hp : Odd p)
    (hΛ : WeightedLatticeBasis Λ) (i : Fin 2) (a : Fin 2 → ZMod p) :
    (![Λ.ω₁ / 2, Λ.ω₂ / 2] : Fin 2 → ℂ) i + scaled_period_vector Λ a ∉ Λ.lattice := by
  have h := h_loc_86 p Λ i 0 a hp hΛ (by simp)
  fin_cases i <;> simpa using h

end exists_integral_vanishing_combination

open exists_integral_vanishing_combination in
theorem integral_vanishing_combination : exists_integral_vanishing_combination := by
  intro formHeight_1 hAn h_loc_86 h_loc_11661 hCS h_loc_20711 h_loc_5159 h_arg_11119 p _ Λ N T l c hp3 hl hΛ h_loc_12721 hω mat_106 hT h_mem_894 hN h_le_5949 hper hc weight_difference_bound
  have hodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have level_ne_one : (1 : ℝ) ≤ l := by linarith [show (1 : ℝ) ≤ 10 ^ 8 by norm_num]
  have h_loc_2689 : l ≤ l ^ 7 := le_self_pow₀ level_ne_one (by norm_num)
  obtain ⟨S, G, hG⟩ := h_arg_11119 p Λ l (l ^ 7) Λ.ω₁ hodd hΛ (by linarith) h_loc_2689 h_loc_12721 (Or.inl rfl)
  obtain ⟨S', G', hG'⟩ := h_arg_11119 p Λ l (l ^ 7) Λ.ω₂ hodd hΛ (by linarith) h_loc_2689 h_loc_12721 (Or.inr rfl)
  have hC : period_expansion_condition_1 Λ p l (l ^ 7) Λ.ω₁ S G := hG
  have hC' : period_expansion_condition_1 Λ p l (l ^ 7) Λ.ω₂ S' G' := hG'
  have hY : (0 : ℝ) ≤ l ^ 7 := by positivity
  have hw := first_period_norm_pos Λ
  set M := analytic_growth_factor p N T l ‖Λ.ω₁‖ with hM
  set ε := Real.exp (-(3 * l ^ 2 * T)) with hε
  set K := (p / ‖Λ.ω₁‖) ^ 2 * Real.exp (150 * l * (l ^ 7) ^ 2) with hK
  let u : Fin (analytic_truncation_order l T) × Fin (2 * T) → Fin N → ℂ := fun weighted_polynomial_degree k =>
    modular_matrix_sum G G' (c k) ((weighted_polynomial_degree.1 : ℕ) / analytic_truncation_order l T)
      (Real.exp (-l ^ 2) * Complex.exp (2 * π * Complex.I * (weighted_polynomial_degree.2 : ℕ) / (2 * T : ℕ)))
  have hu : ∀ weighted_polynomial_degree k, ‖u weighted_polynomial_degree k‖ ≤ p ^ 4 * Real.exp l * K ^ 2 := by
    intro weighted_polynomial_degree k
    have hs : ‖(Real.exp (-l ^ 2) : ℂ) *
        Complex.exp (2 * π * Complex.I * (weighted_polynomial_degree.2 : ℕ) / (2 * T : ℕ))‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_exp]
      have h1 : (2 * π * Complex.I * ((weighted_polynomial_degree.2 : ℕ) : ℂ) / ((2 * T : ℕ) : ℂ)).re = 0 := by
        rw [Complex.div_re]; simp
      rw [h1, Real.exp_zero, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg l])
    have ht : |(((weighted_polynomial_degree.1 : ℕ) : ℂ) / ((analytic_truncation_order l T : ℕ) : ℂ)).im| ≤ l ^ 7 := by
      rw [Complex.div_im]; simpa using hY
    exact ((hCS p Λ l (l ^ 7) (Real.exp l) S S' G G' (c k) hY hC hC' (hper k) (hc k)).2.2 _ _
      ht hs).2
  have hε0 : 0 < ε := Real.exp_pos _
  have congruent_one_pow : ε ≤ 1 := Real.exp_le_one_iff.mpr (by
    have : (0 : ℝ) ≤ 3 * l ^ 2 * T := by positivity
    linarith)
  have hM1 : 1 ≤ M := by
    rw [hM, analytic_growth_factor]
    have : (0 : ℝ) ≤ p ^ 4 * (N * 2 ^ T * Real.exp l) *
        ((p / ‖Λ.ω₁‖) ^ 2 * Real.exp (150 * l * (l ^ 7) ^ 2)) ^ 2 := by positivity
    linarith
  have hsum : ∀ weighted_polynomial_degree, ((2 ^ T : ℕ) : ℝ) * ∑ k, ‖u weighted_polynomial_degree k‖ ≤ M := by
    intro weighted_polynomial_degree
    have h1 : ∑ k, ‖u weighted_polynomial_degree k‖ ≤ N * (p ^ 4 * Real.exp l * K ^ 2) := by
      calc ∑ k, ‖u weighted_polynomial_degree k‖ ≤ ∑ _k : Fin N, p ^ 4 * Real.exp l * K ^ 2 :=
            Finset.sum_le_sum fun k _ => hu weighted_polynomial_degree k
        _ = N * (p ^ 4 * Real.exp l * K ^ 2) := by simp
    have h2 : ((2 ^ T : ℕ) : ℝ) * (N * (p ^ 4 * Real.exp l * K ^ 2)) =
        p ^ 4 * (N * 2 ^ T * Real.exp l) * K ^ 2 := by push_cast; ring
    have h3 : (0 : ℝ) ≤ ((2 ^ T : ℕ) : ℝ) := by positivity
    rw [hM, analytic_growth_factor, ← hK]
    nlinarith [mul_le_mul_of_nonneg_left h1 h3]
  have hcard : (5 * M / ε) ^ (2 * Fintype.card (Fin (analytic_truncation_order l T) × Fin (2 * T))) <
      (((2 ^ T : ℕ) : ℝ) + 1) ^ N := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact h_loc_20711 p N T l ‖Λ.ω₁‖ hp3 hl hw hω mat_106 hT h_mem_894 hN h_le_5949
  obtain ⟨b, analytic_polynomial_condition_of_special_linear, h_mem_1670, hbu⟩ := h_loc_11661 N (2 ^ T) _ u M ε hε0 (congruent_one_pow.trans hM1) hsum hcard
  refine ⟨b, analytic_polynomial_condition_of_special_linear, ?_⟩
  set c' := ∑ k, (b k : ℂ) • c k with hc'
  have h_loc_2699 : ∀ k, ‖(b k : ℂ)‖ ≤ 2 ^ T := by
    intro k
    have := h_mem_1670 k
    rw [Complex.norm_intCast]
    exact_mod_cast this
  have h_loc_5859 : ∀ m, c' (m + 1) = c' m := by
    intro m
    simp only [hc', Finset.sum_apply, Pi.smul_apply, hper]
  have h_le_2523 : ∀ m, ‖c' m‖ ≤ N * 2 ^ T * Real.exp l := by
    intro m
    simp only [hc', Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    calc ‖∑ k, (b k : ℂ) * c k m‖ ≤ ∑ k, ‖(b k : ℂ) * c k m‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin N, 2 ^ T * Real.exp l := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [norm_mul]
          exact mul_le_mul (h_loc_2699 k) (hc k m) (norm_nonneg _) (by positivity)
      _ = N * 2 ^ T * Real.exp l := by simp; ring
  have h_loc_15324 : ∀ i < analytic_truncation_order l T, ∀ j < 2 * T, ‖modular_matrix_sum G G' c' ((i : ℕ) / analytic_truncation_order l T)
      (Real.exp (-l ^ 2) * Complex.exp (2 * π * Complex.I * (j : ℕ) / (2 * T : ℕ)))‖ ≤ ε := by
    intro i hi j hj
    have := hbu (⟨i, hi⟩, ⟨j, hj⟩)
    rw [hc', eval_sum_smul]
    exact this
  have h_loc_15574 := h_loc_5159 p Λ N T l S S' G G' c' hp3 hodd hl hΛ hω mat_106 hT h_mem_894 hN hC hC' h_loc_5859 h_le_2523 h_loc_15324
  have house_zero_2 : ∀ a ≤ T, ∀ k < T, period_matrix_sum_1 Λ c' ![1, (a : ℕ)] k = 0 := by
    intro a ha k hk
    rcases weight_difference_bound b h_mem_1670 a ha k hk with h | h
    · exact h
    · exact absurd (h_loc_15574 a ha k hk) (not_lt.mpr h)
  intro v k hk
  have hx : AnalyticAt ℂ (period_matrix_sum Λ c') ![Λ.ω₁ / 2, Λ.ω₂ / 2] :=
    hAn p Λ c' _ fun i a => half_period_add_torsion_not_mem_lattice h_loc_86 p Λ hodd hΛ i a
  exact formHeight_1 (period_matrix_sum Λ c') ![Λ.ω₁ / 2, Λ.ω₂ / 2] k hx
    (fun a ha => house_zero_2 a (by omega) k hk) v

end Corollaries_1.zilber_pink_conjecture_1.ContinuousFamily
