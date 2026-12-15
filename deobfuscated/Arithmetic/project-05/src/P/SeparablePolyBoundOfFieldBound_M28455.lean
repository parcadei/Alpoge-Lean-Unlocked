module
public import P.ValuationBoundFinsetProd_M85168
public import P.PrimrecIterationBound_M89870
public import P.PrimrecNumberFieldBound_M87681
public import P.DegreeHeightBoundOne_M08323
public import P.RationalRootNumDenLe_M25604
public import P.LogRadicalNegOneLe_M80872

@[expose] public section

noncomputable section

namespace Corollaries_1

open NumberField IsDedekindDomain Real Module Polynomial AbcStatement_1

def pullback_blowup_step (s : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (dedekind_exponent_bound s.1, height_degree_bound_1 s.1 s.2.1, s.1 * (s.2.2 + 1))

def blowup_step_bound : ℕ → ℕ × ℕ × ℕ → ℕ
  | 0, s => valuation_product_degree_bound s.1 s.2.1 s.2.2
  | k + 1, s => max (valuation_product_degree_bound s.1 s.2.1 s.2.2) (blowup_step_bound k (pullback_blowup_step s))

def height_iteration_bound : ℕ → ℕ × ℕ × ℕ → ℕ
  | 0, s => integral_height_bound_1 s.1 s.2.1 s.2.2
  | k + 1, s => max (integral_height_bound_1 s.1 s.2.1 s.2.2)
      (height_iteration_bound k (pullback_blowup_step s) + arithmetic_size_bound_2 (dedekind_exponent_bound s.1) (height_degree_bound_1 s.1 s.2.1) +
        iteration_bound (dedekind_exponent_bound s.1) (height_degree_bound_1 s.1 s.2.1 + s.2.1))

private theorem separable_poly_bound_of_field_bound {f : ℚ[X]} (hf : f.Separable) (h0 : rational_polynomial_size f = 0)
    {s : ℕ × ℕ × ℕ} (hs : rational_polynomial_bounds f s.1 s.2.1) (D : ℕ) (hD : valuation_product_degree_bound s.1 s.2.1 s.2.2 ≤ D)
    (F : Type) [Field F] [NumberField F] (B : ℝ) (hB : number_field_height_condition_11 F (1 / ((D : ℝ) + 1)) B) :
    rat_polynomial_number_field_condition F f (1 / ((s.2.2 : ℝ) + 1)) (B + integral_height_bound_1 s.1 s.2.1 s.2.2) := by
  obtain ⟨c, l, hc, rfl, hle, hl⟩ := exists_bounded_linear_factorization hf h0 hs
  refine estimate_of_bounded_linear_factors hc hle hl hs s.2.2 F B (field_bound_mono_1 (by positivity) ?_ hB)
  have : (valuation_product_degree_bound s.1 s.2.1 s.2.2 : ℝ) ≤ D := by exact_mod_cast hD
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

theorem polynomial_estimate_of_smaller_epsilon (k : ℕ) (s : ℕ × ℕ × ℕ) (f : ℚ[X]) (hf : f.Separable)
    (hk : rational_polynomial_size f ≤ k) (hs : rational_polynomial_bounds f s.1 s.2.1) (F : Type) [Field F] [NumberField F] (B : ℝ)
    (hB : number_field_height_condition_11 F (1 / ((blowup_step_bound k s : ℝ) + 1)) B) :
    rat_polynomial_number_field_condition F f (1 / ((s.2.2 : ℝ) + 1)) (B + height_iteration_bound k s) := by
  induction k generalizing s f with
  | zero => exact separable_poly_bound_of_field_bound hf (Nat.le_zero.mp hk) hs _ le_rfl F B hB
  | succ k ih =>
    obtain ⟨e, H, n⟩ := s
    simp only at hs hB ⊢
    have h_le_4260 : integral_height_bound_1 e H n ≤ height_iteration_bound (k + 1) (e, H, n) := le_max_left _ _
    have h_loc_12382 : height_iteration_bound k (pullback_blowup_step (e, H, n)) + arithmetic_size_bound_2 (dedekind_exponent_bound e) (height_degree_bound_1 e H) +
        iteration_bound (dedekind_exponent_bound e) (height_degree_bound_1 e H + H) ≤ height_iteration_bound (k + 1) (e, H, n) := le_max_right _ _
    have h_le_3829 : valuation_product_degree_bound e H n ≤ blowup_step_bound (k + 1) (e, H, n) := le_max_left _ _
    have h_le_2123 : blowup_step_bound k (pullback_blowup_step (e, H, n)) ≤ blowup_step_bound (k + 1) (e, H, n) := le_max_right _ _
    rcases Nat.eq_zero_or_pos (rational_polynomial_size f) with h0 | hpos
    · refine polynomial_estimate_mono_const ?_ (separable_poly_bound_of_field_bound (s := (e, H, n)) hf h0 hs _ h_le_3829 F B hB)
      have : (integral_height_bound_1 e H n : ℝ) ≤ height_iteration_bound (k + 1) (e, H, n) := by exact_mod_cast h_le_4260
      simp only at this ⊢
      linarith
    obtain ⟨p, g, G, hp1, hpf, hg, hlt, hcomp, hne_106, hN, hfG, hps, hgs, h_le_3485⟩ := exists_derivative_factor_of_comp hf hpos hs
    have hH : 1 ≤ H := by obtain ⟨m, hm0, h_loc_17746, -⟩ := hs; omega
    have hle_101 : 1 ≤ height_degree_bound_1 e H := hH.trans (height_le_height_degree_bound e H)
    have hfe : f.natDegree ≤ e := by
      obtain ⟨m, hm0, -, h_le_8158, -⟩ := hs
      rwa [natDegree_C_mul (by exact_mod_cast hm0.ne')] at h_le_8158
    have hd : p.natDegree ≤ e := (natDegree_le_of_dvd hpf hf.ne_zero).trans hfe
    have hBg : number_field_height_condition_11 F (1 / ((blowup_step_bound k (pullback_blowup_step (e, H, n)) : ℝ) + 1)) B := by
      refine field_bound_mono_1 (by positivity) (one_div_le_one_div_of_le (by positivity) ?_) hB
      have : (blowup_step_bound k (pullback_blowup_step (e, H, n)) : ℝ) ≤ blowup_step_bound (k + 1) (e, H, n) := by
        exact_mod_cast h_le_2123
      linarith
    have hlg := ih (pullback_blowup_step (e, H, n)) g hg (by omega) (hgs.rational_bounds_of_degree_height hle_101) hBg
    have hε : 1 / (((pullback_blowup_step (e, H, n)).2.2 : ℝ) + 1) ≤ (1 / ((n : ℝ) + 1)) / p.natDegree := by
      have hd' : (p.natDegree : ℝ) ≤ e := by exact_mod_cast hd
      have exists_normalized_moment_derivative : (1 : ℝ) ≤ p.natDegree := by exact_mod_cast hp1
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      rw [div_div, one_div_le_one_div (by positivity) (by positivity)]
      simp only [pullback_blowup_step]
      push_cast
      nlinarith
    have congruent_one_pow : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have h_le_8245 : -log 2 ≤ B := number_field_bound_criterion F _ B (by positivity) hB
    have h_loc_18329 := polynomial_estimate_of_degree_height hp1 hcomp hne_106 hN hps hgs h_le_3485 (by positivity) (Nat.cast_nonneg _) F B h_le_8245
      (polynomial_estimate_mono_exponent hε hlg)
    have h_lt_377 : rational_polynomial_bounds G (dedekind_exponent_bound e) (height_degree_bound_1 e H + H) := (h_le_3485.rational_bounds_of_degree_height hle_101).mono le_rfl (by omega)
    have hfq : rational_polynomial_bounds f (dedekind_exponent_bound e) (height_degree_bound_1 e H + H) := hs.mono (le_degree_bound e) (by omega)
    have height_matrix_bound_of_local_estimates := polynomial_estimate_of_lower_bound hne_106 hfG h_lt_377 hfq (by positivity) congruent_one_pow F _
      (by have : (0 : ℝ) ≤ (height_iteration_bound k (pullback_blowup_step (e, H, n)) : ℝ) + arithmetic_size_bound_2 (dedekind_exponent_bound e) (height_degree_bound_1 e H) :=
            by positivity
          linarith) h_loc_18329
    refine polynomial_estimate_mono_const ?_ height_matrix_bound_of_local_estimates
    have : ((height_iteration_bound k (pullback_blowup_step (e, H, n)) + arithmetic_size_bound_2 (dedekind_exponent_bound e) (height_degree_bound_1 e H) +
        iteration_bound (dedekind_exponent_bound e) (height_degree_bound_1 e H + H) : ℕ) : ℝ) ≤ height_iteration_bound (k + 1) (e, H, n) := by
      exact_mod_cast h_loc_12382
    push_cast at this
    linarith

end Corollaries_1
