module
public import P.TwoCubic_M22568

@[expose] public section

namespace Corollaries_1

open Real

private lemma integer_pair_size_pos (x k : ℤ) : 0 < integer_pair_size x k := by
  unfold integer_pair_size
  refine Finset.prod_pos fun p hp => ?_
  have hp0 := (Nat.prime_of_mem_primeFactors hp).pos
  split_ifs <;> positivity

private lemma abs_discriminant_le_max_1 (W : WeierstrassCurve ℤ) :
    |W.Δ| ≤ max (|W.c₄| ^ 3) (W.c₆ ^ 2) := by
  have hc : 1728 * W.Δ = W.c₄ ^ 3 - W.c₆ ^ 2 := W.c_relation
  have ha : |W.c₄ ^ 3| = |W.c₄| ^ 3 := abs_pow _ _
  have h3 := le_abs_self (W.c₄ ^ 3)
  have h4 := neg_abs_le (W.c₄ ^ 3)
  have abv_100 := sq_nonneg W.c₆
  have m1 := le_max_left (|W.c₄| ^ 3) (W.c₆ ^ 2)
  have dot_product_singleton_words := le_max_right (|W.c₄| ^ 3) (W.c₆ ^ 2)
  rw [ha] at h3 h4
  rw [abs_le]
  constructor <;> linarith

private lemma weierstrass_height_eq_real_max (W : WeierstrassCurve ℤ) :
    complex_curve_height (W.map (Int.castRingHom ℂ)) = ((max (|W.c₄| ^ 3) (W.c₆ ^ 2) : ℤ) : ℝ) := by
  simp only [complex_curve_height, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, eq_intCast,
    Complex.norm_intCast]
  push_cast
  rw [sq_abs]

private lemma norm_discriminant_map_complex (W : WeierstrassCurve ℤ) :
    ‖(W.map (Int.castRingHom ℂ)).Δ‖ = ((|W.Δ| : ℤ) : ℝ) := by
  rw [WeierstrassCurve.map_Δ, eq_intCast, Complex.norm_intCast]
  push_cast
  rfl

private lemma log_one_add_le_sq_3 {δ s : ℝ} (prime_bound_le : 0 < δ) (hδ1 : δ ≤ 1) (hs : 0 ≤ s) :
    log (1 + s) ≤ δ * s - log δ := by
  have he : 1 + s ≤ exp (δ * s) / δ := by
    rw [le_div_iff₀ prime_bound_le]
    have := add_one_le_exp (δ * s)
    nlinarith
  calc log (1 + s) ≤ log (exp (δ * s) / δ) := log_le_log (by linarith) he
    _ = δ * s - log δ := by rw [log_div (exp_pos _).ne' prime_bound_le.ne', log_exp]

theorem dedekind_weierstrass_auxiliary_bound : szpiro_discriminant_bound := by
  intro h_le_2504 hUp h_arg_758 δ' prime_measure_eq_3
  obtain ⟨C0, analytic_geometry⟩ := hUp
  set δ : ℝ := min δ' 1 / 100 with hδ
  have prime_bound_le : 0 < δ := by positivity
  have hδ1 : 100 * δ ≤ 1 := by rw [hδ]; have := min_le_right δ' 1; linarith
  have hδ2 : 100 * δ ≤ δ' := by rw [hδ]; have := min_le_left δ' 1; linarith
  obtain ⟨C1, integral_finset⟩ := h_arg_758 δ prime_bound_le
  set K : ℝ := log (max C0 1) + 2 * C1 - log δ with hK
  refine ⟨exp (12 * |K|), fun W hΔ stable_subspace_of_commuting_span => ?_⟩
  have hM := abs_discriminant_le_max_1 W
  have h_loc_7337 : (1 : ℤ) ≤ |W.Δ| := Int.one_le_abs hΔ
  have h_loc_8328 := weierstrass_height_eq_real_max W
  have h_loc_1814 := norm_discriminant_map_complex W
  set satisfies_lie_constraints := W.map (Int.castRingHom ℂ)
  set S := complex_curve_height satisfies_lie_constraints
  have hS1 : 1 ≤ S := by rw [h_loc_8328]; exact_mod_cast h_loc_7337.trans hM
  have hS0 : 0 < S := by linarith
  have h_le_3590 : 1 ≤ ‖satisfies_lie_constraints.Δ‖ := by rw [h_loc_1814]; exact_mod_cast h_loc_7337
  have h_le_8630 : ‖satisfies_lie_constraints.Δ‖ ≤ S := by rw [h_loc_1814, h_loc_8328]; exact_mod_cast hM
  have h_ne_zero_23 : satisfies_lie_constraints.Δ ≠ 0 := by
    intro h
    rw [h, norm_zero] at h_le_3590
    linarith
  set A := curveArea_1 satisfies_lie_constraints
  have hp : 0 < S ^ (-(1 / 6 : ℝ)) := rpow_pos_of_pos hS0 _
  have h_ne_zero_861 : 0 < A := lt_of_lt_of_le hp (h_le_2504 satisfies_lie_constraints h_ne_zero_23)
  set s := log S with hs
  have hs0 : 0 ≤ s := log_nonneg hS1
  have tangent_size_one_of_height_axioms : 1 ≤ S / ‖satisfies_lie_constraints.Δ‖ := by rw [le_div_iff₀ (by linarith)]; linarith
  have tan_101 : 0 ≤ log (S / ‖satisfies_lie_constraints.Δ‖) := log_nonneg tangent_size_one_of_height_axioms
  have hqs : log (S / ‖satisfies_lie_constraints.Δ‖) ≤ s := log_le_log (by linarith) (div_le_self hS0.le h_le_3590)
  have h_loc_504 : A ≤ max C0 1 * (S ^ (-(1 / 6 : ℝ)) * (1 + s)) := by
    calc A ≤ C0 * S ^ (-(1 / 6 : ℝ)) * (1 + log (S / ‖satisfies_lie_constraints.Δ‖)) := analytic_geometry satisfies_lie_constraints h_ne_zero_23
      _ = C0 * (S ^ (-(1 / 6 : ℝ)) * (1 + log (S / ‖satisfies_lie_constraints.Δ‖))) := by ring
      _ ≤ max C0 1 * (S ^ (-(1 / 6 : ℝ)) * (1 + s)) := by
        apply mul_le_mul (le_max_left _ _) _ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left (by linarith) hp.le
  have h_le_7367 : log A ≤ log (max C0 1) + -(1 / 6) * s + log (1 + s) := by
    have hm : 0 < max C0 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    calc log A ≤ log (max C0 1 * (S ^ (-(1 / 6 : ℝ)) * (1 + s))) := log_le_log h_ne_zero_861 h_loc_504
      _ = log (max C0 1) + -(1 / 6) * s + log (1 + s) := by
        rw [log_mul hm.ne' (by positivity), log_mul hp.ne' (by positivity), log_rpow hS0]
        ring
  have level_ne_one := log_one_add_le_sq_3 prime_bound_le (by linarith) hs0
  have hN1 : (1 : ℝ) ≤ weierstrass_conductor_1 W := by exact_mod_cast integer_pair_size_pos W.c₄ W.Δ
  have hN : 0 < (weierstrass_conductor_1 W : ℝ) := by linarith
  set n := log (weierstrass_conductor_1 W : ℝ) with hn
  have form_nonneg_of_mem : 0 ≤ n := log_nonneg hN1
  have hF : -(1 / 2) * log A ≤ (1 / 2 + δ) * n + C1 := integral_finset W hΔ stable_subspace_of_commuting_span
  have coefficient_linear_map_3 : (1 / 6 - δ) * s ≤ (1 + 2 * δ) * n + K := by rw [hK]; linarith
  have h_le_8262 := le_abs_self K
  have key : (1 / 6 - δ) * s ≤ (1 / 6 - δ) * ((6 + δ') * n + 12 * |K|) := by
    nlinarith [mul_nonneg (mul_nonneg form_nonneg_of_mem (sub_nonneg.2 hδ2)) (by linarith : (0 : ℝ) ≤ 1 / 6 - δ),
      mul_nonneg (abs_nonneg K) (by linarith : (0 : ℝ) ≤ 1 - 12 * δ),
      mul_nonneg (mul_nonneg prime_bound_le.le form_nonneg_of_mem) (by linarith : (0 : ℝ) ≤ 26 / 3 - 100 * δ)]
  have hsle : s ≤ (6 + δ') * n + 12 * |K| :=
    le_of_mul_le_mul_left key (by linarith)
  rw [max_eq_left hM, ← h_loc_8328, rpow_def_of_pos hN, ← exp_add, ← exp_log hS0]
  exact exp_le_exp.mpr (by rw [← hs, ← hn]; linarith)

end Corollaries_1
