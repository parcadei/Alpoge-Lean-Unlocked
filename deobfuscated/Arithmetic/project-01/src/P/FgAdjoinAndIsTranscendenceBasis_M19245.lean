import P.ExistsRingMapsWithNilpotentImages_M58304

set_option autoImplicit false
namespace PolynomialMatrix_4
open SiegelGeometry
namespace abs_le_iterate
variable {j R b : ℕ} {x y : ℝ}
theorem is_term_eval_section (h : x ≤ R) (h0 : 0 ≤ x) : abs_le_iterate j R x := measure_singleton_eq_zero h0 h
theorem hol_100 (hx : abs_le_iterate j R x) (hy : abs_le_iterate j R y⁻¹) : abs_le_iterate (j + 1) R (x / y) := div_eq_mul_inv x y ▸ hx.mul hy
theorem fg_adjoin_and_is_transcendence_basis (hx : abs_le_iterate j R x) (hy : abs_le_iterate j R y) : abs_le_iterate (j + 1) R (x - y) :=
  sub_eq_add_neg x y ▸ hx.add (hy.hei_100 (abs_neg y).le)
theorem inverse_product_iterate_bound (hx : abs_le_iterate j R x⁻¹) (hy : abs_le_iterate j R y⁻¹) : abs_le_iterate (j + 1) R (x * y)⁻¹ := mul_inv x y ▸ hx.mul hy
theorem abs_le_iterate_inv_pow (hx : abs_le_iterate j R x⁻¹) (hb : Le j R b) : abs_le_iterate (j + 2) R (x ^ b)⁻¹ := _root_.inv_pow x b ▸ hx.pow hb
theorem abs_le_iterate_inv_div (hy : abs_le_iterate j R y) (hx : abs_le_iterate j R x⁻¹) : abs_le_iterate (j + 1) R (x / y)⁻¹ := _root_.inv_div x y ▸ hy.hol_100 hx
theorem exists_sqrt_congr_or_neg (h : x ≤ R) : abs_le_iterate j R (Real.sqrt x) := measure_singleton_eq_zero (Real.sqrt_nonneg x)
  (Real.sqrt_le_iff.2 ⟨R.cast_nonneg, h.trans (by exact_mod_cast Nat.le_self_pow two_ne_zero R)⟩)
theorem log_abs_eq_neg_weight_mul_ord (hx : abs_le_iterate j R x) (hy : abs_le_iterate j R x⁻¹) : abs_le_iterate (j + 1) R (Real.log x) := by
  refine (hx.valuation_lifting_of_independent_triple.add hy.valuation_lifting_of_independent_triple).hei_100 (le_trans ?_ (le_abs_self _))
  have h1 := Real.log_le_self (abs_nonneg x)
  have h2 := Real.log_le_self (abs_nonneg x⁻¹)
  rw [Real.log_abs] at h1 h2
  rw [Real.log_inv] at h2
  exact abs_le.2 ⟨by linarith [abs_nonneg x], by linarith [abs_nonneg x⁻¹]⟩
end abs_le_iterate
variable {g M R n : ℕ} {x y : ℝ}
theorem le_of_iterate_bound (hR : ContainsSpecialLinear_1 R) (h : abs_le_iterate 99 R x) : x ≤ E 1 R := le_succ_iterate_of_abs_le (k := 0) hR h
theorem mul_le_succ_bound {k : ℕ} (hR : ContainsSpecialLinear_1 R) (hx : x ≤ E k R) (h0 : 0 ≤ y) (h : abs_le_iterate 98 (E k R) y) : x * y ≤ E (k + 1) R :=
  (mul_le_mul_of_nonneg_right hx h0).trans (le_succ_iterate_of_abs_le hR ((abs_le_iterate.derivation_valuation_bound_mono (Le.measure_singleton_eq_zero le_rfl)).mul h))
theorem inv_min_le (hx : x⁻¹ ≤ R) (hy : y⁻¹ ≤ R) : (min x y)⁻¹ ≤ R := by
  rcases min_choice x y with h | h <;> rwa [h]
theorem ContainsSpecialLinear_1.inv_one_le_of_contains_special_linear (hR : ContainsSpecialLinear_1 R) : (1 : ℝ)⁻¹ ≤ R := by
  rw [_root_.inv_one]; exact_mod_cast le_trans (by norm_num) hR
theorem lt_two_pow_of_le (h : x ≤ n) : x < 2 ^ n := h.trans_lt (by exact_mod_cast Nat.lt_two_pow_self)
theorem card_self_prod_le {ι : Type} [Fintype ι] (hR : ContainsSpecialLinear_1 R) (h : Fintype.card ι ≤ R) : Fintype.card (ι × ι) ≤ E 1 R :=
  valuation_comparison_of_relations hR (by rw [Fintype.card_prod]; repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (by with_reducible assumption) | exact PolynomialMatrix_4.abs_le_iterate.is_term_eval_section (by with_reducible assumption) (by positivity) | exact PolynomialMatrix_4.abs_le_iterate.exists_sqrt_congr_or_neg (by with_reducible assumption) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono | apply PolynomialMatrix_4.abs_le_iterate.add | apply PolynomialMatrix_4.abs_le_iterate.mul | apply PolynomialMatrix_4.abs_le_iterate.pow | apply PolynomialMatrix_4.abs_le_iterate.hol_100 | apply PolynomialMatrix_4.abs_le_iterate.fg_adjoin_and_is_transcendence_basis | apply PolynomialMatrix_4.abs_le_iterate.valuation_lifting_of_independent_triple | apply PolynomialMatrix_4.abs_le_iterate.log_abs_eq_neg_weight_mul_ord | apply PolynomialMatrix_4.abs_le_iterate.inverse_product_iterate_bound | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_pow | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_div) | exact PolynomialMatrix_4.Le.exists_exponential_counting_parameters | exact PolynomialMatrix_4.abs_le_iterate.exists_exponential_counting_parameters)
theorem card_order_ideal_le (hR : ContainsSpecialLinear_1 R) (h : g ≤ R) : Fintype.card (power_series_order_ideal g) ≤ E 1 R :=
  valuation_comparison_of_relations hR (by simp only [Fintype.card_sum, Fintype.card_fin]; repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (by with_reducible assumption) | exact PolynomialMatrix_4.abs_le_iterate.is_term_eval_section (by with_reducible assumption) (by positivity) | exact PolynomialMatrix_4.abs_le_iterate.exists_sqrt_congr_or_neg (by with_reducible assumption) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono | apply PolynomialMatrix_4.abs_le_iterate.add | apply PolynomialMatrix_4.abs_le_iterate.mul | apply PolynomialMatrix_4.abs_le_iterate.pow | apply PolynomialMatrix_4.abs_le_iterate.hol_100 | apply PolynomialMatrix_4.abs_le_iterate.fg_adjoin_and_is_transcendence_basis | apply PolynomialMatrix_4.abs_le_iterate.valuation_lifting_of_independent_triple | apply PolynomialMatrix_4.abs_le_iterate.log_abs_eq_neg_weight_mul_ord | apply PolynomialMatrix_4.abs_le_iterate.inverse_product_iterate_bound | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_pow | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_div) | exact PolynomialMatrix_4.Le.exists_exponential_counting_parameters | exact PolynomialMatrix_4.abs_le_iterate.exists_exponential_counting_parameters)
theorem card_order_ideal_pair_le (hR : ContainsSpecialLinear_1 R) (h : g ≤ R) : Fintype.card (power_series_order_ideal g × power_series_order_ideal g) ≤ E 1 R :=
  valuation_comparison_of_relations hR (by simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]; repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (by with_reducible assumption) | exact PolynomialMatrix_4.abs_le_iterate.is_term_eval_section (by with_reducible assumption) (by positivity) | exact PolynomialMatrix_4.abs_le_iterate.exists_sqrt_congr_or_neg (by with_reducible assumption) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono | apply PolynomialMatrix_4.abs_le_iterate.add | apply PolynomialMatrix_4.abs_le_iterate.mul | apply PolynomialMatrix_4.abs_le_iterate.pow | apply PolynomialMatrix_4.abs_le_iterate.hol_100 | apply PolynomialMatrix_4.abs_le_iterate.fg_adjoin_and_is_transcendence_basis | apply PolynomialMatrix_4.abs_le_iterate.valuation_lifting_of_independent_triple | apply PolynomialMatrix_4.abs_le_iterate.log_abs_eq_neg_weight_mul_ord | apply PolynomialMatrix_4.abs_le_iterate.inverse_product_iterate_bound | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_pow | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_div) | exact PolynomialMatrix_4.Le.exists_exponential_counting_parameters | exact PolynomialMatrix_4.abs_le_iterate.exists_exponential_counting_parameters)
theorem period_index_size_le (hR : ContainsSpecialLinear_1 R) (h : g ≤ R) : Fintype.card (power_series_order_ideal g × power_series_order_ideal g ⊕ power_series_order_ideal g × power_series_order_ideal g) ≤ E 1 R :=
  valuation_comparison_of_relations hR (by simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]; repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (by with_reducible assumption) | exact PolynomialMatrix_4.abs_le_iterate.is_term_eval_section (by with_reducible assumption) (by positivity) | exact PolynomialMatrix_4.abs_le_iterate.exists_sqrt_congr_or_neg (by with_reducible assumption) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono | apply PolynomialMatrix_4.abs_le_iterate.add | apply PolynomialMatrix_4.abs_le_iterate.mul | apply PolynomialMatrix_4.abs_le_iterate.pow | apply PolynomialMatrix_4.abs_le_iterate.hol_100 | apply PolynomialMatrix_4.abs_le_iterate.fg_adjoin_and_is_transcendence_basis | apply PolynomialMatrix_4.abs_le_iterate.valuation_lifting_of_independent_triple | apply PolynomialMatrix_4.abs_le_iterate.log_abs_eq_neg_weight_mul_ord | apply PolynomialMatrix_4.abs_le_iterate.inverse_product_iterate_bound | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_pow | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_div) | exact PolynomialMatrix_4.Le.exists_exponential_counting_parameters | exact PolynomialMatrix_4.abs_le_iterate.exists_exponential_counting_parameters)
theorem refinement_le_next {r a : ℕ} (hR : ContainsSpecialLinear_1 R) (h : Le 99 (exists_ring_maps_with_nilpotent_images (99 * r) R) a) : a ≤ exists_ring_maps_with_nilpotent_images (99 * (r + 1)) R := by
  rw [mul_add_one, add_comm, ← map_polynomial_map]; exact h (hR.exists_ring_maps_with_nilpotent_images _)
theorem refinement_le_second_stage (h : n ≤ E 1 R) : exists_ring_maps_with_nilpotent_images n R ≤ E 2 R := (refinement_mono_left h R).trans (matrix_diff_mono _ (le_expansion 1 R))
theorem prime_power_window_bounds (G : Num_100 g M R) : ContainsSpecialLinear_1 R ∧ g ≤ R := by
  have h := G.low.trans G.le.1
  refine ⟨le_trans ?_ ((refinement_mono_left (show 2 ≤ 3 by norm_num) _).trans h), (Nat.le_add_right g 8).trans ((term_le_fibre_bound _ _).trans h)⟩
  exact (show 65536 = exists_ring_maps_with_nilpotent_images 2 4 by norm_num [exists_ring_maps_with_nilpotent_images]).trans_le (matrix_diff_mono 2 (by omega))
theorem exists_bounded_period_parameters (G : Num_100 g M R) : ∃ c C δ : ℝ, c = 1 / N.dist_le_of_rare_residue_error g ∧ 0 < c ∧ c⁻¹ ≤ R ∧ Base g M c (relation_witness_subsets g M) ∧
    (∀ τ ∈ exi_130 g, ∃ γ : GermExpressionBound g, Med_100 c (arithmeticAction_1 γ.1 τ)) ∧ 0 < C ∧ 0 < δ ∧ C ≤ R ∧ C⁻¹ ≤ R ∧ δ ≤ R ∧ δ⁻¹ ≤ R ∧
    ∀ τ : WittCoordinateLift g, Med_100 c τ → (∃ i, δ ≤ ‖number_field_evaluation_estimate M τ i‖) ∧ (∀ i, ‖number_field_evaluation_estimate M τ i‖ ≤ C) ∧
      ∀ T ∈ relation_witness_subsets g M, ‖∏ i ∈ T, number_field_evaluation_estimate M τ i‖ ≤ C * Real.exp (-(δ * ∑ i, (τ i i).im)) := by
  have h1 : (1 : ℝ) ≤ R := inv_one (G := ℝ) ▸ (prime_power_window_bounds G).1.inv_one_le_of_contains_special_linear
  have h2 := (inv_le_one_of_one_le₀ h1).trans h1
  have := N.residue_error_bound_pos g
  exact ⟨_, R, _, rfl, by positivity, by simpa using G.red.2.2, G.base,
    fun τ h => (G.red.1 τ h).imp fun _ => G.red.2.1 _, by positivity, by positivity, le_rfl, h2,
    by rwa [one_div], by simp, G.decay⟩

end PolynomialMatrix_4
