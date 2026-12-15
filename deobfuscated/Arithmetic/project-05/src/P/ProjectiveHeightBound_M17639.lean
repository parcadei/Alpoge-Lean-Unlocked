module
public import P.TopDifferentialForm_M06618
public import P.PrimePolynomialRealBound_M01450
public import P.PolynomialValueSize_M23403
public import P.BivariateLift_M08967

@[expose] public section

noncomputable section
namespace w_arith.FinitePolynomialEstimates
open Polynomial NumberField

theorem log_bound_of_prime_ideal_bound (hH : number_field_degree_condition_3) (hS : polynomial_zero_condition_2) (hC : number_field_polynomial_solution_condition) (hE : number_field_height_condition_13)
    (hT : number_field_polynomial_degree_condition_1) (hR : number_field_polynomial_specialization_condition) (hQ : number_field_polynomial_condition_2) {n : ℕ} {δ A : ℝ} (hn : 1 ≤ n)
    (hF : w_arith.ridout_form_condition.prime_ideal_bound_condition_2 1 (n + 1) δ A) : polynomial_approximation_bound_1 n δ A := by
  intro g hg hsep B hB a b hab eva_108 h_loc_3150
  have hb : b ≠ 0 := left_ne_zero_of_mul eva_108
  have key := hF ℚ (Module.finrank_self ℚ) (top_differential_form g) (hg ▸ hH g) (hS g (hg ▸ hn) hsep) B (hC g B hB)
    (a : 𝓞 ℚ) (b : 𝓞 ℚ) (hQ.2 b hb) (by rw [hE]; exact hQ.2 _ eva_108)
    (by rw [hQ.1, hR a b hab hb]; exact h_loc_3150)
  rw [hR a b hab hb] at key
  have hc := hT (n + 1) (top_differential_form g) a b _ hab eva_108 (hE g a b)
  push_cast at key
  linarith

theorem projective_height_bound_1 (hS : prime_polynomial_condition_8) (h3 : prime_polynomial_condition_10) (hW : sieve_count_bound) {f : ℤ[X]}
    (hsep : (f.map (Int.castRingHom ℚ)).Separable) (hr : 1 ≤ f.natDegree) {A : ℝ}
    (hL : polynomial_approximation_bound_1 (3 * f.natDegree) (1 / 4) A) :
    ∃ C : ℝ, ∀ X : ℕ, (projective_height f X : ℝ) ≤ C * (X : ℝ) ^ (1 - prime_polynomial_real_bound_1 f.natDegree A) := by
  obtain ⟨l₀, hl⟩ := hS f hsep
  obtain ⟨M, hM⟩ := h3 f A l₀ hsep hr hL hl
  have hη : 0 < prime_polynomial_real_bound_1 f.natDegree A := by unfold prime_polynomial_real_bound_1; positivity
  have h_loc_13417 : prime_polynomial_real_bound_1 f.natDegree A ≤ 1 / 2 := (h_arg_12898 hr).trans (by norm_num)
  obtain ⟨C, hC⟩ := hW (indexed_integer_polynomial_condition f) _ l₀ M hη h_loc_13417 hM
  exact ⟨C, fun X => hC X⟩
where
  h_arg_12898 {r : ℕ} {A : ℝ} (hr : 1 ≤ r) : prime_polynomial_real_bound_1 r A ≤ 1 / 8 := by
    have h1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have h_loc_9582 : (8 : ℝ) ≤ 8 * r * (|A| + 1) := by nlinarith [abs_nonneg A]
    unfold prime_polynomial_real_bound_1
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith

theorem separable_polynomial_sieve (hH : number_field_degree_condition_3) (hS : polynomial_zero_condition_2) (hC : number_field_polynomial_solution_condition) (hE : number_field_height_condition_13)
    (hT : number_field_polynomial_degree_condition_1) (hR : number_field_polynomial_specialization_condition) (hQ : number_field_polynomial_condition_2) (analytic_condition_12 : prime_polynomial_condition_8) (h3 : prime_polynomial_condition_10) (hW : sieve_count_bound)
    {f : ℤ[X]} (hsep : (f.map (Int.castRingHom ℚ)).Separable) (hr : 1 ≤ f.natDegree) {A : ℝ}
    (hF : w_arith.ridout_form_condition.prime_ideal_bound_condition_2 1 (3 * f.natDegree + 1) (1 / 4) A) :
    ∃ C : ℝ, ∀ X : ℕ, (projective_height f X : ℝ) ≤ C * (X : ℝ) ^ (1 - prime_polynomial_real_bound_1 f.natDegree A) :=
  projective_height_bound_1 analytic_condition_12 h3 hW hsep hr (log_bound_of_prime_ideal_bound hH hS hC hE hT hR hQ (by omega) hF)

theorem separable_sieve_of_ring_bound (hH : number_field_degree_condition_3) (hS : polynomial_zero_condition_2) (hC : number_field_polynomial_solution_condition) (hE : number_field_height_condition_13)
    (hT : number_field_polynomial_degree_condition_1) (hR : number_field_polynomial_specialization_condition) (hQ : number_field_polynomial_condition_2) (analytic_condition_12 : prime_polynomial_condition_8) (h3 : prime_polynomial_condition_10) (hW : sieve_count_bound)
    (hM : polynomial_sieve_condition) {f : ℤ[X]} (hsep : (f.map (Int.castRingHom ℚ)).Separable) (hr : 1 ≤ f.natDegree) {k : ℕ}
    (hk : 2 ≤ k) {A : ℝ} (hF : w_arith.ridout_form_condition.prime_ideal_bound_condition_2 1 (3 * f.natDegree + 1) (1 / 4) A) :
    ∃ C : ℝ, ∀ X : ℕ, |(polynomial_solution_count f k X : ℝ) - integer_polynomial_weight f k * X| ≤ C * (X : ℝ) ^ (1 - prime_polynomial_real_bound_1 f.natDegree A / 2) :=
  hM f k _ hsep hr hk (by unfold prime_polynomial_real_bound_1; positivity) (projective_height_bound_1.h_arg_12898 hr)
    (separable_polynomial_sieve hH hS hC hE hT hR hQ analytic_condition_12 h3 hW hsep hr hF)

theorem separable_sieve_of_prime_bound (hH : number_field_degree_condition_3) (hS : polynomial_zero_condition_2) (hC : number_field_polynomial_solution_condition)
    (hE : number_field_height_condition_13) (hT : number_field_polynomial_degree_condition_1) (hR : number_field_polynomial_specialization_condition) (hQ : number_field_polynomial_condition_2) (analytic_condition_12 : prime_polynomial_condition_8) (h3 : prime_polynomial_condition_10)
    (hW : sieve_count_bound) (hP : infinite_primes_with_squarefree_values_1) {f : ℤ[X]} (hsep : (f.map (Int.castRingHom ℚ)).Separable)
    (hr : 1 ≤ f.natDegree) (hl : avoids_prime_squares_on_units f) {A : ℝ}
    (hF : w_arith.ridout_form_condition.prime_ideal_bound_condition_2 1 (3 * f.natDegree + 1) (1 / 4) A) :
    {p : ℕ | p.Prime ∧ Squarefree (f.eval (p : ℤ))}.Infinite :=
  hP f _ hsep hr hl (by unfold prime_polynomial_real_bound_1; positivity) (projective_height_bound_1.h_arg_12898 hr)
    (separable_polynomial_sieve hH hS hC hE hT hR hQ analytic_condition_12 h3 hW hsep hr hF)

theorem field_bound_of_prime_ideal_bound_1 (hH : uniform_number_field_condition_3) (hS : bivariate_lift_squarefree_of_separable) (hC : homogenization_coeff_bound)
    (hE : effective_number_field_condition) (hT : eval_height_radical_bound) (hB : integral_fraction_condition) {d n : ℕ} {δ A : ℝ} (hn : 2 ≤ n) (hδ : δ ≤ 1)
    (hA : 0 ≤ A) (hF : w_arith.ridout_form_condition.prime_ideal_bound_condition_2 d (n + 1) δ A) : number_field_estimate_at d n δ A := by
  intro F _ _ hd g hg hsep B h_le_2249 x hx
  obtain ⟨hz, hD, hrep⟩ := hB F
  obtain ⟨a, b, hb, rfl⟩ := hrep x
  have hB0 : 0 ≤ B := le_trans (Real.log_nonneg (le_max_left _ _)) (h_le_2249 0)
  have hn' : (0 : ℝ) ≤ (n : ℝ) - 1 - δ := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  by_cases h_loc_3150 : A * (w_arith.translated_modular_norm.number_field_log_bound F + B) ≤ AbcStatement_1.ht ((a : F) / b)
  · have com_102 : w_arith.ridout_form_condition.eval_bivariate (bivariate_lift g) a b ≠ 0 := by
      intro h0
      have h1 := hE F g a b hb
      rw [h0] at h1
      have hb' : (b : F) ≠ 0 := by exact_mod_cast hb
      have h2 : (b : F) ^ (g.natDegree + 1) * aeval ((a : F) / b) g ≠ 0 := mul_ne_zero (pow_ne_zero _ hb') hx
      exact h2 (by rw [← h1]; rfl)
    have key := hF F hd (bivariate_lift g) (hg ▸ hH F g) (hS F g (by omega) hsep) B (hC F g B h_le_2249) a b hb com_102 h_loc_3150
    have ht := hT F g a b hb hx
    rw [hg] at ht
    push_cast at key
    have : 0 ≤ ((n : ℝ) - 1 - δ) * A * (w_arith.translated_modular_norm.number_field_log_bound F + B) := by positivity
    linarith
  · have h2 : ((n : ℝ) - 1 - δ) * AbcStatement_1.ht ((a : F) / b) ≤ ((n : ℝ) - 1 - δ) * (A * (w_arith.translated_modular_norm.number_field_log_bound F + B)) :=
      mul_le_mul_of_nonneg_left (le_of_lt (not_le.mp h_loc_3150)) hn'
    have := hz g ((a : F) / b)
    linarith

theorem polynomial_prime_sieve_of_density (hH : number_field_degree_condition_3) (hS : polynomial_zero_condition_2) (hC : number_field_polynomial_solution_condition)
    (hE : number_field_height_condition_13) (hT : number_field_polynomial_degree_condition_1) (hR : number_field_polynomial_specialization_condition) (hQ : number_field_polynomial_condition_2) (analytic_condition_12 : prime_polynomial_condition_8) (h3 : prime_polynomial_condition_10)
    (hW : sieve_count_bound) (hD : prime_value_density_limit) (hA : prime_reduction_criterion) (h_arg_12415 : squarefree_value_condition) {f : ℤ[X]}
    (hsep : (f.map (Int.castRingHom ℚ)).Separable) (hr : 1 ≤ f.natDegree) {A : ℝ}
    (hF : w_arith.ridout_form_condition.prime_ideal_bound_condition_2 1 (3 * f.natDegree + 1) (1 / 4) A) :
    ∃ c : ℝ, (avoids_prime_squares_on_units f → 0 < c) ∧ Filter.Tendsto (polynomial_value_size f) Filter.atTop (nhds c) ∧
      Filter.Tendsto (fun X : ℕ => (prime_value_count f X : ℝ) * Real.log X / X) Filter.atTop (nhds c) := by
  obtain ⟨c, h1, h2⟩ := hD h_arg_12415 f _ hsep hr (by unfold prime_polynomial_real_bound_1; positivity) (projective_height_bound_1.h_arg_12898 hr)
    (separable_polynomial_sieve hH hS hC hE hT hR hQ analytic_condition_12 h3 hW hsep hr hF)
  refine ⟨c, fun hl => ?_, h1, h2⟩
  obtain ⟨c₀, hc₀, hle⟩ := hA f hsep hr hl
  have hpos : ∀ z, 0 < ((primorial_sq z).totient : ℝ) := fun z => by
    have : 0 < primorial_sq z := pow_pos (primorial_pos z) 2
    exact_mod_cast Nat.totient_pos.mpr this
  have has_independent_restrictions : ∀ z, c₀ ≤ polynomial_value_size f z := fun z => by
    unfold polynomial_value_size
    rw [le_div_iff₀ (hpos z)]
    exact hle z
  exact lt_of_lt_of_le hc₀ (ge_of_tendsto' h1 has_independent_restrictions)

end w_arith.FinitePolynomialEstimates
