module
public import P.FinitePolynomialSystemEstimate_M95529

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1.IntegralIntermediateField_2
open Polynomial IntermediateField Module Finset

variable {k K : Type} [Field k] [Field K] [Algebra k K] {ι : Type} [Fintype ι]

theorem differential_basis_condition.lattice_polynomial_combination
    (hK : ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x)
    {t : K} (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ K]
    (hcard : Fintype.card ι = finrank k⟮t⟯ K) {ω : ι → K} (stable_subspace_of_commuting_span : differential_basis_condition k t ω)
    (c : ι → k[X]) {D : ℕ}
    (h : IsIntegral (Algebra.adjoin k {t⁻¹}) ((∑ l, aeval t (c l) * ω l) * t⁻¹ ^ D))
    (l : ι) (hl : c l ≠ 0) : (c l).natDegree + relative_function_degree k t (ω l) ≤ D := by
  classical
  have exc_101 := derivation_ne_zero_of_transcendental_1 ht
  have hω := stable_subspace_of_commuting_span.1
  obtain ⟨d, hd⟩ : ∃ d : ι → ℕ, d = fun l => relative_function_degree k t (ω l) := ⟨_, rfl⟩
  have hdl : ∀ l, relative_function_degree k t (ω l) = d l := fun l => by rw [hd]
  rw [hdl]
  by_contra hcon
  push Not at hcon
  let T := univ.filter fun l => c l ≠ 0
  obtain ⟨M, h_arg_5284⟩ : ∃ M, M = T.sup fun l => (c l).natDegree + d l := ⟨_, rfl⟩
  have h_loc_4601 : l ∈ T := mem_filter.2 ⟨mem_univ l, hl⟩
  have hM : ∀ l ∈ T, (c l).natDegree + d l ≤ M := fun l hl => by
    rw [h_arg_5284]
    exact le_sup (f := fun l => (c l).natDegree + d l) hl
  have h_loc_17611 : D < M := lt_of_lt_of_le hcon (hM l h_loc_4601)
  obtain ⟨l1, h_arg_11398, h_arg_11940⟩ := exists_mem_eq_sup T ⟨l, h_loc_4601⟩ fun l => (c l).natDegree + d l
  let S := T.filter fun l => (c l).natDegree + d l = M
  have h_mem_276 : l1 ∈ S := mem_filter.2 ⟨h_arg_11398, (h_arg_5284.trans h_arg_11940).symm⟩
  obtain ⟨analytic_at_of_local_condition, h_arg_6358, h_arg_10965⟩ := S.exists_max_image d ⟨l1, h_mem_276⟩
  have hS : ∀ l ∈ S, c l ≠ 0 ∧ (c l).natDegree + d l = M := fun l hl => by
    simp only [S, T, mem_filter] at hl
    exact ⟨hl.1.2, hl.2⟩
  let lc : ι → k := fun l => (c l).leadingCoeff
  let g : K := ∑ l, if l ∈ S then algebraMap k K (lc l) * t ^ (M - d l) * ω l else 0
  let r : ι → k[X] := fun l => c l - if l ∈ S then C (lc l) * X ^ (M - d l) else 0
  have hr : ∀ l, IsIntegral (Algebra.adjoin k {t⁻¹}) (aeval t (r l) * ω l * t⁻¹ ^ (M - 1)) := by
    intro l
    by_cases hr0 : r l = 0
    · rw [hr0, map_zero, zero_mul, zero_mul]
      exact isIntegral_zero
    refine scaled_product_integral_at_infinity exc_101 (hω.integral l) ?_
    rw [hdl]
    by_cases h_mem_1551 : l ∈ S
    · obtain ⟨hc0, hcM⟩ := hS l h_mem_1551
      have twisted_real_part_cosine_bound : r l = (c l).eraseLead := by
        simp only [r, h_mem_1551, ↓reduceIte]
        rw [show M - d l = (c l).natDegree by omega]
        exact sub_eq_of_eq_add (eraseLead_add_C_mul_X_pow (c l)).symm
      rcases eraseLead_natDegree_lt_or_eraseLead_eq_zero (c l) with hlt | h0
      · rw [twisted_real_part_cosine_bound]
        omega
      · exact absurd (twisted_real_part_cosine_bound.trans h0) hr0
    · have hrc : r l = c l := by simp [r, h_mem_1551]
      by_cases nonvanishing_on_closed_ball_of_frequently : c l = 0
      · exact absurd (hrc.trans nonvanishing_on_closed_ball_of_frequently) hr0
      have h_mem_2457 : l ∈ T := mem_filter.2 ⟨mem_univ l, nonvanishing_on_closed_ball_of_frequently⟩
      have eva_108 : (c l).natDegree + d l ≠ M := fun he => h_mem_1551 (mem_filter.2 ⟨h_mem_2457, he⟩)
      have := hM l h_mem_2457
      rw [hrc]
      omega
  have hsplit : ∑ l, aeval t (c l) * ω l = g + ∑ l, aeval t (r l) * ω l := by
    simp only [g, ← sum_add_distrib]
    refine sum_congr rfl fun l _ => ?_
    by_cases h_mem_1551 : l ∈ S
    · simp only [r, h_mem_1551, ↓reduceIte, map_sub, map_mul, aeval_C, map_pow, aeval_X]
      ring
    · simp [r, h_mem_1551]
  have hg : IsIntegral (Algebra.adjoin k {t⁻¹}) (g * t⁻¹ ^ (M - 1)) := by
    have h1 := integral_mul_inv_pow_mono h (show D ≤ M - 1 by omega)
    have h2 : IsIntegral (Algebra.adjoin k {t⁻¹}) ((∑ l, aeval t (r l) * ω l) * t⁻¹ ^ (M - 1)) := by
      rw [sum_mul]
      exact IsIntegral.sum _ fun l _ => hr l
    have has_independent_restrictions : g * t⁻¹ ^ (M - 1) = (∑ l, aeval t (c l) * ω l) * t⁻¹ ^ (M - 1) -
        (∑ l, aeval t (r l) * ω l) * t⁻¹ ^ (M - 1) := by
      rw [hsplit]
      ring
    rw [has_independent_restrictions]
    exact h1.sub h2
  have h_ne_zero_311 : lc analytic_at_of_local_condition ≠ 0 := leadingCoeff_ne_zero.2 (hS analytic_at_of_local_condition h_arg_6358).1
  let q : ι → k[X] := fun l => if l ∈ S then C (lc l / lc analytic_at_of_local_condition) * X ^ (d analytic_at_of_local_condition - d l) else 0
  let e : K := algebraMap k K 1 * ω analytic_at_of_local_condition + ∑ l ∈ univ.erase analytic_at_of_local_condition, aeval t (q l) * ω l
  have h_loc_10146 : IntegralThetaFamily k t (Function.update ω analytic_at_of_local_condition e) := hω.differential_sum_erase analytic_at_of_local_condition one_ne_zero q
  have h_le_6262 : d analytic_at_of_local_condition ≤ M := by
    have := (hS analytic_at_of_local_condition h_arg_6358).2
    omega
  have hM1 : 1 ≤ M := by omega
  have h_loc_24309 : algebraMap k K (lc analytic_at_of_local_condition) ≠ 0 := (map_ne_zero_iff _ (algebraMap k K).injective).2 h_ne_zero_311
  have he : e * (algebraMap k K (lc analytic_at_of_local_condition) * t ^ (M - d analytic_at_of_local_condition)) = g := by
    simp only [e, g, map_one, one_mul, add_mul, sum_mul]
    rw [← add_sum_erase _ _ (mem_univ analytic_at_of_local_condition)]
    simp only [h_arg_6358, ↓reduceIte]
    congr 1
    · ring
    · refine sum_congr rfl fun l _ => ?_
      by_cases h_mem_1551 : l ∈ S
      · have hle : d l ≤ d analytic_at_of_local_condition := h_arg_10965 l h_mem_1551
        simp only [q, h_mem_1551, ↓reduceIte, map_mul, aeval_C, map_pow, aeval_X, map_div₀]
        rw [show M - d l = (d analytic_at_of_local_condition - d l) + (M - d analytic_at_of_local_condition) by omega, pow_add]
        field_simp
      · simp [q, h_mem_1551]
  have hlo_102 : e * t * t⁻¹ ^ d analytic_at_of_local_condition = algebraMap k K (lc analytic_at_of_local_condition)⁻¹ * (g * t⁻¹ ^ (M - 1)) := by
    rw [← he, map_inv₀]
    obtain ⟨a, ha⟩ : ∃ a, M - d analytic_at_of_local_condition = a := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, M - 1 = b := ⟨_, rfl⟩
    have hab : a + d analytic_at_of_local_condition = b + 1 := by omega
    have h1 : ∀ n : ℕ, t ^ n * t⁻¹ ^ n = 1 := fun n => by
      rw [← mul_pow, mul_inv_cancel₀ exc_101, one_pow]
    have ten_101 : t * t⁻¹ ^ d analytic_at_of_local_condition = t ^ a * t⁻¹ ^ b := by
      calc t * t⁻¹ ^ d analytic_at_of_local_condition = t ^ (b + 1) * t⁻¹ ^ b * t⁻¹ ^ d analytic_at_of_local_condition := by
            rw [pow_succ, mul_comm (t ^ b) t, mul_assoc t, h1, mul_one]
        _ = t ^ a * t⁻¹ ^ b * (t ^ d analytic_at_of_local_condition * t⁻¹ ^ d analytic_at_of_local_condition) := by
            rw [← hab, pow_add]
            ring
        _ = t ^ a * t⁻¹ ^ b := by rw [h1, mul_one]
    rw [ha, hb, mul_assoc e t, ten_101]
    field_simp
  have hint : IsIntegral (Algebra.adjoin k {t⁻¹}) (e * t * t⁻¹ ^ d analytic_at_of_local_condition) := by
    rw [hlo_102]
    exact (integral_of_mem_adjoin_integral (Subalgebra.algebraMap_mem _ _)).mul hg
  have h_mem_1801 : IsIntegral (Algebra.adjoin k {t}) e := by
    simpa using h_loc_10146.integral analytic_at_of_local_condition
  have he0 : e ≠ 0 := by
    simpa using (h_loc_10146.integral_extension_map hcard).ne_zero analytic_at_of_local_condition
  rcases Nat.eq_zero_or_pos (d analytic_at_of_local_condition) with h0 | hpos
  · apply he0
    refine eq_zero_of_integral_at_both_ends hK ht h_mem_1801 ?_
    simpa [h0] using hint
  · have hle : relative_function_degree k t e ≤ d analytic_at_of_local_condition - 1 := by
      apply relative_degree_le_of_integral
      obtain ⟨j, hj⟩ : ∃ j, d analytic_at_of_local_condition = j + 1 := ⟨d analytic_at_of_local_condition - 1, by omega⟩
      have h_loc_24662 : e * t * t⁻¹ ^ d analytic_at_of_local_condition = e * t⁻¹ ^ (d analytic_at_of_local_condition - 1) := by
        rw [hj, pow_succ, Nat.add_sub_cancel]
        field_simp
      rw [← h_loc_24662]
      exact hint
    have hsum := stable_subspace_of_commuting_span.2 _ h_loc_10146
    simp only [hdl] at hsum
    have h_loc_12675 : ∑ l, relative_function_degree k t (Function.update ω analytic_at_of_local_condition e l) + d analytic_at_of_local_condition =
        ∑ l, d l + relative_function_degree k t e := by
      rw [← add_sum_erase _ _ (mem_univ analytic_at_of_local_condition), ← add_sum_erase _ _ (mem_univ analytic_at_of_local_condition)]
      have h_mem_588 : ∑ x ∈ univ.erase analytic_at_of_local_condition, relative_function_degree k t (Function.update ω analytic_at_of_local_condition e x) =
          ∑ x ∈ univ.erase analytic_at_of_local_condition, d x :=
        sum_congr rfl fun x hx => by rw [Function.update_of_ne (ne_of_mem_erase hx), hdl]
      rw [h_mem_588, Function.update_self]
      omega
    omega

end Corollaries_1.Curves_1.IntegralIntermediateField_2
