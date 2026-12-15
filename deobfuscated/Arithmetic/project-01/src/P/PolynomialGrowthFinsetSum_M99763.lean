import P.PolynomialGrowthBoundMono_M87434
import P.LocalLogHeightSumBound_M37283

namespace w_arith.AllDegreesForm_1
open NumberField Module MvPolynomial

private theorem polynomial_growth_finset_sum (hA : polynomial_growth_bound_mono) {r k : ℕ} {ℓ B : ℝ} {ι : Type}
    (u : Finset ι) (f : ι → MvPolynomial (Fin r) ℤ) (hf : ∀ j ∈ u, integral_polynomial_growth_condition ℓ k (f j) B) :
    integral_polynomial_growth_condition ℓ k (∑ j ∈ u, f j) (u.card * B) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using (hA r k k ℓ 0 0).1
  | insert a u ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_succ, add_mul, one_mul,
      add_comm ((u.card : ℝ) * B) B]
    exact (hA r k k ℓ B (u.card * B)).2.2.1 _ _ (hf a (Finset.mem_insert_self a u))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private theorem exists_exponential_discriminant_bound {F : Type} [Field F] [NumberField F] {r : ℕ} {s : Fin r → 𝓞 F}
    {ℓ Λ : ℝ} (hP : BoundedIntegralFrame s ℓ Λ) (hr : 0 < r) :
    8 * (finrank ℚ F : ℝ) ^ 2 ≤ Real.exp Λ ∧ independence_constant F ≤ Real.exp Λ ∧
      independence_constant F * Real.exp (log_discriminant F) ≤ Real.exp Λ ∧ Real.exp ℓ ≤ Real.exp Λ ∧
      Real.exp r ≤ Real.exp Λ := by
  obtain ⟨h_ne_zero_134, h_loc_7648, hsize⟩ := hP.size
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hL : 0 ≤ log_discriminant F := div_nonneg (Real.log_nonneg hD) (Nat.cast_nonneg _)
  have hme_113 : 1 ≤ Real.exp (log_discriminant F) := Real.one_le_exp hL
  have hS : 1 ≤ independence_constant F := Real.one_le_exp (by positivity)
  have torsion_points_modular_matrix_property : 2 ≤ Real.exp r := by linarith [Real.add_one_le_exp (r : ℝ)]
  have has_deriv_at_linear_mul_difference : 1 ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ exists_normalized_moment_derivative
  have hc : 0 < 3 * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (log_discriminant F)) := by positivity
  have h_loc_3471 : 3 * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (log_discriminant F)) *
      Real.exp (log_discriminant F) * independence_constant F * Real.exp r ≤ Real.exp Λ := by
    have h := Real.exp_le_exp.2 hsize
    rwa [Real.exp_add, Real.exp_add, matrix_height_constant, Real.exp_add, degree_exponential_bound, Real.exp_log hc,
      Real.exp_log (by linarith)] at h
  have hde : 1 ≤ (finrank ℚ F : ℝ) ^ 2 * Real.exp (log_discriminant F) :=
    one_le_mul_of_one_le_of_one_le has_deriv_at_linear_mul_difference hme_113
  have h_loc_3728 : 1 ≤ Real.exp (log_discriminant F) * independence_constant F := one_le_mul_of_one_le_of_one_le hme_113 hS
  have special_linear : independence_constant F * Real.exp (log_discriminant F) ≤ Real.exp Λ := by
    calc independence_constant F * Real.exp (log_discriminant F)
        ≤ (6 * ((finrank ℚ F : ℝ) ^ 2 * Real.exp (log_discriminant F)) * Real.exp r) *
          (independence_constant F * Real.exp (log_discriminant F)) :=
          le_mul_of_one_le_left (by positivity) (by nlinarith)
      _ = _ := by ring
      _ ≤ _ := h_loc_3471
  refine ⟨?_, ?_, special_linear, Real.exp_le_exp.2 (by nlinarith), ?_⟩
  · calc 8 * (finrank ℚ F : ℝ) ^ 2
        ≤ (6 * (Real.exp (log_discriminant F) * (Real.exp (log_discriminant F) * independence_constant F)) *
          Real.exp r) * (finrank ℚ F : ℝ) ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have h1 : 1 ≤ Real.exp (log_discriminant F) * (Real.exp (log_discriminant F) * independence_constant F) :=
            one_le_mul_of_one_le_of_one_le hme_113 h_loc_3728
          nlinarith
      _ = _ := by ring
      _ ≤ _ := h_loc_3471
  · nlinarith
  · calc Real.exp r
        ≤ (6 * ((finrank ℚ F : ℝ) ^ 2 * Real.exp (log_discriminant F)) *
          (Real.exp (log_discriminant F) * independence_constant F)) * Real.exp r :=
          le_mul_of_one_le_left (by positivity) (by nlinarith)
      _ = _ := by ring
      _ ≤ _ := h_loc_3471

theorem integer_ring_polynomial_property : weighted_polynomial_height_condition := by
  intro hT blo_104 hA hN hV F _ _ r s ℓ Λ δ hP hδ h_le_5794 i
  obtain ⟨ω, hω⟩ := number_field_prime_condition_holds_6 F
  obtain ⟨ω', -, hsum, hmul, h_arg_3537, hdiff⟩ := hT F ω hω
  choose z hz using hdiff δ hδ
  obtain ⟨h_le_7098, h_mem_1776, special_linear, h_arg_11527, h_loc_23715⟩ := exists_exponential_discriminant_bound hP i.pos
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have lift : ∀ x : 𝓞 F, ∃ P : MvPolynomial (Fin r) ℤ,
      integral_polynomial_growth_condition ℓ 1 P (8 * (finrank ℚ F : ℝ) ^ 2 * house (x : F) + Real.exp (2 * Λ)) ∧
        aeval s P = x := by
    intro x
    obtain ⟨c, hc, hw⟩ := hV F r s ℓ Λ hP x
    obtain ⟨P, hP1, hP2⟩ := (hN F r 1 1 1 s ℓ _ 0 hP.norm_embedding_le_mul_height_of_ne_zero).2.2 c hw
    exact ⟨P, hP1, hP2.trans hc⟩
  choose Ω h_mem_2487 h_arg_4268 using fun j => lift (ω j)
  choose to_laurent_series h_loc_23182 h_arg_2743 using fun j => lift (z j)
  have h1 : ∀ j, s i * aeval s (Ω j) =
      ∑ k, ((ω.repr (s i * ω j) k : ℤ) : 𝓞 F) * aeval s (Ω k) := by
    intro j
    simp only [h_arg_4268]
    conv_lhs => rw [← ω.sum_repr (s i * ω j)]
    simp only [zsmul_eq_mul]
  have h2 : ∀ k, s i * aeval s (to_laurent_series k) =
      ∑ j, ((ω.repr (s i * ω j) k : ℤ) : 𝓞 F) * aeval s (to_laurent_series j) := by
    intro k
    simp only [h_arg_2743]
    apply RingOfIntegers.ext
    simp only [RingOfIntegers.coe_eq_algebraMap, map_mul, map_sum, map_intCast] at hz hmul ⊢
    rw [hz k, mul_left_comm, hmul (s i) k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hz j]
    ring
  have h3 : ∑ j, aeval s (Ω j) * aeval s (to_laurent_series j) = δ := by
    simp only [h_arg_4268, h_arg_2743]
    apply RingOfIntegers.ext
    push_cast
    simp_rw [hz]
    calc ∑ j, ((ω j : 𝓞 F) : F) * ((δ : F) * ω' j)
        = (δ : F) * ∑ j, ((ω j : 𝓞 F) : F) * ω' j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = δ := by rw [hsum, mul_one]
  refine ⟨_, blo_104 F r _ s i (fun j k => ω.repr (s i * ω j) k) Ω to_laurent_series δ h1 h2 h3, ?_⟩
  set E := Real.exp Λ with hE
  have h_loc_24171 : 8 ≤ E := by nlinarith
  have number_field_polynomial_4 : 1 ≤ E := by linarith
  have h_loc_4519 : (finrank ℚ F : ℝ) ≤ E := by nlinarith
  have double_block_equiv_1 : Real.exp (2 * Λ) = E ^ 2 := by
    rw [hE, ← Real.exp_nat_mul]
    norm_num
  have h_loc_8860 : ∀ k : ℕ, Real.exp (k * r) ≤ E ^ k := fun k => by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le h_loc_23715 k
  have exists_square_parameter_configuration : ∀ (c : ℝ) (n : ℕ), c ≤ E → c * E ^ n ≤ E ^ (n + 1) := fun c n h => by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right h (by positivity)
  have mono : ∀ (k k' : ℕ) (B B' : ℝ) (P : MvPolynomial (Fin r) ℤ), k ≤ k' → B ≤ B' →
      integral_polynomial_growth_condition ℓ k P B → integral_polynomial_growth_condition ℓ k' P B' :=
    fun k k' B B' P hk hB h => (hA r k k' ℓ B B').2.2.2.2 P hk hB h
  have h_le_2194 : ∀ j, house ((ω j : 𝓞 F) : F) ≤ E := fun j => (hω.norm_embedding_le_mul_height_of_ne_zero j).trans special_linear
  have h_loc_9044 : ∀ j, house ((z j : 𝓞 F) : F) ≤ 2 * E ^ 2 := by
    intro j
    rw [hz j]
    calc house ((δ : F) * ω' j) ≤ house (δ : F) * house (ω' j) := house_mul_le _ _
      _ ≤ E * (2 * E) :=
          mul_le_mul h_le_5794 (by linarith [h_arg_3537 j]) (house_nonneg _) (Real.exp_pos _).le
      _ = 2 * E ^ 2 := by ring
  have ht : ∀ j k, |((ω.repr (s i * ω j) k : ℤ) : ℝ)| ≤ E ^ 3 := by
    intro j k
    have hh : house (((s i * ω j : 𝓞 F)) : F) ≤ E * E := by
      calc house (((s i * ω j : 𝓞 F)) : F)
          = house (((s i : 𝓞 F) : F) * ((ω j : 𝓞 F) : F)) := by norm_cast
        _ ≤ house ((s i : 𝓞 F) : F) * house ((ω j : 𝓞 F) : F) := house_mul_le _ _
        _ ≤ E * E := mul_le_mul ((hP.norm_embedding_le_mul_height_of_ne_zero i).trans h_arg_11527) (h_le_2194 j) (house_nonneg _)
            (Real.exp_pos _).le
    calc _ ≤ independence_constant F * house (((s i * ω j : 𝓞 F)) : F) := hω.abs_repr_le_mul_house _ k
      _ ≤ E * (E * E) := mul_le_mul h_mem_1776 hh (house_nonneg _) (Real.exp_pos _).le
      _ = E ^ 3 := by ring
  have h_loc_15731 : ∀ j, integral_polynomial_growth_condition ℓ 1 (Ω j) (E ^ 3) := fun j => mono 1 1 _ _ _ le_rfl (by
      rw [double_block_equiv_1]
      have := mul_le_mul h_le_7098 (h_le_2194 j) (house_nonneg _) (by positivity)
      have : 2 * E ^ 2 ≤ E ^ 3 := exists_square_parameter_configuration 2 2 (by linarith)
      linarith) (h_mem_2487 j)
  have exponential_coordinates : ∀ j, integral_polynomial_growth_condition ℓ 1 (to_laurent_series j) (E ^ 4) := fun j => mono 1 1 _ _ _ le_rfl (by
      rw [double_block_equiv_1]
      have := mul_le_mul h_le_7098 (h_loc_9044 j) (house_nonneg _) (by positivity)
      have : 3 * E ^ 3 ≤ E ^ 4 := exists_square_parameter_configuration 3 3 (by linarith)
      have : E ^ 2 ≤ E ^ 3 := pow_le_pow_right₀ number_field_polynomial_4 (by norm_num)
      linarith) (h_loc_23182 j)
  have hX : integral_polynomial_growth_condition ℓ 1 (X i : MvPolynomial (Fin r) ℤ) E :=
    mono 1 1 _ _ _ le_rfl h_arg_11527 ((hA r 1 1 ℓ 0 0).2.1 i)
  have h_loc_14586 : ∀ j, integral_polynomial_growth_condition ℓ 2 (X i * Ω j) (E ^ 5) := fun j =>
    mono _ 2 _ _ _ le_rfl (by
      have := mul_le_mul_of_nonneg_right (h_loc_8860 1) (by positivity : (0 : ℝ) ≤ E * E ^ 3)
      linarith) ((hN F r 1 1 1 s ℓ E (E ^ 3) hP.norm_embedding_le_mul_height_of_ne_zero).2.1 _ _ hX (h_loc_15731 j))
  have h_loc_1509 : ∀ j, integral_polynomial_growth_condition ℓ 2 (∑ k, C (ω.repr (s i * ω j) k) * Ω k) (E ^ 7) := fun j =>
    mono 2 2 _ _ _ le_rfl (by
      rw [Finset.card_univ, Fintype.card_fin]
      exact exists_square_parameter_configuration _ 6 h_loc_4519) (polynomial_growth_finset_sum hA Finset.univ _ fun k _ =>
        mono 1 2 _ _ _ (by norm_num) (by
          have := mul_le_mul_of_nonneg_right (ht j k) (by positivity : (0 : ℝ) ≤ E ^ 3)
          linarith) ((hA r 1 1 ℓ (E ^ 3) 0).2.2.2.1 (Ω k) _ (h_loc_15731 k)))
  have hκ : ∀ j, integral_polynomial_growth_condition ℓ 2 (X i * Ω j - ∑ k, C (ω.repr (s i * ω j) k) * Ω k) (E ^ 8) := by
    intro j
    have hneg := (hA r 2 2 ℓ (E ^ 7) 0).2.2.2.1 _ (-1) (h_loc_1509 j)
    have log_height_add_le_of_finrank_le := (hA r 2 2 ℓ (E ^ 5) _).2.2.1 _ _ (h_loc_14586 j) hneg
    rw [map_neg, map_one, neg_one_mul, ← sub_eq_add_neg] at log_height_add_le_of_finrank_le
    refine mono 2 2 _ _ _ le_rfl ?_ log_height_add_le_of_finrank_le
    have : 2 * E ^ 7 ≤ E ^ 8 := exists_square_parameter_configuration 2 7 (by linarith)
    have : E ^ 5 ≤ E ^ 7 := pow_le_pow_right₀ number_field_polynomial_4 (by norm_num)
    norm_num
    linarith
  have h_le_6337 : ∀ j, integral_polynomial_growth_condition ℓ 3 ((X i * Ω j - ∑ k, C (ω.repr (s i * ω j) k) * Ω k) * to_laurent_series j)
      (E ^ 14) := fun j =>
    mono _ 3 _ _ _ le_rfl (by
      have := mul_le_mul_of_nonneg_right (h_loc_8860 2) (by positivity : (0 : ℝ) ≤ E ^ 8 * E ^ 4)
      linarith) ((hN F r 2 1 1 s ℓ (E ^ 8) (E ^ 4) hP.norm_embedding_le_mul_height_of_ne_zero).2.1 _ _ (hκ j) (exponential_coordinates j))
  refine mono 3 4 _ _ _ (by norm_num) ?_ (polynomial_growth_finset_sum hA Finset.univ _ fun j _ => h_le_6337 j)
  rw [Finset.card_univ, Fintype.card_fin,
    show (40 : ℝ) * Λ = ((40 : ℕ) : ℝ) * Λ by norm_num, Real.exp_nat_mul]
  exact (exists_square_parameter_configuration _ 14 h_loc_4519).trans (pow_le_pow_right₀ number_field_polynomial_4 (by norm_num))

end w_arith.AllDegreesForm_1
