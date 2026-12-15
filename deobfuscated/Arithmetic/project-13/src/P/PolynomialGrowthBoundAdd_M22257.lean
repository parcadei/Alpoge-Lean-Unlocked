import P.ExistsGluedResidueData_M97681
import P.IdealEstimateLinearIndependence_M77753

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

noncomputable section
namespace w_arith.AllDegreesForm_1
open NumberField MvPolynomial

private theorem coeff_mul_of_degree_one {σ R : Type*} [CommRing R] {μ : σ →₀ ℕ}
    (hμ : μ.degree = 1) (p q : MvPolynomial σ R) :
    (p * q).coeff μ = p.coeff 0 * q.coeff μ + p.coeff μ * q.coeff 0 := by
  classical
  have h0 : μ ≠ 0 := by rintro rfl; simp at hμ
  have hanti : Finset.HasAntidiagonal.antidiagonal μ = {(0, μ), (μ, 0)} := by
    ext ⟨a, b⟩
    simp only [Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq]
    constructor
    · rintro rfl
      rw [map_add] at hμ
      rcases (by omega : a.degree = 0 ∨ b.degree = 0) with h | h
      · rw [Finsupp.degree_eq_zero_iff] at h; subst h; simp
      · rw [Finsupp.degree_eq_zero_iff] at h; subst h; simp
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  rw [coeff_mul, hanti, Finset.sum_pair (by simp [Ne.symm h0])]

private theorem constant_coeff_translate {σ R : Type*} [CommRing R] (s : σ → R)
    (P : MvPolynomial σ ℤ) : constantCoeff (aeval (fun i => C (s i) + X i) P) = aeval s P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem number_field_evaluation_result : number_field_polynomial_condition_55 := by
  intro F _ _ r n s i t ω L δ hω hL hδ μ hμ
  have adj_101 : ∀ P : MvPolynomial (Fin r) ℤ, (taylor_hom_subst s P).coeff 0 = aeval s P := fun P => by
    exact constant_coeff_translate s P
  have h_loc_8506 : ∀ j, aeval s (X i * ω j - ∑ k, C (t j k) * ω k) = 0 := fun j => by
    simp [hω j]
  have hsum : taylor_hom_subst s (∑ j, (X i * ω j - ∑ k, C (t j k) * ω k) * L j) =
      ∑ j, taylor_hom_subst s (X i * ω j - ∑ k, C (t j k) * ω k) * taylor_hom_subst s (L j) := by
    simp only [taylor_hom_subst, map_sum, map_mul]
  rw [hsum]
  rcases (by omega : μ.degree = 0 ∨ μ.degree = 1) with h | h
  · rw [Finsupp.degree_eq_zero_iff] at h
    subst h
    simp only [← constantCoeff_eq, map_sum, map_mul, constantCoeff_X, mul_zero]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [constantCoeff_eq, adj_101, h_loc_8506, zero_mul]
  · simp only [coeff_sum, coeff_mul_of_degree_one h, adj_101, h_loc_8506, zero_mul, zero_add]
    have hμ0 : (0 : Fin r →₀ ℕ) ≠ μ := by rintro rfl; simp at h
    have coefficient_linear_map_3 : ∀ j, (taylor_hom_subst s (X i * ω j - ∑ k, C (t j k) * ω k)).coeff μ =
        (if Finsupp.single i 1 = μ then aeval s (ω j) else 0) +
          s i * (taylor_hom_subst s (ω j)).coeff μ - ∑ k, (t j k : 𝓞 F) * (taylor_hom_subst s (ω k)).coeff μ := by
      intro j
      have e : taylor_hom_subst s (X i * ω j - ∑ k, C (t j k) * ω k) =
          (C (s i) + X i) * taylor_hom_subst s (ω j) - ∑ k, C (t j k : 𝓞 F) * taylor_hom_subst s (ω k) := by
        simp [taylor_hom_subst]
      rw [e, coeff_sub, coeff_mul_of_degree_one h, coeff_sum]
      simp only [coeff_C_mul]
      simp [coeff_C, coeff_X, hμ0, adj_101]
      ring
    have hr : (C δ : MvPolynomial (Fin r) (𝓞 F)).coeff 0 *
          (X i : MvPolynomial (Fin r) (𝓞 F)).coeff μ +
        (C δ : MvPolynomial (Fin r) (𝓞 F)).coeff μ *
          (X i : MvPolynomial (Fin r) (𝓞 F)).coeff 0 =
        if Finsupp.single i 1 = μ then δ else 0 := by
      simp [coeff_C, coeff_X, hμ0]
    have key : ∑ j, (s i * (taylor_hom_subst s (ω j)).coeff μ -
        ∑ k, (t j k : 𝓞 F) * (taylor_hom_subst s (ω k)).coeff μ) * aeval s (L j) = 0 := by
      have e : ∀ j, (s i * (taylor_hom_subst s (ω j)).coeff μ -
          ∑ k, (t j k : 𝓞 F) * (taylor_hom_subst s (ω k)).coeff μ) * aeval s (L j) =
          (∑ k, (t k j : 𝓞 F) * aeval s (L k)) * (taylor_hom_subst s (ω j)).coeff μ -
            ∑ k, (t j k : 𝓞 F) * (taylor_hom_subst s (ω k)).coeff μ * aeval s (L j) := by
        intro j
        rw [← hL j]
        simp only [sub_mul, Finset.sum_mul]
        ring
      rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_sub_distrib, sub_eq_zero]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    have hsplit : ∀ j, ((if Finsupp.single i 1 = μ then aeval s (ω j) else 0) +
        s i * (taylor_hom_subst s (ω j)).coeff μ - ∑ k, (t j k : 𝓞 F) * (taylor_hom_subst s (ω k)).coeff μ) *
          aeval s (L j) = (if Finsupp.single i 1 = μ then aeval s (ω j) else 0) * aeval s (L j) +
        (s i * (taylor_hom_subst s (ω j)).coeff μ -
          ∑ k, (t j k : 𝓞 F) * (taylor_hom_subst s (ω k)).coeff μ) * aeval s (L j) := fun j => by ring
    rw [Finset.sum_congr rfl fun j _ => by rw [coefficient_linear_map_3 j, hsplit j], Finset.sum_add_distrib, key,
      add_zero, hr]
    by_cases hi : Finsupp.single i 1 = μ <;> simp [hi, hδ]

theorem number_field_coefficient_property : number_field_polynomial_condition_55 := number_field_evaluation_result

end w_arith.AllDegreesForm_1

end

noncomputable section
namespace w_arith.AllDegreesForm_1
open MvPolynomial

private lemma polynomial_growth_zero {r : ℕ} (ℓ : ℝ) (k : ℕ) :
    integral_polynomial_growth_condition ℓ k (0 : MvPolynomial (Fin r) ℤ) 0 := by
  refine ⟨fun i => by simp [degreeOf_zero], fun μ => by simp⟩

private lemma polynomial_growth_bound_variable {r : ℕ} (ℓ : ℝ) (i : Fin r) :
    integral_polynomial_growth_condition ℓ 1 (X i : MvPolynomial (Fin r) ℤ) (Real.exp ℓ) := by
  classical
  refine ⟨fun j => ?_, fun μ => ?_⟩
  · rw [degreeOf_X]
    split_ifs <;> simp
  · rw [coeff_X]
    split_ifs with h
    · subst h
      simp [Finsupp.degree_single]
    · simpa using (Real.exp_pos ℓ).le

private lemma polynomial_growth_bound_add {r : ℕ} {ℓ B B' : ℝ} {k : ℕ} {P Q : MvPolynomial (Fin r) ℤ}
    (hP : integral_polynomial_growth_condition ℓ k P B) (hQ : integral_polynomial_growth_condition ℓ k Q B') : integral_polynomial_growth_condition ℓ k (P + Q) (B + B') := by
  refine ⟨fun i => (degreeOf_add_le i P Q).trans (max_le (hP.1 i) (hQ.1 i)), fun μ => ?_⟩
  have hw : 0 ≤ Real.exp (ℓ * μ.degree) := (Real.exp_pos _).le
  calc |((P + Q).coeff μ : ℝ)| * Real.exp (ℓ * μ.degree)
      ≤ (|(P.coeff μ : ℝ)| + |(Q.coeff μ : ℝ)|) * Real.exp (ℓ * μ.degree) := by
        rw [show ((P + Q).coeff μ : ℝ) = P.coeff μ + Q.coeff μ by simp]
        exact mul_le_mul_of_nonneg_right (abs_add_le _ _) hw
    _ = |(P.coeff μ : ℝ)| * Real.exp (ℓ * μ.degree) +
          |(Q.coeff μ : ℝ)| * Real.exp (ℓ * μ.degree) := add_mul _ _ _
    _ ≤ B + B' := add_le_add (hP.2 μ) (hQ.2 μ)

private lemma polynomial_growth_bound_const_mul {r : ℕ} {ℓ B : ℝ} {k : ℕ} {P : MvPolynomial (Fin r) ℤ} (n : ℤ)
    (hP : integral_polynomial_growth_condition ℓ k P B) : integral_polynomial_growth_condition ℓ k (C n * P) (|(n : ℝ)| * B) := by
  refine ⟨fun i => (degreeOf_C_mul_le P i n).trans (hP.1 i), fun μ => ?_⟩
  rw [coeff_C_mul, Int.cast_mul, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hP.2 μ) (abs_nonneg _)

private lemma polynomial_growth_mono {r : ℕ} {ℓ B B' : ℝ} {k k' : ℕ} {P : MvPolynomial (Fin r) ℤ}
    (hk : k ≤ k') (hB : B ≤ B') (hP : integral_polynomial_growth_condition ℓ k P B) : integral_polynomial_growth_condition ℓ k' P B' :=
  ⟨fun i => (hP.1 i).trans hk, fun μ => (hP.2 μ).trans hB⟩

theorem arithmetic_polynomial_condition_holds_13 : polynomial_growth_bound_mono := fun _ _ _ ℓ _ _ =>
  ⟨polynomial_growth_zero ℓ _, polynomial_growth_bound_variable ℓ, fun _ _ hP hQ => polynomial_growth_bound_add hP hQ,
    fun _ n hP => polynomial_growth_bound_const_mul n hP, fun _ hk hB hP => polynomial_growth_mono hk hB hP⟩

theorem polynomial_specialization_estimate_1 : polynomial_growth_bound_mono := arithmetic_polynomial_condition_holds_13

end w_arith.AllDegreesForm_1

end

namespace w_arith.AllDegreesForm_1
open Polynomial

private theorem exists_polynomial_maximal_ideal_generators {A : Type} [CommRing A] [IsJacobsonRing A] {n : ℕ}
    (h : ∀ M : Ideal A, M.IsMaximal → ∃ g : Fin (n + 1) → A, Ideal.span (Set.range g) = M)
    (N : Ideal A[X]) (hN : N.IsMaximal) :
    ∃ g : Fin (n + 2) → A[X], Ideal.span (Set.range g) = N := by
  have hM : (N.comap (C : A →+* A[X])).IsMaximal :=
    _root_.Polynomial.isMaximal_comap_C_of_isJacobsonRing N
  obtain ⟨g, hg⟩ := h _ hM
  let _ : Field (A ⧸ N.comap (C : A →+* A[X])) := Ideal.Quotient.field _
  let φ : A[X] →+* (A ⧸ N.comap (C : A →+* A[X]))[X] := mapRingHom (Ideal.Quotient.mk _)
  have hφ : Function.Surjective φ := map_surjective _ Ideal.Quotient.mk_surjective
  obtain ⟨q, hq⟩ := (IsPrincipalIdealRing.principal (N.map φ)).principal
  obtain ⟨f, rfl⟩ := hφ q
  have exists_det_difference_representation : RingHom.ker φ ≤ Ideal.span (Set.range (C ∘ g)) := by
    intro x hx
    rw [Set.range_comp, ← Ideal.map_span, hg]
    refine Ideal.mem_map_C_iff.2 fun k => ?_
    rw [RingHom.mem_ker] at hx
    have hk := congrArg (fun y => Polynomial.coeff y k) hx
    simpa [φ, Ideal.Quotient.eq_zero_iff_mem] using hk
  have h_le_1955 : Ideal.span (Set.range (C ∘ g)) ≤ N := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    have hi : g i ∈ N.comap (C : A →+* A[X]) := hg ▸ Ideal.subset_span ⟨i, rfl⟩
    exact hi
  have hfN : f ∈ N := by
    have hf : φ f ∈ N.map φ := by rw [hq]; exact Submodule.mem_span_singleton_self _
    rw [← Ideal.mem_comap, Ideal.comap_map_of_surjective _ hφ] at hf
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hf
    exact N.add_mem hy (h_le_1955 (exists_det_difference_representation hz))
  refine ⟨Fin.cons f (C ∘ g), ?_⟩
  rw [Fin.range_cons, Ideal.span_insert]
  apply le_antisymm
  · refine sup_le ?_ h_le_1955
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact hfN
  · intro x hx
    have h_loc_20884 : φ x ∈ N.map φ := Ideal.mem_map_of_mem φ hx
    rw [hq] at h_loc_20884
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h_loc_20884
    obtain ⟨c', rfl⟩ := hφ c
    have hdiff : x - c' * f ∈ RingHom.ker φ := by
      rw [RingHom.mem_ker, map_sub, map_mul, ← smul_eq_mul, hc, sub_self]
    rw [show x = c' * f + (x - c' * f) by ring]
    exact Submodule.add_mem_sup (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self f))
      (exists_det_difference_representation hdiff)

private theorem is_jacobson_ring_int_1 : IsJacobsonRing ℤ := by
  refine isJacobsonRing_iff_prime_eq.2 fun P hP => ?_
  by_cases h : P = ⊥
  · subst h
    refine le_antisymm (fun x hx => ?_) bot_le
    have hu := Ideal.mem_jacobson_bot.1 hx x
    rw [Ideal.mem_bot]
    rcases Int.isUnit_iff.1 hu with h1 | h1 <;> nlinarith
  · have : P.IsMaximal := _root_.IsPrime.to_maximal_ideal h
    exact Ideal.jacobson_eq_self_of_isMaximal

private theorem exists_mv_polynomial_maximal_ideal_generators (r : ℕ) (M : Ideal (MvPolynomial (Fin r) ℤ))
    (hM : M.IsMaximal) :
    ∃ g : Fin (r + 1) → MvPolynomial (Fin r) ℤ, Ideal.span (Set.range g) = M := by
  induction r with
  | zero =>
    have : IsPrincipalIdealRing (MvPolynomial (Fin 0) ℤ) :=
      IsPrincipalIdealRing.of_surjective (MvPolynomial.C : ℤ →+* MvPolynomial (Fin 0) ℤ)
        (MvPolynomial.C_surjective (Fin 0))
    obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal M).principal
    exact ⟨fun _ => a, by rw [Set.range_const, ha]⟩
  | succ n ih =>
    have := is_jacobson_ring_int_1
    let e := (MvPolynomial.finSuccEquiv ℤ n).toRingEquiv
    have hN : (M.comap e.symm).IsMaximal := Ideal.comap_isMaximal_of_surjective _ e.symm.surjective
    obtain ⟨g, hg⟩ := exists_polynomial_maximal_ideal_generators ih _ hN
    refine ⟨fun i => e.symm (g i), ?_⟩
    rw [show Set.range (fun i => e.symm (g i)) = e.symm '' Set.range g from Set.range_comp _ _,
      ← Ideal.map_span, hg, Ideal.map_comap_of_surjective _ e.symm.surjective]

theorem arithmetic_specialization_condition_holds_1 : maximal_ideal_generators_of_mem_prime :=
  fun r M _ hM _ _ => exists_mv_polynomial_maximal_ideal_generators r M hM

end w_arith.AllDegreesForm_1
