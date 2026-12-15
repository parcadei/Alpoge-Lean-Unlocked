import P.CombinedPowerEstimate_M91737

noncomputable section
namespace w_arith.IntegralPoints_1
open NumberField Polynomial IntermediateField Module
open PlaneModel_1 (Alg_100)

namespace ideal_factorization_condition_2
variable {F : Type} [Field F] [NumberField F]

theorem ht_add_le (x y : F) : AbcStatement_1.ht (x + y) ≤ 1 + AbcStatement_1.ht x + AbcStatement_1.ht y := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := Height.logHeight₁_add_le x y
  rw [totalWeight_eq_finrank F] at h
  have h2 : (finrank ℚ F : ℝ) * Real.log 2 ≤ finrank ℚ F :=
    mul_le_of_le_one_right hd.le (by linarith [Real.log_two_lt_d9])
  unfold AbcStatement_1.ht
  rw [add_assoc, ← add_div, add_div' _ _ _ hd.ne', div_le_div_iff_of_pos_right hd]
  linarith

theorem height_mul_le_2 (x y : F) : AbcStatement_1.ht (x * y) ≤ AbcStatement_1.ht x + AbcStatement_1.ht y := by
  unfold AbcStatement_1.ht
  rw [← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le x y) (Nat.cast_nonneg _)

theorem ht_nat_cast_le_log (e : ℕ) : AbcStatement_1.ht (e : F) ≤ Real.log e := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := Height.logHeight₁_sum_le (K := F) (Finset.range e) fun _ => 1
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Height.logHeight₁_one,
    mul_zero, add_zero, totalWeight_eq_finrank F] at h
  unfold AbcStatement_1.ht
  rw [div_le_iff₀ hd, mul_comm]
  exact h

theorem height_int_cast_le_log {n : ℤ} (hn : n ≠ 0) : AbcStatement_1.ht (n : F) ≤ Real.log (max 1 (house (n : ℚ))) := by
  have h : AbcStatement_1.ht (n : F) = AbcStatement_1.ht (n.natAbs : F) := by
    rcases Int.natAbs_eq n with h | h
    · conv_lhs => rw [h, Int.cast_natCast]
    · conv_lhs => rw [h, Int.cast_neg, Int.cast_natCast]
      unfold AbcStatement_1.ht
      rw [Height.logHeight₁_neg]
  rw [h, house_intCast]
  refine (ht_nat_cast_le_log _).trans (Real.log_le_log (by exact_mod_cast Int.natAbs_pos.2 hn) (le_max_of_le_right ?_))
  rw [Nat.cast_natAbs]

theorem combined_power_estimate {X Y : ℝ} (hX : 2 ≤ X) (hY : 1 ≤ Y) :
    2 * (X ^ 20 * Y) + 2 * X ^ 3 + X + 2 + 3 * (X ^ 150 * (X ^ 20 * (X ^ 20 * Y + 1) + 1)) ≤ X ^ 200 * Y := by
  have h1 : 1 ≤ X := by linarith
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ i : ℕ, i ≤ 190 → X ^ i ≤ X ^ 190 * Y := fun i hi =>
    (pow_le_pow_right₀ h1 hi).trans (le_mul_of_one_le_right (by positivity) hY)
  have a : X ^ 20 * Y ≤ X ^ 190 * Y := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 (by norm_num)) (by linarith)
  have b : 2 ^ 10 * (X ^ 190 * Y) ≤ X ^ 10 * (X ^ 190 * Y) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hX 10) (by positivity)
  have c : X ^ 150 * (X ^ 20 * (X ^ 20 * Y + 1) + 1) = X ^ 190 * Y + X ^ 170 + X ^ 150 := by ring
  have d : X ^ 200 * Y = X ^ 10 * (X ^ 190 * Y) := by ring
  have e := exists_uniform_valuation_bound_of_is_algebraic 1 (by norm_num)
  rw [pow_one] at e
  rw [c, d]
  linarith [exists_uniform_valuation_bound_of_is_algebraic 3 (by norm_num), exists_uniform_valuation_bound_of_is_algebraic 170 (by norm_num), exists_uniform_valuation_bound_of_is_algebraic 150 (by norm_num)]

end ideal_factorization_condition_2

open ideal_factorization_condition_2 in
theorem ideal_factorization_condition_holds : ideal_factorization_condition_2 := by
  intro hS hF hP δ H f Ω _ _ x y hf hgen hg
  obtain ⟨M, C₀, κ, a₀, hκ, ha₀, log_height_le_of_size_bound, ht, hM, h_le_3987, -⟩ := hS δ ℚ (algebraMap ℚ Alg_100)
    (MvPolynomial.map (Int.castRingHom ℚ) f) H Ω x y
    ((Finset.sup_mono (MvPolynomial.support_map_subset _ _)).trans hf.1)
    (fun m => by
      rw [MvPolynomial.coeff_map]
      exact ((subfield_extension_condition_1.rational_integer_height_iff _ H).2 (hf.2 m)).trans
        (mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith [Real.log_two_lt_d9])))
    (by rwa [MvPolynomial.map_map, RingHom.ext_int (RingHom.comp _ _) (Int.castRingHom Alg_100)])
  obtain ⟨M', C₁, b, hb, ht', hM', exists_chain_preimage⟩ := hF δ _ M Ω C₀ _ hM h_le_3987
  obtain ⟨E, _, _, i, A, B, Q, u, hu, hQ, h_le_698, e₁, e₂⟩ := hP δ _ M' Ω C₁ _ hM' exists_chain_preimage hg
  obtain ⟨n, hn⟩ : ∃ n : ℤ, (a₀ : ℚ) = n := ⟨Rat.ringOfIntegersEquiv a₀, (Rat.ringOfIntegersEquiv_apply_coe a₀).symm⟩
  have form_nonneg_of_mem : n ≠ 0 := fun h => ha₀ (RingOfIntegers.coe_eq_zero_iff.1 (hn.trans (by rw [h, Int.cast_zero])))
  simp only [finrank_self, Nat.cast_one, mul_one] at log_height_le_of_size_bound h_le_698
  rw [hn] at log_height_le_of_size_bound e₂
  rw [map_intCast, map_intCast] at e₂
  have analytic_polynomial_condition_of_special_linear : C₀.t - b ≠ 0 := fun h => C₀.transcendental (by
    rw [sub_eq_zero.1 h]; exact isAlgebraic_natCast b)
  have e₀ : (x - κ * y - b) * C₁.t = 1 := by rw [ht', ← ht]; exact mul_inv_cancel₀ analytic_polynomial_condition_of_special_linear
  have h_ne_zero_861 : A ≠ 0 := fun h => by
    rw [h, Polynomial.map_zero, map_zero, mul_eq_zero, ht', inv_eq_zero] at e₁
    have alg : IsAlgebraic Alg_100 u := ⟨Q.map i, (Polynomial.map_ne_zero_iff i.injective).2 hQ, e₁.resolve_left analytic_polynomial_condition_of_special_linear⟩
    have := isAlgebraic_adjoin_simple alg.isIntegral
    exact hgen.2.1 (IntermediateField.isAlgebraic_iff.1
      (Algebra.IsAlgebraic.isAlgebraic (R := Alg_100) (⟨x, hu ▸ mem_top⟩ : Alg_100⟮u⟯)))
  generalize hX : (δ : ℝ) + 2 = Z at log_height_le_of_size_bound h_le_698 ⊢
  generalize hY : (H : ℝ) + 1 = Y at log_height_le_of_size_bound h_le_698 ⊢
  obtain ⟨dA, coordinate_row_pairing⟩ := h_le_698 A (by simp)
  obtain ⟨h_le_1636, bilinear_mem_shifted_stage⟩ := h_le_698 B (by simp)
  obtain ⟨theta_relation_value, sQ⟩ := h_le_698 Q (by simp)
  have hδ : (0 : ℝ) ≤ δ := Nat.cast_nonneg δ
  have hZ2 : 2 ≤ Z := by linarith
  have h_le_6454 : 1 ≤ Y := by linarith [Nat.cast_nonneg (α := ℝ) H]
  have num := combined_power_estimate hZ2 h_le_6454
  have exists_unit_intertwiner_2 := (height_int_cast_le_log (F := E) form_nonneg_of_mem).trans log_height_le_of_size_bound
  have exists_subst_hom_preserving_constant : AbcStatement_1.ht (b : E) ≤ 2 * Z ^ 3 := by
    have h₁ : (b : ℝ) ≤ 2 * (δ : ℝ) ^ 3 := by exact_mod_cast hb
    have h₂ : (δ : ℝ) ^ 3 ≤ Z ^ 3 := pow_le_pow_left₀ hδ (by linarith) 3
    linarith [ht_nat_cast_le_log (F := E) b, Real.log_le_self (Nat.cast_nonneg (α := ℝ) b)]
  have h_loc_3916 : AbcStatement_1.ht (κ : E) ≤ Z := by
    have h₁ : (κ : ℝ) ≤ δ := by exact_mod_cast hκ
    linarith [ht_nat_cast_le_log (F := E) κ, Real.log_le_self (Nat.cast_nonneg (α := ℝ) κ)]
  have p₁ : (0 : ℝ) ≤ Z ^ 20 * Y := by positivity
  have p₂ : (0 : ℝ) ≤ Z ^ 3 := by positivity
  have p₃ : (0 : ℝ) ≤ Z ^ 150 * (Z ^ 20 * (Z ^ 20 * Y + 1) + 1) := by
    positivity
  refine ⟨E, inferInstance, inferInstance, i, C ((n : E) * b) * A + C (n : E) * Q + C (κ : E) * B, B, C (n : E) * A, u,
    hu, mul_ne_zero (C_ne_zero.2 (Int.cast_ne_zero.2 form_nonneg_of_mem)) h_ne_zero_861, fun P hP => ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl
    · refine ⟨natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans dA)
        ((natDegree_C_mul_le _ _).trans theta_relation_value)) ((natDegree_C_mul_le _ _).trans h_le_1636), fun k => ?_⟩
      rw [coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, coeff_C_mul]
      linarith [ht_add_le ((n : E) * b * A.coeff k + n * Q.coeff k) (κ * B.coeff k),
        ht_add_le ((n : E) * b * A.coeff k) (n * Q.coeff k), height_mul_le_2 ((n : E) * b) (A.coeff k),
        height_mul_le_2 (n : E) b, height_mul_le_2 (n : E) (Q.coeff k), height_mul_le_2 (κ : E) (B.coeff k), coordinate_row_pairing k, bilinear_mem_shifted_stage k, sQ k]
    · exact ⟨h_le_1636, fun k => by linarith [bilinear_mem_shifted_stage k]⟩
    · refine ⟨(natDegree_C_mul_le _ _).trans dA, fun k => ?_⟩
      rw [coeff_C_mul]
      linarith [height_mul_le_2 (n : E) (A.coeff k), coordinate_row_pairing k]
  · simp only [Polynomial.map_add, Polynomial.map_mul, map_C, map_add, map_mul, aeval_C, map_intCast, map_natCast,
      Polynomial.map_intCast, Polynomial.map_natCast]
    rw [← e₁, ← e₂]
    linear_combination ((n : Ω) * aeval u (Q.map i)) * e₀
  · simp only [Polynomial.map_mul, map_C, map_mul, aeval_C, map_intCast, Polynomial.map_intCast]
    rw [← e₁, ← e₂]
    ring

end w_arith.IntegralPoints_1
