import P.BoundConstMul_M80147
import P.IdealEstimateLinearIndependence_M77753

noncomputable section
namespace w_arith.AllDegreesForm_1
open NumberField Module MvPolynomial ArithmeticPolynomials_10

section Field
variable (F : Type) [Field F] [NumberField F]

private theorem log_discriminant_nonneg_2 : 0 ≤ log_discriminant F := by
  unfold log_discriminant
  have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast this
  exact div_nonneg (Real.log_nonneg h1) (Nat.cast_nonneg _)

private theorem two_le_degree_exponential_bound : 2 ≤ degree_exponential_bound F := by
  unfold degree_exponential_bound
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have he : 1 ≤ Real.exp (log_discriminant F) := Real.one_le_exp (log_discriminant_nonneg_2 F)
  have has_deriv_at_linear_mul_difference : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
  nlinarith

private theorem one_le_matrix_height_constant : 1 ≤ matrix_height_constant F := by
  unfold matrix_height_constant
  have abv_100 : (1 : ℝ) ≤ Real.log 6 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith
  have h3 : Real.log 6 ≤ Real.log (3 * degree_exponential_bound F) :=
    Real.log_le_log (by norm_num) (by linarith [two_le_degree_exponential_bound F])
  linarith [log_discriminant_nonneg_2 F]

private theorem degree_sq_le_independence_constant : 8 * (finrank ℚ F : ℝ) ^ 2 ≤ independence_constant F := by
  unfold independence_constant
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  set L := Real.log (finrank ℚ F) with hL
  have h_lt_325 : 0 ≤ L := Real.log_nonneg (by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F))
  have h_loc_9582 : (8 : ℝ) ≤ Real.exp 4 := by
    have h2 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have : Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
    rw [this]; nlinarith
  have hsq : (finrank ℚ F : ℝ) ^ 2 = Real.exp (2 * L) := by
    rw [show 2 * L = (2 : ℕ) * L by norm_num, Real.exp_nat_mul, hL, Real.exp_log hd]
  calc 8 * (finrank ℚ F : ℝ) ^ 2 ≤ Real.exp 4 * Real.exp (2 * L) := by
        rw [hsq]; exact mul_le_mul_of_nonneg_right h_loc_9582 (Real.exp_pos _).le
    _ = Real.exp (4 + 2 * L) := by rw [Real.exp_add]
    _ ≤ Real.exp (4 * (1 + L) ^ 2) := Real.exp_le_exp.2 (by nlinarith)

variable {F}

private theorem infinite_place_le_house_3 (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq w x]
  simpa [house] using norm_le_pi_norm (canonicalEmbedding F x) w.embedding

private theorem house_le_of_embeddings_2 {x : F} {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hB : 0 ≤ B := (AbsoluteValue.nonneg _ _).trans (h (InfinitePlace.mk σ))
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).mpr fun φ => ?_
  rw [canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _

variable (F)

private theorem exists_different_element_of_bounded_house : ∃ δ : 𝓞 F, δ ∈ differentIdeal ℤ (𝓞 F) ∧ δ ≠ 0 ∧
    house (δ : F) ≤ Real.exp (matrix_height_constant F) ∧ house ((δ : F)⁻¹) ≤ 1 := by
  classical
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hD : (0 : ℝ) < |(discr F : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero F)
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast this
    linarith
  have eva_108 : ((differentIdeal ℤ (𝓞 F) : Ideal (𝓞 F)) :
      FractionalIdeal (nonZeroDivisors (𝓞 F)) F) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.2 differentIdeal_ne_bot
  have hnorm : ((FractionalIdeal.absNorm
      ((differentIdeal ℤ (𝓞 F) : Ideal (𝓞 F)) : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) :
          ℚ) : ℝ) ≤
      ∏ w : InfinitePlace F, Real.exp (log_discriminant F) ^ w.mult := by
    rw [FractionalIdeal.coeIdeal_absNorm, absNorm_differentIdeal F (𝓞 F),
        Finset.prod_pow_eq_pow_sum,
      InfinitePlace.sum_mult_eq, ← Real.exp_nat_mul]
    unfold log_discriminant
    rw [mul_div_cancel₀ _ hd.ne', Real.exp_log hD]
    exact le_of_eq (by simp [Nat.cast_natAbs])
  obtain ⟨u, hu, h_loc_19390⟩ := ideal_estimate_linear_independence F _ (fun _ => Real.exp (log_discriminant F)) eva_108
    (fun _ => Real.exp_pos _) hnorm
  obtain ⟨δ, hδ, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hu
  have hμ := two_le_degree_exponential_bound F
  have he : 1 ≤ Real.exp (log_discriminant F) := Real.one_le_exp (log_discriminant_nonneg_2 F)
  have hei_109 : ∀ w : InfinitePlace F, 1 ≤ w (δ : F) := fun w => by
    have := (h_loc_19390 w).1
    have h2 : 1 ≤ degree_exponential_bound F * Real.exp (log_discriminant F) := by nlinarith
    exact h2.trans this
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  refine ⟨δ, hδ, ?_, ?_, ?_⟩
  · rintro rfl
    have := hei_109 (InfinitePlace.mk σ)
    simp only [map_zero] at this
    norm_num at this
  · refine house_le_of_embeddings_2 fun w => (h_loc_19390 w).2.trans (le_of_eq ?_)
    unfold matrix_height_constant
    rw [Real.exp_add, Real.exp_log (by linarith)]
  · refine house_le_of_embeddings_2 fun w => ?_
    rw [map_inv₀]
    exact inv_le_one_of_one_le₀ (hei_109 w)

end Field

section PrimeMatrixArithmetic

private theorem card_multi_indices_le (r a : ℕ) :
    ((Finset.finsuppAntidiag (Finset.univ : Finset (Fin r)) a).card : ℝ) ≤ ((a : ℝ) + 1) ^ r := by
  classical
  have hle : ∀ μ ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin r)) a, ∀ i, μ i < a + 1 := by
    intro μ hμ i
    rw [Finset.mem_finsuppAntidiag] at hμ
    have h := Finset.single_le_sum (f := (μ : Fin r → ℕ)) (fun j _ => Nat.zero_le _)
        (Finset.mem_univ i)
    rw [hμ.1] at h
    omega
  have hcard : (Finset.finsuppAntidiag (Finset.univ : Finset (Fin r)) a).card ≤ (a + 1) ^ r := by
    calc _ ≤ (Finset.univ : Finset (Fin r → Fin (a + 1))).card := by
          refine Finset.card_le_card_of_injOn
            (fun μ i => if h : μ i < a + 1 then (⟨μ i, h⟩ : Fin (a + 1)) else 0)
                (by intro _ _; simp) ?_
          intro μ hμ ν hν hμν
          ext i
          have h := congrFun hμν i
          simpa [hle μ hμ i, hle ν hν i] using h
      _ = (a + 1) ^ r := by simp
  exact_mod_cast hcard

private theorem coefficient_growth_le_exp (a r : ℕ) (Λ B D N : ℝ) (hΛ : 1 ≤ Λ) (hr : (r : ℝ) ≤ Λ) (hB : 1 ≤ B)
    (hD0 : 0 ≤ D)
    (hD : D ≤ Real.exp Λ) (hN : N ≤ ((a : ℝ) + 1) ^ r) :
    (4 : ℝ) ^ (r * a) * (Real.exp r * ((D * Real.exp ((a + 1) * Λ) + Real.exp (2 * Λ)) *
        (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)))) +
      N * (Real.exp r * ((D * (B + (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
        (Real.exp (2 * (a * 2) * r) * (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2))))) +
            Real.exp (2 * Λ)) *
        (Real.exp (40 * Λ) ^ a * Real.exp (4 * r * a ^ 2)))) ≤
    Real.exp (70 * (a + 1) ^ 2 * Λ) * B := by
  have h_lt_325 : 0 ≤ Λ := by linarith
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hB0 : 0 ≤ B := by linarith
  have hlo_146 : 2 ≤ Real.exp Λ := by linarith [Real.add_one_le_exp Λ]
  have h_le_6528 : (4 : ℝ) ≤ Real.exp 2 := by
    have h1 := Real.add_one_le_exp 1
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  have h4 : (4 : ℝ) ^ (r * a) ≤ Real.exp (2 * a * Λ) := by
    calc (4 : ℝ) ^ (r * a) ≤ Real.exp 2 ^ (r * a) := pow_le_pow_left₀ (by norm_num) h_le_6528 _
      _ = Real.exp (((r * a : ℕ) : ℝ) * 2) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (2 * a * Λ) := Real.exp_le_exp.2
          (by push_cast; nlinarith only [mul_le_mul_of_nonneg_left hr ha])
  have hN' : N ≤ Real.exp (a * Λ) := by
    calc N ≤ ((a : ℝ) + 1) ^ r := hN
      _ ≤ Real.exp a ^ r := pow_le_pow_left₀ (by positivity)
          (by linarith [Real.add_one_le_exp (a : ℝ)]) _
      _ = Real.exp (r * a) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (a * Λ) := Real.exp_le_exp.2
          (by nlinarith only [mul_le_mul_of_nonneg_left hr ha])
  have hr' : Real.exp r ≤ Real.exp Λ := Real.exp_le_exp.2 hr
  have h_loc_9582 : Real.exp (8 * Λ) ^ a = Real.exp (a * (8 * Λ)) := (Real.exp_nat_mul _ _).symm
  have hlo_139 : Real.exp (40 * Λ) ^ a = Real.exp (a * (40 * Λ)) := (Real.exp_nat_mul _ _).symm
  have h_le_2089 : Real.exp (2 * r * a ^ 2) ≤ Real.exp (2 * a ^ 2 * Λ) :=
    Real.exp_le_exp.2 (by nlinarith only [mul_le_mul_of_nonneg_left hr (sq_nonneg (a : ℝ))])
  have h_le_2648 : Real.exp (2 * (a * 2) * r) ≤ Real.exp (4 * a * Λ) :=
    Real.exp_le_exp.2 (by nlinarith only [mul_le_mul_of_nonneg_left hr ha])
  have h_le_7703 : Real.exp (4 * r * a ^ 2) ≤ Real.exp (4 * a ^ 2 * Λ) :=
    Real.exp_le_exp.2 (by nlinarith only [mul_le_mul_of_nonneg_left hr (sq_nonneg (a : ℝ))])
  have two : ∀ E x y : ℝ, x ≤ B * Real.exp E → y ≤ B * Real.exp E → x + y ≤
      B * Real.exp (E + Λ) := by
    intro E x y hx hy
    have := mul_le_mul_of_nonneg_right hlo_146 (mul_nonneg hB0 (Real.exp_pos E).le)
    rw [Real.exp_add]
    nlinarith only [this, hx, hy]
  have one_le : ∀ E : ℝ, 0 ≤ E → ∀ x : ℝ, x ≤ Real.exp E → x ≤ B * Real.exp E := by
    intro E _ x hx
    nlinarith only [Real.exp_pos E, hx, hB]
  rw [h_loc_9582, hlo_139]
  have combine_arithmetic_bounds : D * Real.exp ((a + 1) * Λ) + Real.exp (2 * Λ) ≤ Real.exp ((a + 3) * Λ) := by
    have e1 : Real.exp Λ * Real.exp ((a + 1) * Λ) = Real.exp ((a + 2) * Λ) := by
      rw [← Real.exp_add]; ring_nf
    have e2 : Real.exp (2 * Λ) ≤ Real.exp ((a + 2) * Λ) := Real.exp_le_exp.2
        (by nlinarith only [mul_nonneg ha h_lt_325, mul_nonneg (sq_nonneg (a : ℝ)) h_lt_325, h_lt_325])
    have spe_100 : Real.exp ((a + 3) * Λ) = Real.exp Λ * Real.exp ((a + 2) * Λ) := by
      rw [← Real.exp_add]; ring_nf
    have finite_prime_condition_of_max_valuation_diff := mul_le_mul_of_nonneg_right hD (Real.exp_pos ((a + 1) * Λ)).le
    have integral_polynomial_hypothesis_of_aux_conditions := mul_le_mul_of_nonneg_right hlo_146 (Real.exp_pos ((a + 2) * Λ)).le
    nlinarith only [e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff, integral_polynomial_hypothesis_of_aux_conditions]
  have pol_110 : (4 : ℝ) ^ (r * a) * (Real.exp r * ((D * Real.exp ((a + 1) * Λ) + Real.exp (2 * Λ)) *
      (Real.exp (a * (8 * Λ)) * Real.exp (2 * r * a ^ 2)))) ≤
      B * Real.exp ((6 * a ^ 2 + 56 * a + 5) * Λ) := by
    have hle : (4 : ℝ) ^ (r * a) * (Real.exp r * ((D * Real.exp ((a + 1) * Λ) + Real.exp (2 * Λ)) *
        (Real.exp (a * (8 * Λ)) * Real.exp (2 * r * a ^ 2)))) ≤
        Real.exp (2 * a * Λ) * (Real.exp Λ * (Real.exp ((a + 3) * Λ) *
          (Real.exp (a * (8 * Λ)) * Real.exp (2 * a ^ 2 * Λ)))) := by
      refine mul_le_mul h4 (mul_le_mul hr'
          (mul_le_mul combine_arithmetic_bounds (mul_le_mul_of_nonneg_left h_le_2089 (Real.exp_pos _).le)
        (by positivity) (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le) (by positivity)
            (Real.exp_pos _).le
    have heq : Real.exp (2 * a * Λ) * (Real.exp Λ * (Real.exp ((a + 3) * Λ) *
          (Real.exp (a * (8 * Λ)) * Real.exp (2 * a ^ 2 * Λ)))) =
              Real.exp ((2 * a ^ 2 + 11 * a + 4) * Λ) := by
      simp only [← Real.exp_add]; ring_nf
    refine one_le _ (by positivity) _ (hle.trans (heq.le.trans (Real.exp_le_exp.2 ?_)))
    nlinarith only [mul_nonneg ha h_lt_325, mul_nonneg (sq_nonneg (a : ℝ)) h_lt_325, h_lt_325]
  have h_loc_3752 : B + (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
      (Real.exp (2 * (a * 2) * r) * (Real.exp (a * (8 * Λ)) * Real.exp (2 * r * a ^ 2)))) ≤
      B * Real.exp ((2 * a ^ 2 + 15 * a + 1) * Λ + Λ) := by
    have hle : (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
        (Real.exp (2 * (a * 2) * r) * (Real.exp (a * (8 * Λ)) * Real.exp (2 * r * a ^ 2)))) ≤
        Real.exp (2 * a * Λ) * (Real.exp ((a + 1) * Λ) *
          (Real.exp (4 * a * Λ) * (Real.exp (a * (8 * Λ)) * Real.exp (2 * a ^ 2 * Λ)))) := by
      refine mul_le_mul h4 (mul_le_mul_of_nonneg_left (mul_le_mul h_le_2648
        (mul_le_mul_of_nonneg_left h_le_2089 (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le)
        (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le
    have heq : Real.exp (2 * a * Λ) * (Real.exp ((a + 1) * Λ) *
          (Real.exp (4 * a * Λ) * (Real.exp (a * (8 * Λ)) * Real.exp (2 * a ^ 2 * Λ)))) =
        Real.exp ((2 * a ^ 2 + 15 * a + 1) * Λ) := by
      simp only [← Real.exp_add]; ring_nf
    have hE : 0 ≤ (2 * a ^ 2 + 15 * a + 1) * Λ := by positivity
    refine two _ _ _ ?_ (one_le _ hE _ (hle.trans heq.le))
    exact le_mul_of_one_le_right hB0 (Real.one_le_exp hE)
  set NaturalMatrixEmbedding := B + (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
      (Real.exp (2 * (a * 2) * r) * (Real.exp (a * (8 * Λ)) * Real.exp
          (2 * r * a ^ 2)))) with h_arg_10667
  have h_le_2492 : 0 ≤ NaturalMatrixEmbedding := by positivity
  have h_le_1708 : D * NaturalMatrixEmbedding + Real.exp (2 * Λ) ≤ B * Real.exp ((2 * a ^ 2 + 15 * a + 3) * Λ + Λ) := by
    have specialize_rename_eq_aeval : Real.exp Λ * Real.exp ((2 * a ^ 2 + 15 * a + 1) * Λ + Λ) =
        Real.exp ((2 * a ^ 2 + 15 * a + 3) * Λ) := by rw [← Real.exp_add]; ring_nf
    refine two _ _ _ ?_ (one_le _ (by positivity) _ (Real.exp_le_exp.2
        (by nlinarith only [mul_nonneg ha h_lt_325, mul_nonneg (sq_nonneg (a : ℝ)) h_lt_325, h_lt_325])))
    calc D * NaturalMatrixEmbedding ≤ Real.exp Λ * (B * Real.exp ((2 * a ^ 2 + 15 * a + 1) * Λ + Λ)) :=
          mul_le_mul hD h_loc_3752 h_le_2492 (Real.exp_pos _).le
      _ = B * Real.exp ((2 * a ^ 2 + 15 * a + 3) * Λ) := by rw [← specialize_rename_eq_aeval]; ring
  have polynomial_relation_iff : N * (Real.exp r * ((D * NaturalMatrixEmbedding + Real.exp (2 * Λ)) *
      (Real.exp (a * (40 * Λ)) * Real.exp (4 * r * a ^ 2)))) ≤
          B * Real.exp ((6 * a ^ 2 + 56 * a + 5) * Λ) := by
    have hle : N * (Real.exp r * ((D * NaturalMatrixEmbedding + Real.exp (2 * Λ)) *
        (Real.exp (a * (40 * Λ)) * Real.exp (4 * r * a ^ 2)))) ≤
        Real.exp (a * Λ) * (Real.exp Λ * ((B * Real.exp ((2 * a ^ 2 + 15 * a + 3) * Λ + Λ)) *
          (Real.exp (a * (40 * Λ)) * Real.exp (4 * a ^ 2 * Λ)))) := by
      refine mul_le_mul hN' (mul_le_mul hr'
          (mul_le_mul h_le_1708 (mul_le_mul_of_nonneg_left h_le_7703 (Real.exp_pos _).le)
        (by positivity) (by positivity)) (by positivity) (Real.exp_pos _).le) (by positivity)
            (Real.exp_pos _).le
    have heq : Real.exp (a * Λ) * (Real.exp Λ * ((B * Real.exp ((2 * a ^ 2 + 15 * a + 3) * Λ + Λ)) *
          (Real.exp (a * (40 * Λ)) * Real.exp (4 * a ^ 2 * Λ)))) =
              B * Real.exp ((6 * a ^ 2 + 56 * a + 5) * Λ) := by
      have : Real.exp ((6 * a ^ 2 + 56 * a + 5) * Λ) = Real.exp (a * Λ) * (Real.exp Λ *
          (Real.exp ((2 * a ^ 2 + 15 * a + 3) * Λ + Λ) *
              (Real.exp (a * (40 * Λ)) * Real.exp (4 * a ^ 2 * Λ)))) := by
        simp only [← Real.exp_add]; ring_nf
      rw [this]; ring
    exact hle.trans heq.le
  have hsum := two _ _ _ pol_110 polynomial_relation_iff
  refine hsum.trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hB0
  nlinarith only [mul_nonneg ha h_lt_325, mul_nonneg (sq_nonneg (a : ℝ)) h_lt_325, h_lt_325]

end PrimeMatrixArithmetic

theorem absolute_value_polynomial_property : arithmetic_polynomial_approximation := by
  intro hN hV hK hD hPow F _ _ r a s ℓ Λ B hP hB P h_loc_14253 hle
  classical
  obtain ⟨h_ne_zero_134, h_loc_7648, hΛ⟩ := hP.size
  have hs := hP.norm_embedding_le_mul_height_of_ne_zero
  have exh_100 : 0 ≤ Real.log (independence_constant F) := by unfold independence_constant; rw [Real.log_exp]; positivity
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h_le_4415 : matrix_height_constant F ≤ Λ := by linarith
  have h_le_4055 : 1 ≤ Λ := (one_le_matrix_height_constant F).trans h_le_4415
  have h_loc_9986 : (r : ℝ) ≤ Λ := by linarith [one_le_matrix_height_constant F]
  have hbl : 8 * (finrank ℚ F : ℝ) ^ 2 ≤ Real.exp Λ := by
    refine (degree_sq_le_independence_constant F).trans ?_
    calc independence_constant F = Real.exp (Real.log (independence_constant F)) :=
          (Real.exp_log (by unfold independence_constant; positivity)).symm
      _ ≤ Real.exp Λ := Real.exp_le_exp.2 (by linarith [one_le_matrix_height_constant F])
  obtain ⟨δ, h_mem_921, h_ne_zero_216, h_le_7123, h_loc_8760⟩ := exists_different_element_of_bounded_house F
  have h_loc_8481 : house (δ : F) ≤ Real.exp Λ := h_le_7123.trans (Real.exp_le_exp.2 h_le_4415)
  choose BoundedMatrixComparison h_arg_9259 h_arg_4641 using hD F r s ℓ Λ δ hP h_mem_921 h_loc_8481
  have hsurj : Function.Surjective (value_1 s) := fun x => (hP.presentation_relation.lift x).imp fun c hc => hc.1
  have hmem := hPow F r a s δ h_ne_zero_216 hsurj (fun i => ⟨BoundedMatrixComparison i, h_arg_9259 i⟩) P h_loc_14253
  obtain ⟨κ, h_arg_5590, h_le_1871⟩ := hK F r s ℓ Λ hP
  have h_loc_8506 : ∀ j, aeval s (κ j) = 0 := fun j => by
    have h : κ j ∈ witt_constraint_polynomials s := h_arg_5590 ▸ Ideal.subset_span ⟨j, rfl⟩
    exact RingHom.mem_ker.1 h
  rw [← h_arg_5590] at hmem
  obtain ⟨q, hq⟩ := exists_product_expansion_mod_ideal_power s κ h_loc_8506 a P hmem
  have h_ne_zero_1125 : δ ^ a ≠ 0 := pow_ne_zero _ h_ne_zero_216
  choose c hc using fun f => linear_independence_holds F (q f) (δ ^ a) h_ne_zero_1125
  obtain ⟨real_coordinates, hxr⟩ : ∃ real_coordinates : (Fin a → Fin (4 ^ r)) → 𝓞 F, ∀ f, real_coordinates f = q f - c f * δ ^ a :=
      ⟨_, fun _ => rfl⟩
  have h_le_5718 : degree_exponential_bound F ≤ Real.exp Λ := by
    refine le_trans ?_ (Real.exp_le_exp.2 h_le_4415)
    unfold matrix_height_constant
    rw [Real.exp_add, Real.exp_log (by linarith [two_le_degree_exponential_bound F])]
    have := Real.one_le_exp (log_discriminant_nonneg_2 F)
    nlinarith [two_le_degree_exponential_bound F]
  have h_loc_22847 : ∀ f, house ((real_coordinates f : 𝓞 F) : F) ≤ Real.exp ((a + 1) * Λ) := by
    intro f
    have h_loc_17975 : house (((δ ^ a : 𝓞 F)) : F) ≤ Real.exp (a * Λ) := by
      push_cast
      calc house ((δ : F) ^ a) ≤ house (δ : F) ^ a := (house_pow _ _).le
        _ ≤ Real.exp Λ ^ a := pow_le_pow_left₀ (house_nonneg _) h_loc_8481 a
        _ = Real.exp (a * Λ) := (Real.exp_nat_mul Λ a).symm
    apply house_le_of_embeddings_2
    intro w
    rw [hxr f]
    calc w ((q f - c f * δ ^ a : 𝓞 F) : F) ≤ degree_exponential_bound F * w ((δ ^ a : 𝓞 F) : F) := hc f w
      _ ≤ Real.exp Λ * Real.exp (a * Λ) :=
          mul_le_mul h_le_5718 ((infinite_place_le_house_3 w _).trans h_loc_17975) (by positivity) (by positivity)
      _ = Real.exp ((a + 1) * Λ) := by rw [← Real.exp_add]; ring_nf
  have h_le_4833 : ∀ j, polynomial_congruence 1 (taylor_hom_subst s (κ j)) 0 := fun j => by
    simpa [h_loc_8506 j] using taylor_congruent_constant s (κ j)
  have h_le_363 : ∀ f : Fin a → Fin (4 ^ r), polynomial_congruence a (taylor_hom_subst s (∏ k, κ (f k))) 0 := fun f => by
    have h := (polynomial_congruence.polynomial_congruence_prod_pow Finset.univ (α := fun k => taylor_hom_subst s (κ (f k)))
      (β := fun k => taylor_hom_subst s (κ (f k))) (fun _ => 1) (fun k _ => fun _ _ => rfl)
          (fun k _ => h_le_4833 (f k))).2
    simp only [pow_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        mul_one] at h
    rwa [taylor_substitution_prod]
  obtain ⟨h_loc_230, parameter_pos_1⟩ : ∃ η : MvPolynomial (Fin r) (𝓞 F), η = ∑ f,
      C (c f) * taylor_hom_subst s (∏ k, κ (f k)) :=
    ⟨_, rfl⟩
  have hlt_103 : polynomial_congruence a h_loc_230 0 := by
    have h := polynomial_congruence.pol_100 Finset.univ (fun f _ => polynomial_congruence.bound_const_mul (c f) (h_le_363 f))
    simpa [← parameter_pos_1] using h
  have hsplit : (∑ f, C (q f) * taylor_hom_subst s (∏ k, κ (f k))) =
      ∑ f, C (real_coordinates f) * taylor_hom_subst s (∏ k, κ (f k)) + C (δ ^ a) * h_loc_230 := by
    rw [parameter_pos_1, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [hxr f]
    simp only [map_sub, map_mul]
    ring
  have h_loc_3471 : polynomial_congruence (a + 1) (taylor_hom_subst s P)
      (∑ f, C (real_coordinates f) * taylor_hom_subst s (∏ k, κ (f k)) + C (δ ^ a) * h_loc_230) :=
    hsplit ▸ hq
  have hhom := congruent_to_homogeneous_part hlt_103
  have h_loc_8455 : ∀ i, polynomial_congruence 1 (taylor_hom_subst s (BoundedMatrixComparison i)) 0 := fun i => by
    refine polynomial_congruence.trans' (polynomial_congruence.mono (h_arg_9259 i) (by norm_num)) ?_
    intro μ hμ
    have : μ = 0 := by rwa [Nat.lt_one_iff, Finsupp.degree_eq_zero_iff] at hμ
    subst this
    simp [coeff_C_mul, coeff_X]
  have hPi : ∀ μ ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin r)) a,
      polynomial_congruence (a + 1) (taylor_hom_subst s (∏ i, BoundedMatrixComparison i ^ μ i)) (C (δ ^ a) * monomial μ 1) ∧
      polynomial_congruence a (taylor_hom_subst s (∏ i, BoundedMatrixComparison i ^ μ i)) 0 := by
    intro μ hμ
    rw [Finset.mem_finsuppAntidiag] at hμ
    have h := polynomial_congruence.polynomial_congruence_prod_pow Finset.univ (α := fun i => taylor_hom_subst s (BoundedMatrixComparison i)) (β := fun i => C δ * X i)
      (fun i => μ i) (fun i _ => h_arg_9259 i) (fun i _ => h_loc_8455 i)
    simp only [hμ.1] at h
    have e2 : (∏ i, (C δ * X i : MvPolynomial (Fin r) (𝓞 F)) ^ μ i) = C (δ ^ a) * monomial μ 1 := by
      have hm : (monomial μ (1 : 𝓞 F)) = ∏ i, (X i : MvPolynomial (Fin r) (𝓞 F)) ^ μ i := by
        rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype]
        intro i; simp
      rw [hm, ← hμ.1, ← Finset.prod_pow_eq_pow_sum, map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [mul_pow, map_pow]
    rw [taylor_subst_prod_pow, ← e2]
    exact h
  have hlift : ∀ x : 𝓞 F, ∃ Q : MvPolynomial (Fin r) ℤ,
      integral_polynomial_growth_condition ℓ 1 Q (8 * (finrank ℚ F : ℝ) ^ 2 * house (x : F) + Real.exp (2 * Λ)) ∧
          aeval s Q = x := by
    intro x
    obtain ⟨complex_of_rooted_direction_system, hcx, hw⟩ := hV F r s ℓ Λ hP x
    obtain ⟨Q, hQ, hQs⟩ := (hN F r 1 1 1 s ℓ _ 0 hs).2.2 complex_of_rooted_direction_system hw
    exact ⟨Q, hQ, hQs.trans hcx⟩
  choose matrix_height_and_paired_bounds h_le_2899 h_arg_7321 using fun f => hlift (real_coordinates f)
  choose Le h_loc_16413 h_arg_10335 using fun μ : Fin r →₀ ℕ => hlift (h_loc_230.coeff μ)
  have h_loc_23942 : ∀ (k k' : ℕ) (P P' : MvPolynomial (Fin r) ℤ) (B B' : ℝ), integral_polynomial_growth_condition ℓ k P B →
      integral_polynomial_growth_condition ℓ k' P' B' →
      integral_polynomial_growth_condition ℓ (k + k') (P * P') (Real.exp (k * r) * (B * B')) :=
    fun k k' P P' B B' => (hN F r k k' 0 s ℓ B B' hs).2.1 P P'
  have h_le_1590 : ∀ f : Fin a → Fin (4 ^ r), integral_polynomial_growth_condition ℓ (a * 2) (∏ k, κ (f k))
      (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)) := fun f => by
    have h := integral_polynomial_growth_condition.polynomial_congruence_prod_pow h_loc_23942 Finset.univ (fun k => κ (f k)) (fun _ => 1) (k := 2)
      (Real.exp_pos _).le (fun k _ => h_le_1871 (f k))
    simp only [pow_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        mul_one] at h
    convert h using 2
  refine ⟨∑ f, matrix_height_and_paired_bounds f * ∏ k, κ (f k) +
    ∑ μ ∈ Finset.finsuppAntidiag Finset.univ a, Le μ * ∏ i, BoundedMatrixComparison i ^ μ i, ?_, ?_⟩
  · have h1 : polynomial_congruence (a + 1) (taylor_hom_subst s (∑ f, matrix_height_and_paired_bounds f * ∏ k, κ (f k)))
        (∑ f, C (real_coordinates f) * taylor_hom_subst s (∏ k, κ (f k))) := by
      rw [taylor_subst_sum]
      refine polynomial_congruence.pol_100 _ fun f _ => ?_
      rw [taylor_mul_preserves_condition]
      have h := polynomial_congruence.mul (m := 0) (k := a) (α := taylor_hom_subst s (matrix_height_and_paired_bounds f)) (β := C (real_coordinates f))
        (by simpa [h_arg_7321 f] using taylor_congruent_constant s (matrix_height_and_paired_bounds f))
            (fun μ hμ => absurd hμ (Nat.not_lt_zero _))
        (fun _ _ => rfl) (h_le_363 f)
      rwa [zero_add] at h
    have h2 : polynomial_congruence (a + 1) (taylor_hom_subst s (∑ μ ∈ Finset.finsuppAntidiag Finset.univ a, Le μ * ∏ i,
        BoundedMatrixComparison i ^ μ i))
        (C (δ ^ a) * ∑ μ ∈ Finset.finsuppAntidiag Finset.univ a, monomial μ (h_loc_230.coeff μ)) := by
      rw [taylor_subst_sum, Finset.mul_sum]
      refine polynomial_congruence.pol_100 _ fun μ hμ => ?_
      rw [taylor_mul_preserves_condition]
      have h := polynomial_congruence.mul (m := 0) (k := a) (α := taylor_hom_subst s (Le μ)) (β := C (h_loc_230.coeff μ))
        (by simpa [h_arg_10335 μ] using taylor_congruent_constant s (Le μ))
            (fun μ hμ => absurd hμ (Nat.not_lt_zero _))
        (hPi μ hμ).1 (hPi μ hμ).2
      rw [zero_add] at h
      convert h using 1
      rw [C_mul_monomial, C_mul_monomial, C_mul_monomial, mul_one, mul_comm]
    have h3 := polynomial_congruence.bound_const_mul (δ ^ a) (polynomial_congruence.symm' hhom)
    have h4 := polynomial_congruence.add h1 (polynomial_congruence.trans' h2 h3)
    rw [← taylor_subst_add] at h4
    exact polynomial_congruence.trans' h4 (polynomial_congruence.symm' h_loc_3471)
  · have pol_110 : ∀ f : Fin a → Fin (4 ^ r), integral_polynomial_growth_condition ℓ (4 * a + 1) (matrix_height_and_paired_bounds f * ∏ k, κ (f k))
        (Real.exp r * ((8 * (finrank ℚ F : ℝ) ^ 2 * Real.exp ((a + 1) * Λ) + Real.exp (2 * Λ)) *
          (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)))) := fun f => by
      have h := h_loc_23942 1 (a * 2) _ _ _ _ (h_le_2899 f) (h_le_1590 f)
      refine integral_polynomial_growth_condition.mono h (by omega) ?_
      rw [Nat.cast_one, one_mul]
      gcongr
      exact h_loc_22847 f
    have hS1 := integral_polynomial_growth_condition.pol_100 Finset.univ (fun f _ => pol_110 f)
    have h_loc_16179 : ∀ μ ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin r)) a,
        house ((h_loc_230.coeff μ : 𝓞 F) : F) ≤ B + (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
          (Real.exp (2 * (a * 2) * r) * (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)))) := by
      intro μ hμ
      have exists_weighted_homogeneous_monic_relation : μ.degree = a := by
        rw [Finset.mem_finsuppAntidiag] at hμ; rw [Finsupp.degree_eq_sum]; exact hμ.1
      have hc := h_loc_3471 μ (by omega)
      have hc' : (taylor_hom_subst s P).coeff μ =
          ∑ f, real_coordinates f * (taylor_hom_subst s (∏ k, κ (f k))).coeff μ + δ ^ a * h_loc_230.coeff μ := by
        rw [hc, show ∀ p q : MvPolynomial (Fin r) (𝓞 F), (p + q).coeff μ =
            p.coeff μ + q.coeff μ from
          fun p q => by simp, coeff_sum, coeff_C_mul]
        simp only [coeff_C_mul]
      have h_loc_19958 : (δ : F) ≠ 0 := by exact_mod_cast h_ne_zero_216
      have he : ((h_loc_230.coeff μ : 𝓞 F) : F) = ((δ : F)⁻¹) ^ a *
          (((taylor_hom_subst s P).coeff μ : F) + (-1 : ℤ) * ∑ f, ((real_coordinates f : 𝓞 F) : F) *
            (((taylor_hom_subst s (∏ k, κ (f k))).coeff μ : 𝓞 F) : F)) := by
        have hinv : (δ : F) ^ a * ((δ : F)⁻¹) ^ a = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ h_loc_19958, one_pow]
        rw [hc']; push_cast; linear_combination (-((h_loc_230.coeff μ : 𝓞 F) : F)) * hinv
      have hA : house (((taylor_hom_subst s P).coeff μ : 𝓞 F) : F) ≤ B := by
        have h := hle μ (by omega)
        refine le_trans ?_ h
        exact le_mul_of_one_le_right (house_nonneg _) (Real.one_le_exp (by positivity))
      have hKc : ∀ f : Fin a → Fin (4 ^ r),
          house ((((taylor_hom_subst s (∏ k, κ (f k))).coeff μ : 𝓞 F)) : F) ≤
          Real.exp (2 * (a * 2) * r) * (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)) := by
        intro f
        have h := (hN F r (a * 2) 0 (a + 1) s ℓ _ 0 hs).1 _ (h_le_1590 f) μ (by omega)
        push_cast at h
        refine le_trans ?_ h
        exact le_mul_of_one_le_right (house_nonneg _) (Real.one_le_exp (by positivity))
      have hS : house (∑ f, ((real_coordinates f : 𝓞 F) : F) *
          (((taylor_hom_subst s (∏ k, κ (f k))).coeff μ : 𝓞 F) : F)) ≤
          (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
            (Real.exp (2 * (a * 2) * r) * (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)))) := by
        refine (house_sum_le_sum_house _ _).trans ?_
        refine (Finset.sum_le_sum fun f _ => (house_mul_le _ _).trans
          (mul_le_mul (h_loc_22847 f) (hKc f) (house_nonneg _) (by positivity))).trans ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        rw [← pow_mul]
      rw [he]
      calc house (((δ : F)⁻¹) ^ a * (((taylor_hom_subst s P).coeff μ : F) + (-1 : ℤ) * ∑ f,
            ((real_coordinates f : 𝓞 F) : F) *
            (((taylor_hom_subst s (∏ k, κ (f k))).coeff μ : 𝓞 F) : F)))
          ≤ house ((δ : F)⁻¹) ^ a * (house (((taylor_hom_subst s P).coeff μ : 𝓞 F) : F) + house
              (((-1 : ℤ) : F)) *
            house (∑ f, ((real_coordinates f : 𝓞 F) : F) *
                (((taylor_hom_subst s (∏ k, κ (f k))).coeff μ : 𝓞 F) : F))) := by
            refine (house_mul_le _ _).trans ?_
            rw [← house_pow]
            exact mul_le_mul_of_nonneg_left
                ((house_add_le _ _).trans (add_le_add le_rfl (house_mul_le _ _)))
              (house_nonneg _)
        _ ≤ 1 ^ a * (B + 1 * ((4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
            (Real.exp (2 * (a * 2) * r) *
                (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)))))) := by
            simp only [house_intCast, abs_neg, abs_one, Int.cast_one, one_mul]
            exact mul_le_mul (pow_le_pow_left₀ (house_nonneg _) h_loc_8760 a) (by linarith [hA, hS])
              (add_nonneg (house_nonneg _) (house_nonneg _)) (by positivity)
        _ = _ := by ring
    have polynomial_relation_iff : ∀ μ ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin r)) a,
        integral_polynomial_growth_condition ℓ (4 * a + 1) (Le μ * ∏ i, BoundedMatrixComparison i ^ μ i)
        (Real.exp r * ((8 * (finrank ℚ F : ℝ) ^ 2 *
            (B + (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
          (Real.exp (2 * (a * 2) * r) * (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2))))) +
          Real.exp (2 * Λ)) * (Real.exp (40 * Λ) ^ a * Real.exp (4 * r * a ^ 2)))) := fun μ hμ => by
      have hsum : ∑ i, μ i = a := (Finset.mem_finsuppAntidiag.1 hμ).1
      have h_loc_3604 := integral_polynomial_growth_condition.polynomial_congruence_prod_pow h_loc_23942 Finset.univ BoundedMatrixComparison (fun i => μ i) (k := 4) (Real.exp_pos _).le
        (fun i _ => h_arg_4641 i)
      simp only [hsum, Nat.cast_ofNat] at h_loc_3604
      have h := h_loc_23942 1 (a * 4) _ _ _ _ (h_loc_16413 μ) h_loc_3604
      refine integral_polynomial_growth_condition.mono h (by omega) ?_
      rw [Nat.cast_one, one_mul]
      gcongr
      exact h_loc_16179 μ hμ
    have h_le_3987 := integral_polynomial_growth_condition.add hS1 (integral_polynomial_growth_condition.pol_100 _ polynomial_relation_iff)
    refine integral_polynomial_growth_condition.mono h_le_3987 le_rfl ?_
    rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin,
      nsmul_eq_mul, nsmul_eq_mul]
    push_cast
    rw [← pow_mul]
    exact coefficient_growth_le_exp a r Λ B _ _ h_le_4055 h_loc_9986 hB (by positivity) hbl (card_multi_indices_le r a)

end w_arith.AllDegreesForm_1
