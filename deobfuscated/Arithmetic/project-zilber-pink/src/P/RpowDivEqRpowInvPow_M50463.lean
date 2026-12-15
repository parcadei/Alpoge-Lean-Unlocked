import P.ModelLiftingPrinciples_M89658

noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

open NumberField Module

private theorem rpow_div_eq_rpow_inv_pow {J : ℝ} (blo_104 : 0 ≤ J) (k : ℕ) :
    J ^ ((k : ℝ) / 20) = (J ^ (1 / 20 : ℝ)) ^ k := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul blo_104]
  congr 1
  ring

private theorem subset_monomial_rank_le (F : Type) [Field F] [NumberField F] (Ω : IntegralSubsetMonomials F) :
    Ω.r ≤ inp_100 F := by
  have h1 : finrank ℚ F ≤ 2 ^ Nat.clog 2 (finrank ℚ F) := Nat.le_pow_clog (by norm_num) _
  have h2 : 2 ^ Ω.r ≤ 2 ^ (Nat.clog 2 (finrank ℚ F) + 2) := by
    calc 2 ^ Ω.r ≤ 4 * finrank ℚ F := Ω.card
      _ ≤ 4 * 2 ^ Nat.clog 2 (finrank ℚ F) := Nat.mul_le_mul_left 4 h1
      _ = 2 ^ (Nat.clog 2 (finrank ℚ F) + 2) := by ring
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h2

theorem core_existence_condition_holds : core_existence_condition := by
  intro A n S₀ S b C Q V U p j₀ J t G Ω h
  obtain ⟨hc₀, -, -, homogeneous_pred, -, h_le_8075, h_loc_21879, hη⟩ := h.above.eq
  have hb : 20 ≤ b := h.exi_138.twenty_le_exponent
  have height_comparison_of_auxiliary_hypotheses : 11 * (n : ℝ) + 20 ≤ t := h.exi_138.two_le_order.2.1
  have h_loc_14708 : (20 : ℝ) ≤ t := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have mem_base_of_mem_dvr_localizations : (1 : ℝ) ≤ t := by linarith
  have h_loc_22886 : (20 : ℝ) ≤ J := h.exi_138.scale_power_mul_succ_le
  have h_loc_16021 : (0 : ℝ) < J := by linarith
  have hp : t ^ (10 * (b + 30)) ≤ J := h.exi_138.parameter_pow_le
  have h_loc_22361 : (S.lam : ℝ) = (S₀.lam : ℝ) := by rw [homogeneous_pred]
  have level_ne_one : t ^ b ≤ (S.lam : ℝ) := by rw [h_loc_22361, h.num.lam]; exact Nat.le_ceil _
  have exc_100 : (S.lam : ℝ) ≤ t ^ (b + 1) := by
    have hc : (S.lam : ℝ) < t ^ b + 1 := by
      rw [h_loc_22361, h.num.lam]; exact Nat.ceil_lt_add_one (by positivity)
    have hm : t ^ b * 2 ≤ t ^ b * t := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e : t ^ (b + 1) = t ^ b * t := pow_succ t b
    nlinarith [one_le_pow₀ (n := b) mem_base_of_mem_dvr_localizations]
  set c : ℝ := J ^ (1 / 20 : ℝ)
  have hc0 : 0 ≤ c := by positivity
  have ten_101 (k : ℕ) (e : ℝ) (he : e = (k : ℝ) / 20) : J ^ e = c ^ k := by
    rw [he, rpow_div_eq_rpow_inv_pow h_loc_16021.le]
  have h_mem_999 : J = c ^ 20 := by
    rw [← ten_101 20 1 (by norm_num), Real.rpow_one]
  have hx : t ^ (b + 30) ≤ c ^ 2 := by
    have h1 : (t ^ (b + 30)) ^ 10 ≤ (c ^ 2) ^ 10 :=
      calc (t ^ (b + 30)) ^ 10 = t ^ (10 * (b + 30)) := by ring
        _ ≤ J := hp
        _ = (c ^ 2) ^ 10 := by rw [h_mem_999]; ring
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h1
  have nor_101 : 4000 ≤ c ^ 2 := by
    have h3 : (20 : ℝ) ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ (by norm_num) h_loc_14708 3
    have h4 : t ^ 3 ≤ t ^ (b + 30) := pow_le_pow_right₀ mem_base_of_mem_dvr_localizations (by omega)
    linarith
  have hc1 : 2 ≤ c := by nlinarith
  have h_loc_2749 : (S.ThetaAdditionLaw : ℝ) ≤ c ^ 5 := by
    rw [h_le_8075, h.num.ThetaAdditionLaw, ← ten_101 5 (1 / 4) (by norm_num)]
    exact Nat.floor_le (by positivity)
  have h_le_3639 : c ^ 4 ≤ (S.ThetaAdditionLaw : ℝ) := by
    have hf := Nat.lt_floor_add_one (c ^ 5)
    rw [← ten_101 5 (1 / 4) (by norm_num), ← h.num.ThetaAdditionLaw, ← h_le_8075, ten_101 5 (1 / 4) (by norm_num)] at hf
    have h4 : 1 ≤ c ^ 4 := one_le_pow₀ (by linarith)
    have e : c ^ 5 = c ^ 4 * c := pow_succ c 4
    nlinarith
  have exists_homogeneous_specialization : S.scaled_observable_preserves_invariant_tensors ≤ c ^ 12 := by
    have hsq : (S.ThetaAdditionLaw : ℝ) ^ 2 ≤ (c ^ 5) ^ 2 := pow_le_pow_left₀ (by positivity) h_loc_2749 2
    have e : c ^ 12 = (c ^ 5) ^ 2 * c ^ 2 := by ring
    rw [SubobjectIntervalQuotient.scaled_observable_preserves_invariant_tensors, hc₀, e]
    nlinarith [mul_le_mul_of_nonneg_left nor_101 (by positivity : (0 : ℝ) ≤ (c ^ 5) ^ 2)]
  have h_le_406 : 0 ≤ S.scaled_observable_preserves_invariant_tensors := by rw [SubobjectIntervalQuotient.scaled_observable_preserves_invariant_tensors, hc₀]; positivity
  have h_le_6388 : S.scaled_observable_preserves_invariant_tensors ≤ J ^ 3 := by
    rw [h_mem_999, ← pow_mul]
    exact exists_homogeneous_specialization.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  have h_loc_941 : (S.ThetaAdditionLaw : ℝ) ≤ J := by
    rw [h_mem_999]; exact h_loc_2749.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hn : 0 < n := h.par.hundred_le_Q.2.1
  have h_loc_18314 (r : ℕ) (hr : r ≤ 40 * n * inp_100 A.F) : Q ^ 100 * V * (r + 1) ≤ U := by
    have h1 : 1 ≤ (p + 1) ^ n := Nat.one_le_pow n (p + 1) (Nat.succ_pos p)
    have h2 : r + 1 ≤ (r + 1) ^ n := Nat.le_self_pow hn.ne' _
    calc Q ^ 100 * V * (r + 1) = Q ^ 100 * V * (1 * (r + 1)) := by ring
      _ ≤ Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
      _ ≤ U := h.par.count r hr
  have h_le_5864 : 1 ≤ Q ^ 100 * V :=
    Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (pow_ne_zero _ (by have := h.par.hundred_le_Q.1; omega))
      (by have := h.par.hundred_le_Q.2.2.2.1; omega))
  refine ⟨(pow_le_pow_right₀ mem_base_of_mem_dvr_localizations hb).trans level_ne_one, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    height_comparison_of_auxiliary_hypotheses⟩
  ·
    rw [ten_101 2 (1 / 10) (by norm_num)]
    have hm : (S.lam : ℝ) * t ^ 29 ≤ t ^ (b + 1) * t ^ 29 :=
      mul_le_mul_of_nonneg_right exc_100 (by positivity)
    have e : t ^ (b + 1) * t ^ 29 = t ^ (b + 30) := by ring
    linarith
  ·
    have hle : J ≤ Real.exp t :=
      calc J = Real.exp (Real.log J) := (Real.exp_log h_loc_16021).symm
        _ ≤ Real.exp t := Real.exp_le_exp.2 h.exi_138.derivation_bound_of_gauss_valuation
    rw [Real.exp_neg]
    exact inv_anti₀ h_loc_16021 hle
  ·
    simpa using h_loc_18314 0 (Nat.zero_le _)
  ·
    calc G.r + 1 ≤ Q ^ 100 * V * (G.r + 1) := Nat.le_mul_of_pos_left _ h_le_5864
      _ ≤ U := h_loc_18314 G.r G.r_le
  ·
    exact (subset_monomial_rank_le A.F Ω).trans h.par.degree.1
  ·
    rw [ten_101 12 (3 / 5) (by norm_num)]
    exact exists_homogeneous_specialization
  ·
    rw [SubobjectIntervalQuotient.prime_density_constant, h_loc_21879, hη, h.num.auxiliary_matrix_minor, h.num.η]
    positivity
  ·
    rw [SubobjectIntervalQuotient.prime_density_constant, h_loc_21879, hη, h.num.auxiliary_matrix_minor, h.num.η, inv_pow, div_inv_eq_mul]
    have e : 24 * J ^ 5 = 12 * (J ^ 3 + J ^ 3) * J ^ 2 := by ring
    rw [e]
    gcongr
  ·
    rw [SubobjectIntervalQuotient.trdeg_of_independent_coordinate_polynomials, hη, h.num.η]
    have height_affine_pair_le : 8 * t ^ 2 ≤ J := by
      have h3 : t ^ 3 ≤ J := (pow_le_pow_right₀ mem_base_of_mem_dvr_localizations (by omega)).trans hp
      have e : t ^ 3 = t ^ 2 * t := pow_succ t 2
      nlinarith [mul_le_mul_of_nonneg_left h_loc_14708 (by positivity : (0 : ℝ) ≤ t ^ 2)]
    have h' : 8 * (S.ThetaAdditionLaw : ℝ) * J⁻¹ ^ 2 ≤ (1 / t) ^ 2 :=
      calc 8 * (S.ThetaAdditionLaw : ℝ) * J⁻¹ ^ 2 ≤ 8 * J * J⁻¹ ^ 2 := by gcongr
        _ = 8 / J := by field_simp
        _ ≤ (1 / t) ^ 2 := by
          rw [div_pow, one_pow, div_le_div_iff₀ h_loc_16021 (by positivity)]
          linarith
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / t)]
    exact Real.sqrt_le_sqrt h'
  ·
    have h1 := h.above.card
    have h2 := h.num.card
    have h3 : log_discriminant A.F ≤ J := by
      obtain ⟨hdiff, hfl, hsum⟩ := h.par.size.2
      have h_loc_10960 : 0 ≤ number_field_constant_1 A.F n := by unfold number_field_constant_1; positivity
      have hQ : (1 : ℝ) ≤ (Q : ℝ) ^ 100 :=
        one_le_pow₀ (by exact_mod_cast (by have := h.par.hundred_le_Q.1; omega : 1 ≤ Q))
      by_cases hs : 0 ≤ matrix_height_constant A.F + number_field_prime_constant A.F + number_field_constant_1 A.F n
      · nlinarith
      · linarith
    have h_loc_275 : J ≤ J ^ 8 := le_self_pow₀ (by linarith) (by norm_num)
    have e : J ^ 9 = J ^ 8 * J := pow_succ J 8
    nlinarith [mul_le_mul_of_nonneg_left h_loc_22886 (by positivity : (0 : ℝ) ≤ J ^ 8)]
  ·
    rw [ten_101 4 (1 / 5) (by norm_num)]
    exact h_le_3639
  ·
    rw [ten_101 5 (1 / 4) (by norm_num)]
    exact h_loc_2749

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
