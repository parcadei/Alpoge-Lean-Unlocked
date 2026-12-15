import P.ModelLiftingPrinciples_M89658
import P.PrimeResidueConditionHolds_M46179
import P.ResidueMeasureTheorem_M77512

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

end

section

open NumberField

namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

private theorem log_discriminant_nonneg (F : Type) [Field F] [NumberField F] : 0 ≤ log_discriminant F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  exact div_nonneg (Real.log_nonneg h) (Nat.cast_nonneg _)

private theorem period_series_relation {n Q V a b : ℕ} (hn : 0 < n) (h_le_2579 : n ≤ Q) (hQ : 100 ≤ Q) (hV : 1 ≤ V)
    (ha : 1 ≤ a) : 100 * n ^ 2 * (6 * n * a + 1) * b ≤ Q ^ 100 * V * (a * b) := by
  have h1 : n ^ 2 ≤ n ^ 3 * a := by
    calc n ^ 2 = n ^ 2 * 1 * 1 := by ring
      _ ≤ n ^ 2 * n * a := Nat.mul_le_mul (Nat.mul_le_mul_left _ hn) ha
      _ = n ^ 3 * a := by ring
  have h2 : 700 * n ^ 3 ≤ Q ^ 100 * V := by
    calc 700 * n ^ 3 ≤ Q ^ 2 * Q ^ 3 := Nat.mul_le_mul (by nlinarith) (Nat.pow_le_pow_left h_le_2579 3)
      _ = Q ^ 5 := by ring
      _ ≤ Q ^ 100 := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ Q ^ 100 * V := Nat.le_mul_of_pos_right _ hV
  calc 100 * n ^ 2 * (6 * n * a + 1) * b ≤ 700 * n ^ 3 * a * b := by
        apply Nat.mul_le_mul_right
        nlinarith
    _ ≤ Q ^ 100 * V * a * b := by
        apply Nat.mul_le_mul_right
        exact Nat.mul_le_mul_right _ h2
    _ = Q ^ 100 * V * (a * b) := by ring

theorem number_field_finite_bound : base_condition_31 := by
  intro polynomial_product_bound_holds h_arg_7048 h_exists_155 hInt A n S₀ S b C Q V U p j₀ J t G Ω h
  obtain ⟨-, -, -, ⟨h_arg_3286, h_loc_5218, -⟩, -⟩ := polynomial_product_bound_holds h
  obtain ⟨⟨hQ, hn, h_le_2579, hV, htU⟩, ⟨-, hpU, -⟩, h_loc_18314, -, ⟨hH, hds, h_le_4646, hJX⟩, ⟨-, htJ, -⟩⟩ := h.par
  have hc := h_loc_18314 G.r G.r_le
  have h_loc_20465 : 100 * n ^ 2 * (6 * n * (p + 1) ^ n + 1) * (G.r + 1) ^ n ≤ U :=
    (period_series_relation hn h_le_2579 hQ (by omega) (Nat.one_le_pow _ _ (Nat.succ_pos p))).trans hc
  have hc₀ : 6 * n * (p + 1) ^ n ≤ U := by
    refine le_trans ?_ h_loc_20465
    calc 6 * n * (p + 1) ^ n ≤ 6 * n * (p + 1) ^ n + 1 := Nat.le_succ _
      _ ≤ 100 * n ^ 2 * (6 * n * (p + 1) ^ n + 1) := Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ 100 * n ^ 2 * (6 * n * (p + 1) ^ n + 1) * (G.r + 1) ^ n :=
        Nat.le_mul_of_pos_right _ (by positivity)
  have dedekind_valuation : (1 : ℝ) ≤ U := by
    have : 1 ≤ Q ^ 100 * V := Nat.one_le_iff_ne_zero.2 (by positivity)
    exact_mod_cast this.trans h_arg_3286
  have h_loc_270 : (100 : ℝ) ≤ U := by
    have : 100 ≤ Q ^ 100 * V :=
      calc 100 ≤ Q := hQ
        _ ≤ Q ^ 100 := Nat.le_self_pow (by norm_num) _
        _ ≤ Q ^ 100 * V := Nat.le_mul_of_pos_right _ (by omega)
    exact_mod_cast this.trans h_arg_3286
  have h_loc_15528 : (U : ℝ) ^ 4 ≤ t := (pow_le_pow_right₀ dedekind_valuation (by norm_num)).trans htU
  have hUt : (U : ℝ) ≤ t := (le_self_pow₀ dedekind_valuation (by norm_num)).trans h_loc_15528
  have ht : (100 : ℝ) ≤ t := h_loc_270.trans hUt
  have hK : 4 ≤ E.PrimeResidueEstimates.residue_index n * 530 := by
    unfold E.PrimeResidueEstimates.residue_index
    omega
  have h_le_2660 : t ^ 4 ≤ J := (pow_le_pow_right₀ (by linarith) hK).trans htJ
  have h_ne_zero_823 : 0 ≤ number_field_prime_constant A.F := (log_discriminant_nonneg A.F).trans h_le_4646
  have adj_101 : 0 ≤ number_field_constant_1 A.F n := by unfold number_field_constant_1; positivity
  have h_loc_3705 : (1 : ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q by omega)
  have h_le_1175 : (8 : ℝ) ≤ V := by exact_mod_cast hV
  have h_loc_16021 : 0 ≤ J := (by positivity : (0 : ℝ) ≤ t ^ 4).trans h_le_2660
  have h_le_6352 : 0 ≤ (V : ℝ) * J := by positivity
  refine ⟨⟨hH, adj_101, ?_, hds⟩, ⟨?_, h_loc_20465⟩, h_exists_155 h _ ?_, fun i hi => ?_⟩
  ·
    have h_loc_18914 : (n : ℝ) ^ 5 ≤ (Q : ℝ) ^ 5 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast h_le_2579) 5
    have h_loc_13823 : 2 * (Q : ℝ) ^ 5 ≤ (Q : ℝ) ^ 100 := by
      have h1 : (Q : ℝ) ^ 5 * 2 ≤ (Q : ℝ) ^ 5 * (Q : ℝ) ^ 95 := by
        gcongr
        calc (2 : ℝ) ≤ 100 := by norm_num
          _ ≤ (Q : ℝ) := by exact_mod_cast hQ
          _ ≤ (Q : ℝ) ^ 95 := le_self_pow₀ h_loc_3705 (by norm_num)
      calc 2 * (Q : ℝ) ^ 5 = (Q : ℝ) ^ 5 * 2 := by ring
        _ ≤ (Q : ℝ) ^ 5 * (Q : ℝ) ^ 95 := h1
        _ = (Q : ℝ) ^ 100 := by ring
    have h_loc_6810 : (1 : ℝ) ≤ (Q : ℝ) ^ 5 := one_le_pow₀ h_loc_3705
    have hX : 0 ≤ matrix_height_constant A.F + number_field_prime_constant A.F + number_field_constant_1 A.F n := by positivity
    have h1 : (n : ℝ) ^ 5 * matrix_height_constant A.F + number_field_prime_constant A.F + 2 * number_field_constant_1 A.F n ≤
        2 * (Q : ℝ) ^ 5 * (matrix_height_constant A.F + number_field_prime_constant A.F + number_field_constant_1 A.F n) := by
      nlinarith [mul_le_mul_of_nonneg_right h_loc_18914 hds]
    have h2 : 2 * (Q : ℝ) ^ 5 * (matrix_height_constant A.F + number_field_prime_constant A.F + number_field_constant_1 A.F n) ≤ J :=
      (mul_le_mul_of_nonneg_right h_loc_13823 hX).trans hJX
    change 4 * ((n : ℝ) ^ 5 * matrix_height_constant A.F + number_field_prime_constant A.F + 2 * number_field_constant_1 A.F n) ≤ (V : ℝ) * J
    nlinarith
  ·
    change 2 * 2 ^ G.r + 2 ≤ 2 ^ (U + 2)
    have h1 : 2 ^ (G.r + 1) ≤ 2 ^ U := Nat.pow_le_pow_right (by norm_num) h_loc_5218
    have h2 : 1 ≤ 2 ^ U := Nat.one_le_two_pow
    rw [pow_succ] at h1
    rw [pow_add]
    omega
  ·
    unfold prime_scale_grid
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  ·
    have hℓ := G.weight
    have hir : (i : ℝ) ≤ G.r := by exact_mod_cast hi
    have h_le_4630 : (G.r : ℝ) + 1 ≤ U := by exact_mod_cast h_loc_5218
    have hp : (2 : ℝ) ^ p ≤ 8 * (U : ℝ) ^ 4 := by exact_mod_cast hpU
    have mul_vec_mem_kernel : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    have h_loc_1200 : G.ℓ * i ≤ G.ℓ * G.r := mul_le_mul_of_nonneg_left hir hℓ.1
    have height_pair_one : 0 ≤ t ^ 2 := by positivity
    have hti : t ^ 2 * i ≤ t ^ 2 * t := mul_le_mul_of_nonneg_left (by linarith) height_pair_one
    have exists_ad_nilpotent_eigenvector_of_row_pairings : (2 : ℝ) ^ p * (10 * t ^ 2) ≤ 80 * t ^ 3 := by
      nlinarith [mul_le_mul_of_nonneg_right (hp.trans (by linarith : 8 * (U : ℝ) ^ 4 ≤ 8 * t)) height_pair_one]
    have height_affine_pair_le : 100 * t ^ 3 ≤ t ^ 4 := by nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ t) 3]
    have h_mem_788 : 8 * J ≤ (V : ℝ) * J := mul_le_mul_of_nonneg_right h_le_1175 h_loc_16021
    have height_bound_prod : 0 ≤ (G.ℓ + 4 * t ^ 2) * i :=
      mul_nonneg (by linarith [hℓ.1]) mul_vec_mem_kernel
    refine hInt (arithmetic_scale S V U J t) (h_arg_7048 h) p _ ?_ hc₀ ?_ ?_ fun z' hz' => h_exists_155 h z' ?_
    · change 2 ≤ 2 ^ (U + 2)
      have : 1 ≤ 2 ^ U := Nat.one_le_two_pow
      rw [pow_add]
      omega
    · change (2 : ℝ) ^ p * (10 * t ^ 2) ≤ (V : ℝ) * J - (G.ℓ + 4 * t ^ 2) * i
      nlinarith
    · change (V : ℝ) * J - (G.ℓ + 4 * t ^ 2) * i ≤ 2 * ((V : ℝ) * J)
      linarith
    · unfold prime_scale_grid
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 (Nat.lt_succ_of_le hi), hz'⟩))

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField

private theorem paired_integrals_le_card_mul_sum {n : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (a : Fin n → ℝ≥0) :
    number_field_zeta_condition.paired_integrals_eq_diagonal n κ a ≤ n * κ * ∑ j, (a j : ℝ) := by
  unfold number_field_zeta_condition.paired_integrals_eq_diagonal
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hj : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  have ha : (0 : ℝ) ≤ a j := (a j).2
  nlinarith [mul_nonneg (mul_nonneg ha hκ) (sub_nonneg.2 hj)]

private theorem card_filter_primes_le (h_loc_6447 : prime_splitting_condition_1) {A : MaskedCoefficientBounds} (W : Finset A.IntegralFieldRealization)
    (B : Finset Nat.Primes) : ((W.filter fun P => P.1 ∈ B).card : ℝ) ≤ B.card * A.dim := by
  classical
  have key : (W.filter fun P => P.1 ∈ B).card ≤ B.card * Module.finrank ℚ A.F := by
    have hmaps : ((W.filter fun P => P.1 ∈ B : Finset A.IntegralFieldRealization) : Set A.IntegralFieldRealization).MapsTo Sigma.fst B :=
      fun P hP => (Finset.mem_filter.1 (Finset.mem_coe.1 hP)).2
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    calc ∑ q ∈ B, ((W.filter fun P => P.1 ∈ B).filter fun P => P.1 = q).card
        ≤ ∑ _q ∈ B, Module.finrank ℚ A.F := Finset.sum_le_sum fun q _ => ?_
      _ = B.card * Module.finrank ℚ A.F := by rw [Finset.sum_const, smul_eq_mul]
    have hinj : Function.Injective (Sigma.mk q : _ → A.IntegralFieldRealization) := sigma_mk_injective
    refine le_trans (Finset.card_le_card (t := (W.preimage (Sigma.mk q)
      (hinj.injOn)).map ⟨Sigma.mk q, hinj⟩) ?_) ?_
    · rintro ⟨q', τ⟩ hx
      simp only [Finset.mem_filter] at hx
      obtain ⟨⟨hW, -⟩, rfl⟩ := hx
      exact Finset.mem_map_of_mem _ (Finset.mem_preimage.2 hW)
    · rw [Finset.card_map]
      exact (h_loc_6447 A.F).1 q _
  unfold MaskedCoefficientBounds.dim
  exact_mod_cast key

private theorem exp_decay_le_rpow {t J : ℝ} (blo_104 : 100 ≤ J) (parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp (-t) ≤ J⁻¹) :
    100 * Real.exp (-10 * t) ≤ J ^ (-1 / 3 : ℝ) := by
  have h_loc_7132 : 0 < J := by linarith
  have h_le_436 : 0 ≤ J⁻¹ := inv_nonneg.2 h_loc_7132.le
  have hJi : J⁻¹ ≤ 1 / 100 := by
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) blo_104
  have e1 : Real.exp (-10 * t) = Real.exp (-t) ^ 10 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have e2 : Real.exp (-t) ^ 10 ≤ J⁻¹ ^ 10 := pow_le_pow_left₀ (Real.exp_pos _).le parabolic_lie_automorphism_exp_of_nilpotent_ad 10
  have spe_100 : 100 * J⁻¹ ^ 10 ≤ J⁻¹ :=
    calc 100 * J⁻¹ ^ 10 = 100 * (J⁻¹ * J⁻¹ ^ 9) := by ring
      _ ≤ 100 * (J⁻¹ * (1 / 100) ^ 9) := by gcongr
      _ ≤ J⁻¹ := by linarith
  have finite_prime_condition_of_max_valuation_diff : J⁻¹ ≤ J ^ (-1 / 3 : ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  rw [e1]
  linarith

private theorem succ_pow_five_le_majorant {J : ℝ} (blo_104 : 4 ≤ J) : J ^ 5 ≤ J ^ (11 / 2 : ℝ) / 2 := by
  have h_loc_7132 : 0 < J := by linarith
  have h_le_3003 : 2 ≤ √J := (Real.le_sqrt (by norm_num) h_loc_7132.le).2 (by linarith)
  have e : J ^ (11 / 2 : ℝ) = J ^ 5 * √J := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_add h_loc_7132]
    congr 1
    norm_num
  rw [e]
  nlinarith [pow_pos h_loc_7132 5]

private theorem exists_discriminant_log_bound {t U n : ℝ} (hU : 100 ≤ U) (h_le_4658 : 10 * n ≤ U) (hUt : U ^ 60 ≤ t) :
    4 / t ^ 3 + 2 / t ^ 4 + √(2 * n) / t ^ 2 ≤ 1 / (2 * U ^ 5) := by
  have h_loc_7893 : 0 < U := by linarith
  have dedekind_valuation : 1 ≤ U := by linarith
  have mem_base_of_mem_dvr_localizations : 1 ≤ t := (one_le_pow₀ dedekind_valuation).trans hUt
  have h_lt_269 : 0 < t := by linarith
  have hsq : √(2 * n) ≤ U :=
    Real.sqrt_le_iff.2
      ⟨h_loc_7893.le, (show 2 * n ≤ U by linarith).trans (le_self_pow₀ dedekind_valuation (by norm_num))⟩
  have e1 : 4 / t ^ 3 ≤ 4 / t :=
    div_le_div_of_nonneg_left (by norm_num) h_lt_269 (le_self_pow₀ mem_base_of_mem_dvr_localizations (by norm_num))
  have e2 : 2 / t ^ 4 ≤ 2 / t :=
    div_le_div_of_nonneg_left (by norm_num) h_lt_269 (le_self_pow₀ mem_base_of_mem_dvr_localizations (by norm_num))
  have spe_100 : √(2 * n) / t ^ 2 ≤ U / t :=
    div_le_div₀ h_loc_7893.le hsq h_lt_269 (le_self_pow₀ mem_base_of_mem_dvr_localizations (by norm_num))
  have h_loc_5311 : (4 : ℝ) ≤ U ^ 54 := by linarith [le_self_pow₀ dedekind_valuation (by norm_num : 54 ≠ 0)]
  have h5 : 0 < U ^ 5 := pow_pos h_loc_7893 5
  have f1 : (6 + U) * (2 * U ^ 5) ≤ 4 * U ^ 6 := by
    have e : U ^ 6 = U * U ^ 5 := by ring
    rw [e]
    nlinarith
  have f2 : 4 * U ^ 6 ≤ U ^ 60 :=
    calc 4 * U ^ 6 ≤ U ^ 54 * U ^ 6 := mul_le_mul_of_nonneg_right h_loc_5311 (by positivity)
      _ = U ^ 60 := by ring
  have finite_prime_condition_of_max_valuation_diff : (6 + U) / t ≤ 1 / (2 * U ^ 5) := by
    rw [div_le_div_iff₀ h_lt_269 (by positivity)]
    linarith
  have integral_polynomial_hypothesis_of_aux_conditions : 4 / t + 2 / t + U / t = (6 + U) / t := by ring
  linarith

private theorem prime_parameter_growth_bound {t U n κ l J V z M : ℝ} (hU : 100 ≤ U) (h_le_4658 : 10 * n ≤ U) (hUt : U ≤ t)
    (h_loc_8506 : 0 ≤ κ) (hκ : κ ≤ 2 / 5 * l ^ 2) (blo_104 : 0 ≤ J) (hV : 1 ≤ V) (h_loc_8439 : 0 ≤ z)
    (h_loc_11508 : z ≤ V * J / U ^ 4) (hM : M ≤ n * κ * z) :
    (1 + 3 / √t) * M + l ^ 2 * J / t ^ 13 ≤ l ^ 2 * (V * J) / U ^ 3 / 2 := by
  have h_loc_7893 : 0 < U := by linarith
  have mem_base_of_mem_dvr_localizations : 1 ≤ t := by linarith
  have h_lt_269 : 0 < t := by linarith
  have h_mem_788 : l ^ 2 * J / t ^ 13 ≤ l ^ 2 * (V * J) / t ^ 13 := by
    gcongr
    nlinarith
  suffices h : (1 + 3 / √t) * M + l ^ 2 * (V * J) / t ^ 13 ≤ l ^ 2 * (V * J) / U ^ 3 / 2 by linarith
  have blo_104 : 0 ≤ V * J := by positivity
  set X : ℝ := l ^ 2 * (V * J) with hX
  have h_loc_24386 : 0 ≤ X := by positivity
  have h_mem_1528 : 0 ≤ X / U ^ 3 := by positivity
  have h_loc_24654 : 3 ≤ √t := (Real.le_sqrt (by norm_num) h_lt_269.le).2 (by linarith)
  have h_le_6572 : 0 ≤ 1 + 3 / √t := by positivity
  have hfac : 1 + 3 / √t ≤ 2 := by
    have : 3 / √t ≤ 1 := (div_le_one (by linarith)).2 h_loc_24654
    linarith
  have h_le_4369 : n * κ * z ≤ 1 / 25 * (X / U ^ 3) :=
    calc n * κ * z ≤ (U / 10 * (2 / 5 * l ^ 2)) * (V * J / U ^ 4) :=
          mul_le_mul (mul_le_mul (by linarith) hκ h_loc_8506 (by positivity)) h_loc_11508 h_loc_8439 (by positivity)
      _ = 1 / 25 * (X / U ^ 3) := by rw [hX]; field_simp; ring
  have h_le_4474 : 50 * U ^ 3 ≤ t ^ 13 :=
    calc 50 * U ^ 3 ≤ U * U ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = U ^ 4 := by ring
      _ ≤ t ^ 4 := pow_le_pow_left₀ h_loc_7893.le hUt 4
      _ ≤ t ^ 13 := pow_le_pow_right₀ mem_base_of_mem_dvr_localizations (by norm_num)
  have h_le_3595 : X / t ^ 13 ≤ 1 / 50 * (X / U ^ 3) :=
    calc X / t ^ 13 ≤ X / (50 * U ^ 3) := div_le_div_of_nonneg_left h_loc_24386 (by positivity) h_le_4474
      _ = 1 / 50 * (X / U ^ 3) := by ring
  have h1 : (1 + 3 / √t) * M ≤ (1 + 3 / √t) * (1 / 25 * (X / U ^ 3)) :=
    mul_le_mul_of_nonneg_left (hM.trans h_le_4369) h_le_6572
  have h2 : (1 + 3 / √t) * (1 / 25 * (X / U ^ 3)) ≤ 2 * (1 / 25 * (X / U ^ 3)) :=
    mul_le_mul_of_nonneg_right hfac (by positivity)
  linarith

theorem number_field_prime_principle : core_uniqueness_2 := by
  classical
  intro h_loc_6447 h_arg_14732 polynomial_product_bound_holds A n S₀ S b C Q V U p j₀ J t G Ω hpre z hz j Z int_109
  dsimp only [arithmetic_scale, ArithmeticScaleData.h, ArithmeticScaleData.ε]
  obtain ⟨-, -, parabolic_lie_automorphism_exp_of_nilpotent_ad, ⟨h_arg_3286, -, -⟩, -, -, -, -, -, -, -, -⟩ := polynomial_product_bound_holds hpre
  obtain ⟨hzt, -, h_loc_11508⟩ := (h_arg_14732 A.F n Q V U p j₀ J t G hpre.par).1 z hz
  obtain ⟨h_le_8450, -, h_le_2579, h_le_1175, hUt⟩ := hpre.par.hundred_le_Q
  have h_loc_3196 : Q ^ 100 ≤ U := (Nat.le_mul_of_pos_right _ (by omega)).trans h_arg_3286
  have h_le_4658 : 10 * n ≤ U :=
    calc 10 * n ≤ Q * Q := Nat.mul_le_mul (by omega) h_le_2579
      _ = Q ^ 2 := (sq Q).symm
      _ ≤ Q ^ 100 := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ U := h_loc_3196
  have h_mem_608 : Q ≤ Q ^ 100 := Nat.le_self_pow (by norm_num) Q
  have h_loc_270 : (100 : ℝ) ≤ U := by exact_mod_cast (show 100 ≤ U by omega)
  have dedekind_valuation : (1 : ℝ) ≤ U := by linarith
  have h_loc_19908 : 10 * (n : ℝ) ≤ U := by exact_mod_cast h_le_4658
  have h_loc_16967 : (U : ℝ) ≤ t := (le_self_pow₀ dedekind_valuation (by norm_num)).trans hUt
  have mem_base_of_mem_dvr_localizations : (1 : ℝ) ≤ t := by linarith
  have hKW : E.PrimeResidueEstimates.residue_index n * 530 ≠ 0 := by unfold E.PrimeResidueEstimates.residue_index; omega
  have htJ : t ≤ J := (le_self_pow₀ mem_base_of_mem_dvr_localizations hKW).trans hpre.par.level.2.1
  have h_loc_12725 : (100 : ℝ) ≤ J := by linarith
  have h_loc_7132 : (0 : ℝ) < J := by linarith
  set a : Unit × Fin n → ℝ≥0 := Pi.single ((), j) 1 with ha
  have hsum : ∑ x, (a x : ℝ) = 1 := by
    rw [← NNReal.coe_sum, ha, Finset.sum_pi_single']
    simp
  have uniform_point_valuation_bound : (Fintype.card Unit : ℝ) * n ≤ t ^ 7 := by
    rw [Fintype.card_unit, Nat.cast_one, one_mul]
    exact (show (n : ℝ) ≤ t by linarith).trans (le_self_pow₀ mem_base_of_mem_dvr_localizations (by norm_num))
  have hst : ∑ x, (a x : ℝ) ≤ t ^ 3 := by rw [hsum]; exact one_le_pow₀ mem_base_of_mem_dvr_localizations
  have h_mem_233 : z ∈ S₀.sizes := by rw [hpre.sizes]; exact hz
  obtain ⟨y₀, filtered_interpolant, h_le_3634, -, hD, h_loc_4793⟩ := E.SubmoduleLimitModel.prime_residue_condition_holds_13.2 S₀ b C J t Z (fun _ => z) 0 a hpre.num
    hpre.exi_138 (fun _ => ⟨h_mem_233, E.residue_measure_theorem.2.1 Z _ 0 int_109 ()⟩) (Real.rpow_nonneg h_loc_7132.le _) uniform_point_valuation_bound hst
  obtain ⟨h_arg_14152, h_arg_935, hD'⟩ := S.exists_bihomogeneous_coordinates.box.ext y₀ _ filtered_interpolant h_le_3634
  have homogeneous_pred : S.lam = S₀.lam := hpre.above.eq.2.2.2.1
  refine ⟨A.B.extend_derivation_fraction_field y₀, _, ⟨h_arg_14152, h_arg_935, hD'.trans ?_⟩, ?_⟩
  · rw [homogeneous_pred]
    have h_loc_8439 : 0 ≤ z := (sq_nonneg t).trans hzt
    have h_loc_18941 : ∑ α : Unit, number_field_zeta_condition.paired_integrals_eq_diagonal n S₀.κ (fun j' => a (α, j')) * z ≤ n * S₀.κ * z := by
      rw [Fintype.sum_unique]
      have h1 : ∑ j', (a ((default : Unit), j') : ℝ) = 1 := by
        rw [← hsum, Fintype.sum_prod_type, Fintype.sum_unique fun x : Unit => ∑ y, (a (x, y) : ℝ)]
      have h2 := paired_integrals_le_card_mul_sum S₀.parameter_nonneg_4 (fun j' => a ((default : Unit), j'))
      rw [h1, mul_one] at h2
      exact mul_le_mul_of_nonneg_right h2 h_loc_8439
    have hV1 : (1 : ℝ) ≤ V := by exact_mod_cast (show 1 ≤ V by omega)
    exact hD.trans (prime_parameter_growth_bound h_loc_270 h_loc_19908 h_loc_16967 S₀.parameter_nonneg_4
      (hpre.num.exists_integral_lift_of_integer.2.1.trans hpre.num.exists_integral_lift_of_integer.2.2.2) h_loc_7132.le hV1 h_loc_8439 h_loc_11508 h_loc_18941)
  · obtain ⟨B, h_le_2768, hB⟩ := h_loc_4793
    refine ⟨S.W.filter fun P => P.1 ∈ B, ?_, fun P hP h_loc_24806 => ⟨?_, fun H hH => ?_⟩⟩
    · have hdim : (0 : ℝ) ≤ A.dim := zero_le_one.trans A.one_le_dim
      calc ((S.W.filter fun P => P.1 ∈ B).card : ℝ) ≤ B.card * A.dim :=
            card_filter_primes_le h_loc_6447 S.W B
        _ ≤ J ^ 5 * A.dim := mul_le_mul_of_nonneg_right h_le_2768 hdim
        _ ≤ J ^ (11 / 2 : ℝ) / 2 * A.dim :=
            mul_le_mul_of_nonneg_right (succ_pow_five_le_majorant (by linarith)) hdim
    · unfold projective_direction_relation IntegralDifferentialBasis
      rw [linearIndependent_unique_iff]
      intro h
      have h1 := congrFun h ()
      simp at h1
    · have hP₀ : P.1 ∈ S₀.W := hpre.above.mem P hP
      have h_loc_13053 : P.1 ∉ B := fun h => h_loc_24806 (Finset.mem_filter.2 ⟨hP, h⟩)
      have h_loc_3059 : E.modular_observable_condition ((P.1 : ℕ) ^ n) Z H (J ^ (-1 / 3 : ℝ)) :=
        ⟨hH.1, hH.2.trans (exp_decay_le_rpow h_loc_12725 parabolic_lie_automorphism_exp_of_nilpotent_ad)⟩
      have h1 : dist (A.A₀.map_105 P.1 y₀) (S₀.ζ P.1 H a) ≤
          S₀.lam * (4 * ∑ x, (a x : ℝ) / t ^ 3 + (1 + ∑ x, (a x : ℝ)) / t ^ 4) :=
        hB P.1 hP₀ h_loc_13053 H h_loc_3059
      have h2 : dist (S₀.ζ' P.1 H a) (S₀.ζ P.1 H a) ≤ S₀.residue_coordinate_1 * ∑ x, (a x : ℝ) :=
        S₀.mab_100 P.1 hP₀ H a hH.1
      have exists_ad_nilpotent_eigenvector_of_row_pairings : S.field_range_le_of_ratios_generate (fun _ _ => (1 : A.Pol_101)) a P H = S₀.ζ' P.1 H a := by
        have h_loc_21243 : (Matrix.of fun (_ : Unit) (_ : Unit) => P.2 (1 : A.Pol_101)) = 1 := by
          ext
          simp
        rw [SubobjectIntervalQuotient.field_range_le_of_ratios_generate, h_loc_21243, (S.cont P hP).exists_nonsingular_derivative_matrix.base H a hH.1, hpre.above.zeta]
      rw [MaskedCoefficientBounds.residue_map_extend, exists_ad_nilpotent_eigenvector_of_row_pairings, homogeneous_pred]
      have h_loc_21736 : dist (A.A₀.map_105 P.1 y₀) (S₀.ζ P.1 H a) ≤ S₀.lam * (4 / t ^ 3 + 2 / t ^ 4) :=
        h1.trans_eq (by rw [← Finset.sum_div, hsum]; ring)
      rw [hsum, mul_one] at h2
      have hX : S₀.residue_coordinate_1 ≤ √(2 * n) * S₀.lam / t ^ 2 := hpre.num.residue_coordinate_1.2
      have h_lt_325 : (0 : ℝ) ≤ S₀.lam := S₀.lam.2
      have key := mul_le_mul_of_nonneg_left (exists_discriminant_log_bound h_loc_270 h_loc_19908 hUt) h_lt_325
      have e : (S₀.lam : ℝ) * (4 / t ^ 3 + 2 / t ^ 4 + √(2 * (n : ℝ)) / t ^ 2) =
          S₀.lam * (4 / t ^ 3 + 2 / t ^ 4) + √(2 * n) * S₀.lam / t ^ 2 := by ring
      have e' : (S₀.lam : ℝ) * (1 / (2 * (U : ℝ) ^ 5)) = S₀.lam / (U : ℝ) ^ 5 / 2 := by ring
      have h3 := dist_triangle (A.A₀.map_105 P.1 y₀) (S₀.ζ P.1 H a) (S₀.ζ' P.1 H a)
      rw [dist_comm (S₀.ζ P.1 H a)] at h3
      linarith only [h_loc_21736, h2, hX, key, e, e', h3]

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

end

end
