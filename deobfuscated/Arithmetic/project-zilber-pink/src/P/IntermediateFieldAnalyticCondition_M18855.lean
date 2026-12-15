module

public import P.ExistsDifferentiablePrimeCorrection_M64602
public import P.DedekindZetaEqExpPrimeSum_M48857
public import P.GaloisPrimeWeightCondition_M48539
public import P.TendstoConstDivLogNhdsGtZero_M18924
public import P.PrimeTsumEqLseries_M42143
public import P.IsOpenRightHalfPlane_M66954
public import P.PrimeSumDerivativePoleOne_M15506

@[expose] public section

namespace com_125

open Complex LSeries NumberField

open scoped Classical in
theorem intermediate_field_analytic_condition_2 (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
    (K : IntermediateField ℚ L)
    (h : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → shift_density_condition (galois_prime_weight L) (exceptional_primes L) δ) :
    number_field_strip_condition K (1 / 2) := by
  set n : ℕ := Module.finrank ℚ L
  set transform_lift_condition_1 : Finset (L ≃ₐ[ℚ] L) := Finset.univ.filter (· ∈ K.fixingSubgroup)
  set m : ℕ := Nat.card K.fixingSubgroup
  have h_loc_7136 : transform_lift_condition_1.card = m := by
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun c => by simp [transform_lift_condition_1])
  have hm0 : 0 < m := Nat.card_pos
  have form_nonneg_of_mem : 0 < n := Module.finrank_pos
  have hcard : Fintype.card (L ≃ₐ[ℚ] L) = n := by
    rw [← Nat.card_eq_fintype_card]
    exact IsGalois.card_aut_eq_finrank ℚ L
  obtain ⟨h_ne_zero_710, h_loc_10928, -⟩ := galois_prime_weight_condition L
  have h_loc_12861 : ∀ p, ∑ c ∈ transform_lift_condition_1, galois_prime_weight L c p ≤ 1 := fun p =>
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ transform_lift_condition_1)
      fun c _ _ => h_ne_zero_710 c p).trans (h_loc_10928 p)
  have h_le_7405 : ∀ c p, galois_prime_weight L c p ≤ 1 := fun c p =>
    (Finset.single_le_sum (fun c _ => h_ne_zero_710 c p) (Finset.mem_univ c)).trans (h_loc_10928 p)
  set D : ℕ := (discr L).natAbs
  have hD0 : D ≠ 0 := by simp [D, discr_ne_zero]
  set S : Finset ℕ := Finset.range (D + 1)
  set r : ℕ → ℝ := fun p => (prime_field_degree K p : ℝ) with hr
  have h_loc_18314 : ∀ p, p.Prime → ¬ p ∣ D → r p = n / m * ∑ c ∈ transform_lift_condition_1, galois_prime_weight L c p := by
    intro p hp h_loc_2611
    exact prime_weight_fixing_subgroup L K hp (fun hd => h_loc_2611 (Int.natCast_dvd.1 hd))
  have hoff : ∀ p ∉ S, p.Prime → r p - n / m * ∑ c ∈ transform_lift_condition_1, galois_prime_weight L c p = 0 := by
    intro p hpS hp
    have h_loc_2611 : ¬ p ∣ D := fun hd => hpS (Finset.mem_range.2 (Nat.lt_succ_of_le
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hD0) hd)))
    rw [h_loc_18314 p hp h_loc_2611, sub_self]
  set complex_function_space : ℕ → ℂ := lseries_deriv_coeff fun p => (prime_field_degree K p : ℂ) with hfK
  set a : (L ≃ₐ[ℚ] L) → ℕ → ℂ := fun c => lseries_deriv_coeff fun p => (galois_prime_weight L c p : ℂ) with ha
  set g : ℕ → ℂ := fun p => ((r p - n / m * ∑ c ∈ transform_lift_condition_1, galois_prime_weight L c p : ℝ) : ℂ) with hg
  have h_le_396 : ∀ p ∉ S, p.Prime → g p = 0 := fun p hpS hp => by
    simp only [g, hoff p hpS hp, ofReal_zero]
  have computability_principle_3 : ∀ p, p.Prime → ‖(prime_field_degree K p : ℂ)‖ ≤ n + ∑ q ∈ S, r q := by
    intro p hp
    rw [norm_natCast]
    change r p ≤ _
    have hS0 : 0 ≤ ∑ q ∈ S, r q := Finset.sum_nonneg fun q _ => Nat.cast_nonneg _
    by_cases h_loc_2611 : p ∣ D
    · have hpS : p ∈ S := Finset.mem_range.2 (Nat.lt_succ_of_le
        (Nat.le_of_dvd (Nat.pos_of_ne_zero hD0) h_loc_2611))
      have := Finset.single_le_sum (f := r) (fun q _ => Nat.cast_nonneg _) hpS
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    · rw [h_loc_18314 p hp h_loc_2611]
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm0
      have hnm : (n : ℝ) / m ≤ n := div_le_self (Nat.cast_nonneg n) hm1
      have := mul_le_mul_of_nonneg_left (h_loc_12861 p) (div_nonneg (Nat.cast_nonneg n)
        (Nat.cast_nonneg m))
      linarith
  have hab : ∀ c p, p.Prime → ‖(galois_prime_weight L c p : ℂ)‖ ≤ 1 := fun c p _ => by
    rw [norm_real, Real.norm_eq_abs, abs_of_nonneg (h_ne_zero_710 c p)]
    exact h_le_7405 c p
  have hsplit : logMul complex_function_space = (n / m : ℂ) • (∑ c ∈ transform_lift_condition_1, logMul (a c)) + logMul (lseries_deriv_coeff g) := by
    funext k
    simp only [logMul, hfK, ha, hg, lseries_deriv_coeff, Pi.add_apply, Pi.smul_apply, Finset.sum_apply,
      smul_eq_mul]
    split_ifs with hk
    · push_cast [hr]
      rw [← Finset.mul_sum]
      ring
    · simp
  have h_le_4483 : logMul (lseries_deriv_coeff g) = lseries_deriv_coeff fun p => log p * g p := by
    funext k
    simp only [logMul, lseries_deriv_coeff]
    split_ifs <;> simp
  have h_le_5901 : ∀ p ∉ S, p.Prime → log p * g p = 0 := fun p hpS hp => by rw [h_le_396 p hpS hp, mul_zero]
  have hE : Differentiable ℂ (LSeries (logMul (lseries_deriv_coeff g))) := by
    rw [h_le_4483]
    exact differentiable_lseries_finite_prime_support h_le_5901
  have hQ := exceptional_primes_condition L
  have h_loc_13492 := galois_prime_weight_condition L
  have hcont : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ∃ G : ℂ → ℂ,
      DifferentiableOn ℂ G {w : ℂ | 1 - δ < w.re} ∧
        ∀ w : ℂ, 1 < w.re → G w = LSeries (logMul complex_function_space) w - 1 / (w - 1) := by
    intro δ hδ prime_measure_eq_3
    choose u hud hu using fun c =>
      exists_differentiable_prime_correction h_loc_13492 hQ hδ prime_measure_eq_3.le (h δ hδ prime_measure_eq_3) c
    refine ⟨fun w => (n / m : ℂ) * ∑ c ∈ transform_lift_condition_1, u c w + LSeries (logMul (lseries_deriv_coeff g)) w, ?_, ?_⟩
    · exact ((DifferentiableOn.fun_sum fun c _ => hud c).const_mul _).add hE.differentiableOn
    · intro w hw
      have hsa : ∀ c, LSeriesSummable (logMul (a c)) w := fun c =>
        summable_log_mul_deriv_coeff (hab c) hw
      have hsg : LSeriesSummable (logMul (lseries_deriv_coeff g)) w :=
        summable_log_mul_deriv_coeff (norm_prime_le_sum_support h_le_396) hw
      have huc : ∀ c, LSeries (logMul (a c)) w = u c w + 1 / (n : ℂ) / (w - 1) := fun c => by
        have e1 := prime_tsum_eq_lseries (fun k => (galois_prime_weight L c k * Real.log k : ℂ)) w
        have e2 := log_mul_prime_sequence (galois_prime_weight L c)
        rw [hu c w hw, hcard, e1, show a c = lseries_deriv_coeff fun k => (galois_prime_weight L c k : ℂ) from rfl, e2]
        ring
      rw [hsplit, LSeries_add ((LSeriesSummable.sum fun c _ => hsa c).smul _) hsg, LSeries_smul,
        LSeries_sum fun c _ => hsa c]
      simp only [huc, Finset.sum_add_distrib, Finset.sum_const, h_loc_7136, nsmul_eq_mul]
      have hw1 : w - 1 ≠ 0 := by
        intro h0
        have := congrArg Complex.re h0
        simp only [sub_re, one_re, zero_re] at this
        linarith
      have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast form_nonneg_of_mem.ne'
      have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
      field_simp
      ring
  obtain ⟨G, h_loc_19712, h_loc_23403⟩ := exists_half_plane_extension hcont
  obtain ⟨log_height_linear_family, h_le_545, hζ⟩ := dedekind_zeta_eq_exp_prime_sum K
  have habs : abscissaOfAbsConv complex_function_space ≤ 1 := abscissa_deriv_coeff_le_one computability_principle_3
  refine prime_sum_derivative_pole_one K (P := LSeries complex_function_space) (h := log_height_linear_family) (G := G) h_le_545 h_loc_19712
    (fun w hw => ?_) (fun w hw => ?_)
  · have hd := LSeries_hasDerivAt (f := complex_function_space) (s := w) (habs.trans_lt (by exact_mod_cast hw))
    convert hd using 1
    rw [h_loc_23403 w hw]
    ring
  · have spe_100 := prime_tsum_eq_lseries (fun k => (prime_field_degree K k : ℂ)) w
    rw [hζ w hw, spe_100]

end com_125
