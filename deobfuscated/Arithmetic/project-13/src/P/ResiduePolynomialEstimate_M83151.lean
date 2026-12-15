import P.PrimeResidueOfResidueMeasure_M44110

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.SubmoduleLimitModel.InseparableResidueComparison.FiniteScaleParameters
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.E w_arith.E.SubmoduleLimitModel

theorem residue_polynomial_estimate {n : ℕ} {σ : Type} [Fintype σ] (J t residue_polynomial_1 : ℝ) (z : σ → ℝ)
    (blo_104 : 20 ≤ J) (exh_100 : Real.log J ≤ t) (ht : 11 * (n : ℝ) + 20 ≤ t) (h_loc_11775 : residue_polynomial_1 = 11 * t)
    (hz : ∀ α, t ^ 2 ≤ z α) (hcard : (Fintype.card σ : ℝ) ≤ J) :
    ∑ α, 2 * Real.exp (n * residue_polynomial_1 - z α) ≤ J⁻¹ := by
  have h_loc_16021 : 0 < J := by linarith
  have h_le_8402 : 0 ≤ Real.log J := Real.log_nonneg (by linarith)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have exc_101 : 0 ≤ t := by linarith
  have h3 : 3 * Real.log J = Real.log (J ^ 3) := by rw [Real.log_pow]; norm_num
  have hw : Real.exp (-(3 * Real.log J)) = (J ^ 3)⁻¹ := by
    rw [Real.exp_neg, h3, Real.exp_log (by positivity)]
  have h_loc_5629 : ∀ α, 2 * Real.exp (n * residue_polynomial_1 - z α) ≤ 2 * (J ^ 3)⁻¹ := by
    intro α
    rw [← hw]
    have h1 : (n : ℝ) * residue_polynomial_1 - z α ≤ -(3 * Real.log J) := by
      rw [h_loc_11775]
      have := hz α
      nlinarith [mul_nonneg exc_101 (sub_nonneg.2 ht)]
    have := Real.exp_le_exp.mpr h1
    linarith
  have hc0 : (0 : ℝ) ≤ 2 * (J ^ 3)⁻¹ := by positivity
  calc ∑ α, 2 * Real.exp (n * residue_polynomial_1 - z α) ≤ ∑ _α : σ, 2 * (J ^ 3)⁻¹ :=
        Finset.sum_le_sum fun α _ => h_loc_5629 α
    _ = (Fintype.card σ : ℝ) * (2 * (J ^ 3)⁻¹) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ J * (2 * (J ^ 3)⁻¹) := mul_le_mul_of_nonneg_right hcard hc0
    _ = 2 / J * J⁻¹ := by field_simp <;> ring
    _ ≤ 1 * J⁻¹ := by
        have : 2 / J ≤ 1 := by rw [div_le_one h_loc_16021]; linarith
        exact mul_le_mul_of_nonneg_right this (inv_nonneg.2 h_loc_16021.le)
    _ = J⁻¹ := one_mul _

theorem finite_family_of_prime_residue (hR : prime_residue_class_condition_1) : derivative_support_condition := by
  obtain ⟨h_mem_2065, -⟩ := hR
  intro A d n S σ _ _ b C J t Z z π hN hB hC hz hcard
  have h := h_mem_2065 S Z z π hC
  have hs := residue_polynomial_estimate (n := n) J t S.residue_polynomial_1 z hB.scale_power_mul_succ_le hB.derivation_bound_of_gauss_valuation hB.two_le_order.2.1 hN.residue_polynomial_1 hz hcard
  unfold Inv_100 ThresholdIndexedPath.hol_101 at h ⊢
  obtain ⟨B, hBc, hq⟩ := h
  refine ⟨B, hBc, fun P hP h_loc_24806 => ?_⟩
  obtain ⟨E, number_field_polynomial_4, double_block_equiv_1⟩ := hq P hP h_loc_24806
  exact ⟨E, number_field_polynomial_4, double_block_equiv_1.trans (by linarith)⟩

theorem finite_set_principle : derivative_support_of_prime_residue := fun _ _ hR => finite_family_of_prime_residue hR

theorem tol (J : ℝ) (blo_104 : 64 ≤ J) :
    J⁻¹ ^ 4 + J ^ (-1 / 2 : ℝ) ≤ J ^ (-1 / 3 : ℝ) ∧ 2 * J ^ (-1 / 3 : ℝ) ≤ 1 / 2 := by
  have h_loc_16021 : 0 < J := by linarith
  obtain ⟨s, hs⟩ : ∃ s, s = J ^ (-1 / 6 : ℝ) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := hs ▸ Real.rpow_nonneg h_loc_16021.le _
  have ten_101 : ∀ k : ℕ, s ^ k = J ^ (-1 / 6 * (k : ℝ)) := by
    intro k; rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul h_loc_16021.le]
  have abv_100 : s ^ 6 = J⁻¹ := by
    rw [ten_101, show (-1 / 6 * ((6 : ℕ) : ℝ)) = -1 by norm_num, Real.rpow_neg_one]
  have h2 : s ^ 2 = J ^ (-1 / 3 : ℝ) := by
    rw [ten_101, show (-1 / 6 * ((2 : ℕ) : ℝ)) = -1 / 3 by norm_num]
  have h3 : s ^ 3 = J ^ (-1 / 2 : ℝ) := by
    rw [ten_101, show (-1 / 6 * ((3 : ℕ) : ℝ)) = -1 / 2 by norm_num]
  have hJi : J⁻¹ ≤ 1 / 64 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) blo_104
  have h_loc_2946 : s ≤ 1 / 2 := by
    by_contra h
    push_neg at h
    have : (1 / 2 : ℝ) ^ 6 < s ^ 6 := by gcongr
    rw [abv_100] at this
    norm_num at this
    linarith
  have h_loc_19667 : J⁻¹ ^ 4 = s ^ 2 * s ^ 22 := by rw [← abv_100, ← pow_mul, ← pow_add]
  have h_loc_5346 : s ^ 22 ≤ 1 / 2 := (pow_le_of_le_one hs0 (by linarith) (by norm_num)).trans h_loc_2946
  rw [← h2, ← h3, h_loc_19667]
  have det_eq_weight_two_minor : 0 ≤ s ^ 2 := by positivity
  constructor
  · have e : s ^ 3 = s ^ 2 * s := by ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left h_loc_5346 det_eq_weight_two_minor, mul_le_mul_of_nonneg_left h_loc_2946 det_eq_weight_two_minor]
  · nlinarith [mul_le_mul_of_nonneg_left h_loc_2946 hs0]

theorem paired_integral_sum_expansion {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : ThresholdIndexedPath d n) {σ : Type} [Fintype σ]
    [DecidableEq σ]
    (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) :
    backward_orbit_weight_2 S z a = (1 + S.hL) * ∑ α, paired_integrals_eq_diagonal n S.κ (fun j => a (α, j)) * z α + S.galois_integral_label * ∑ x, (a x : ℝ) +
      Fintype.card (σ × Fin n) * (2 * S.c₀ * (S.ThetaAdditionLaw : ℝ) ^ 2) := by
  unfold backward_orbit_weight_2
  congr 1
  simp only [number_field_zeta_condition.paired_integrals_eq_diagonal, Finset.mul_sum, Finset.sum_mul, Fintype.sum_prod_type]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem integral_comparison_of_nonneg {n : ℕ} {σ : Type} [Fintype σ] (κ : ℝ) (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) :
    ∑ α, paired_integrals_eq_diagonal n κ (fun j => a (α, j)) * z α = ∑ x : σ × Fin n,
        (a x : ℝ) * (((x.2 : ℕ) + 1) * κ * z x.1) := by
  simp only [number_field_zeta_condition.paired_integrals_eq_diagonal, Finset.sum_mul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => ?_
  ring

set_option maxHeartbeats 1600000 in
theorem finite_index_bound_of_residue_conditions (hW : prime_residue_condition_7) (hR : prime_residue_class_condition_1) : derivative_expansion_condition := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h_le_7064⟩ := hW
  obtain ⟨-, -, -, -, -, -, -, -, h_loc_3842, -, h_le_1485, -⟩ := hR
  intro A d n S σ _ _ b C J t Z z π a hN hB hz hπ hcard ha
  obtain ⟨-, trace_bound_of_entry_bounds, h_loc_11946⟩ := h_le_7064 S b C J t hN hB
  have form_nonneg_of_mem : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h_loc_14153 := hB.two_le_order.2.1
  have h_loc_14708 : 20 ≤ t := by linarith
  have mem_base_of_mem_dvr_localizations : 1 ≤ t := by linarith
  have exc_101 : 0 ≤ t := by linarith
  have hnt : (n : ℝ) ≤ t := by linarith
  have hb20 : 20 ≤ b := hB.twenty_le_exponent
  have h_le_6500 : t ^ (10 * (b + 30)) ≤ J := hB.parameter_pow_le
  have htJ : t ^ 2 ≤ J := (pow_le_pow_right₀ mem_base_of_mem_dvr_localizations (by omega)).trans h_le_6500
  have h_le_220 : 400 ≤ J := by nlinarith
  have h_loc_16021 : 0 < J := by linarith
  have ha0 : 0 ≤ ∑ x, (a x : ℝ) := Finset.sum_nonneg fun x _ => (a x).2
  have hax : ∀ x, (a x : ℝ) ≤ t ^ 3 := fun x =>
    (Finset.single_le_sum (f := fun y => (a y : ℝ)) (fun y _ => (a y).2)
        (Finset.mem_univ x)).trans ha
  have hK : (Fintype.card (σ × Fin n) : ℝ) ≤ t ^ 7 := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; exact hcard
  have hK0 : (0 : ℝ) ≤ Fintype.card (σ × Fin n) := Nat.cast_nonneg _
  have h_le_2731 : (0 : ℝ) ≤ t ^ b := by positivity
  have coefficient_norm_4 : t ^ b ≤ (S.lam : ℝ) := by rw [hN.lam]; exact Nat.le_ceil _
  have hL2 : (S.lam : ℝ) ≤ t ^ b + 1 := by rw [hN.lam]; exact (Nat.ceil_lt_add_one h_le_2731).le
  have h_lt_325 : (0 : ℝ) ≤ S.lam := S.lam.2
  have h_loc_1890 : 1 ≤ t ^ b := one_le_pow₀ mem_base_of_mem_dvr_localizations
  obtain ⟨h_arg_13640, h_arg_3161⟩ := tol J (by linarith)
  have hp0 : 0 ≤ J ^ (-1 / 3 : ℝ) := Real.rpow_nonneg h_loc_16021.le _
  have log_height_linear_family : 0 ≤ J ^ (-1 / 2 : ℝ) := Real.rpow_nonneg h_loc_16021.le _
  have hπ' : max π 0 ≤ J ^ (-1 / 2 : ℝ) := max_le hπ log_height_linear_family
  have hz' : ∀ α, z α ∈ S.sizes ∧ Sized_1 (Z α) (z α) (max π 0) := fun α =>
    ⟨(hz α).1, (hz α).2.1, (hz α).2.2.trans (le_max_left _ _)⟩
  have tan_101 : 0 ≤ S.weight_eq_inv_fourth + max π 0 + J ^ (-1 / 3 : ℝ) := by
    have := hN.weight_eq_inv_fourth.1; have := le_max_right π 0; linarith
  have tangent_size_one_of_height_axioms : S.weight_eq_inv_fourth + max π 0 + J ^ (-1 / 3 : ℝ) ≤ 2 * J ^ (-1 / 3 : ℝ) := by
    have := hN.weight_eq_inv_fourth.2; linarith
  have h_le_3097 : S.weight_eq_inv_fourth + max π 0 + J ^ (-1 / 3 : ℝ) ≤ 1 / 2 := by linarith
  have hρ := hN.residue_parameter_eq
  have hr : ∀ x, ⌈(a x : ℝ) * S.residue_parameter_eq⌉₊ + 1 ≤ ⌈t ^ 3 * (S.residue_parameter_eq : ℝ)⌉₊ + 1 := fun x =>
    Nat.add_le_add_right (Nat.ceil_mono (mul_le_mul_of_nonneg_right (hax x) (Nat.cast_nonneg _))) 1
  have hrR : ((⌈t ^ 3 * (S.residue_parameter_eq : ℝ)⌉₊ + 1 : ℕ) : ℝ) ≤ t ^ (b + 8) + 2 := by
    have h1 := Nat.ceil_lt_add_one (mul_nonneg (pow_nonneg exc_101 3) (Nat.cast_nonneg S.residue_parameter_eq))
    have h2 : t ^ 3 * (S.residue_parameter_eq : ℝ) ≤ t ^ (b + 8) := by
      calc t ^ 3 * (S.residue_parameter_eq : ℝ) ≤ t ^ 3 * t ^ (b + 5) := mul_le_mul_of_nonneg_left hρ (by positivity)
        _ = t ^ (b + 8) := by ring
    push_cast
    linarith
  have hKr : (((Fintype.card (σ × Fin n)) * (⌈t ^ 3 * (S.residue_parameter_eq : ℝ)⌉₊ + 1) : ℕ) : ℝ) ≤
      t ^ (b + 16) := by
    rw [Nat.cast_mul]
    have h1 : (Fintype.card (σ × Fin n) : ℝ) * ((⌈t ^ 3 * (S.residue_parameter_eq : ℝ)⌉₊ + 1 : ℕ) : ℝ) ≤
        t ^ 7 * (t ^ (b + 8) + 2) :=
      mul_le_mul hK hrR (Nat.cast_nonneg _) (by positivity)
    have e1 : t ^ 7 * (t ^ (b + 8) + 2) = t ^ (b + 15) + 2 * t ^ 7 := by ring
    have e2 : t ^ (b + 16) = t * t ^ (b + 15) := by ring
    have h7 : t ^ 7 ≤ t ^ (b + 15) := pow_le_pow_right₀ mem_base_of_mem_dvr_localizations (by omega)
    have hpos : 0 ≤ t ^ (b + 15) := by positivity
    nlinarith
  have h4 : (t ^ (b + 16)) ^ 4 ≤ J := by
    calc (t ^ (b + 16)) ^ 4 = t ^ (4 * b + 64) := by ring
      _ ≤ t ^ (10 * (b + 30)) := pow_le_pow_right₀ mem_base_of_mem_dvr_localizations (by omega)
      _ ≤ J := h_le_6500
  have denominator_mul_height_le_prod : t ^ (b + 16) ≤ J ^ (1 / 4 : ℝ) := by
    calc t ^ (b + 16) = ((t ^ (b + 16)) ^ 4) ^ ((4 : ℕ) : ℝ)⁻¹ :=
          (Real.pow_rpow_inv_natCast (by positivity) (by norm_num)).symm
      _ ≤ J ^ ((4 : ℕ) : ℝ)⁻¹ := Real.rpow_le_rpow (by positivity) h4 (by positivity)
      _ = J ^ (1 / 4 : ℝ) := by norm_num
  have h_le_8075 : Fintype.card (σ × Fin n) * (⌈t ^ 3 * (S.residue_parameter_eq : ℝ)⌉₊ + 1) ≤ S.ThetaAdditionLaw := by
    rw [hN.ThetaAdditionLaw]; exact Nat.le_floor (hKr.trans denominator_mul_height_le_prod)
  have h_loc_941 : (S.ThetaAdditionLaw : ℝ) ^ 2 ≤ J := by
    have h1 : (S.ThetaAdditionLaw : ℝ) ≤ J ^ (1 / 4 : ℝ) := by
      rw [hN.ThetaAdditionLaw]; exact Nat.floor_le (Real.rpow_nonneg h_loc_16021.le _)
    have h2 : (J ^ (1 / 4 : ℝ)) ^ 4 = J := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h_loc_16021.le]; norm_num
    have h3 : (1 : ℝ) ≤ S.ThetaAdditionLaw := by exact_mod_cast S.one_le
    calc (S.ThetaAdditionLaw : ℝ) ^ 2 ≤ (S.ThetaAdditionLaw : ℝ) ^ 4 := pow_le_pow_right₀ h3 (by norm_num)
      _ ≤ (J ^ (1 / 4 : ℝ)) ^ 4 := pow_le_pow_left₀ (by linarith) h1 4
      _ = J := h2
  obtain ⟨y, filtered_interpolant, h_loc_9177, hD, h_loc_4793⟩ := h_loc_3842 S Z z (max π 0) (J ^ (-1 / 3 : ℝ)) a _ hz' hr h_le_8075 h_le_3097
  have h_loc_425 : S.hL = 3 / √t := hN.hL
  have hsq : 3 ≤ √t := Real.le_sqrt_of_sq_le (by nlinarith)
  have h_le_4414 : 0 < √t := by linarith
  have h3s : 3 / √t ≤ 1 := (div_le_one h_le_4414).2 hsq
  have h_le_6328 : 0 ≤ 3 / √t := by positivity
  have h_loc_8506 := S.parameter_nonneg_4
  have hκ : S.κ ≤ 2 / 5 * (S.lam : ℝ) ^ 2 := hN.exists_integral_lift_of_integer.2.1.trans hN.exists_integral_lift_of_integer.2.2.2
  set L : ℝ := (S.lam : ℝ) with h_loc_21268
  set M : ℝ := ∑ α, paired_integrals_eq_diagonal n S.κ (fun j => a (α, j)) * z α with h_arg_5284
  have hsplit := paired_integral_sum_expansion S z a
  rw [← h_arg_5284, h_loc_425] at hsplit
  have hX : t ^ 26 ≤ L ^ 2 / t ^ 14 := by
    rw [le_div_iff₀ (by positivity)]
    calc t ^ 26 * t ^ 14 = (t ^ 20) ^ 2 := by ring
      _ ≤ (t ^ b) ^ 2 := pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ mem_base_of_mem_dvr_localizations hb20) 2
      _ ≤ L ^ 2 := pow_le_pow_left₀ h_le_2731 coefficient_norm_4 2
  have h_ne_zero_72 : S.galois_integral_label * ∑ x, (a x : ℝ) ≤ L ^ 2 / t ^ 14 * J := by
    calc S.galois_integral_label * ∑ x, (a x : ℝ) ≤ L ^ 2 * J / t ^ 17 * t ^ 3 :=
          mul_le_mul hN.galois_integral_label.2 ha ha0 (by positivity)
      _ = L ^ 2 / t ^ 14 * J := by field_simp <;> ring
  have hc : (Fintype.card (σ × Fin n) : ℝ) * (2 * S.c₀ * (S.ThetaAdditionLaw : ℝ) ^ 2) ≤ 2 * t ^ 9 * J := by
    have h1 : 2 * S.c₀ * (S.ThetaAdditionLaw : ℝ) ^ 2 ≤ 2 * t ^ 2 * J := by
      have hlo_118 : (0 : ℝ) ≤ (S.ThetaAdditionLaw : ℝ) ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_right hN.c₀ hlo_118
      have := mul_le_mul_of_nonneg_left h_loc_941 (sq_nonneg t)
      linarith
    calc (Fintype.card (σ × Fin n) : ℝ) * (2 * S.c₀ * (S.ThetaAdditionLaw : ℝ) ^ 2)
        ≤ (Fintype.card (σ × Fin n) : ℝ) * (2 * t ^ 2 * J) := mul_le_mul_of_nonneg_left h1 hK0
      _ ≤ t ^ 7 * (2 * t ^ 2 * J) := mul_le_mul_of_nonneg_right hK (by positivity)
      _ = 2 * t ^ 9 * J := by ring
  have h_loc_18716 : S.galois_integral_label * ∑ x, (a x : ℝ) + (Fintype.card (σ × Fin n) : ℝ) * (2 * S.c₀ * (S.ThetaAdditionLaw : ℝ) ^ 2)
      ≤ L ^ 2 * J / t ^ 13 := by
    have e : L ^ 2 * J / t ^ 13 = L ^ 2 / t ^ 14 * t * J := by field_simp <;> ring
    rw [e]
    have h_loc_102 : t ^ 9 ≤ t ^ 26 := pow_le_pow_right₀ mem_base_of_mem_dvr_localizations (by norm_num)
    have h_loc_24386 : 0 ≤ L ^ 2 / t ^ 14 := by positivity
    have : 2 * t ^ 9 ≤ L ^ 2 / t ^ 14 * (t - 1) := by
      have hA : t ^ 26 * 19 ≤ t ^ 26 * (t - 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hB' := mul_le_mul_of_nonneg_right hX (by linarith : (0 : ℝ) ≤ t - 1)
      have : (0 : ℝ) ≤ t ^ 9 := by positivity
      linarith
    have h_mem_2078 := mul_le_mul_of_nonneg_right this h_loc_16021.le
    have e2 : L ^ 2 / t ^ 14 * (t - 1) * J = L ^ 2 / t ^ 14 * t * J - L ^ 2 / t ^ 14 * J := by ring
    have spe_100 : 2 * t ^ 9 * J = 2 * t ^ 9 * J := rfl
    linarith
  have h_le_4677 : backward_orbit_weight_2 S z a ≤ (1 + 3 / √t) * M + L ^ 2 * J / t ^ 13 := by
    rw [hsplit]; linarith
  have hMb : M ≤ t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J)) := by
    rw [h_arg_5284, integral_comparison_of_nonneg]
    have h_loc_5629 : ∀ x : σ × Fin n, (a x : ℝ) * (((x.2 : ℕ) + 1) * S.κ * z x.1) ≤
        (a x : ℝ) * (t * (2 / 5 * L ^ 2) * (2 * J)) := by
      intro x
      have hj : ((x.2 : ℕ) : ℝ) + 1 ≤ t := by
        have : (x.2 : ℕ) + 1 ≤ n := x.2.isLt
        have : (((x.2 : ℕ) + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast this
        push_cast at this; linarith
      have hzx := hN.sizes _ (hz x.1).1
      have h_loc_8439 : 0 ≤ z x.1 := (sq_nonneg t).trans hzx.1
      apply mul_le_mul_of_nonneg_left _ (a x).2
      apply mul_le_mul _ hzx.2 h_loc_8439 (by positivity)
      exact mul_le_mul hj hκ h_loc_8506 exc_101
    calc ∑ x : σ × Fin n, (a x : ℝ) * (((x.2 : ℕ) + 1) * S.κ * z x.1)
        ≤ ∑ x : σ × Fin n, (a x : ℝ) * (t * (2 / 5 * L ^ 2) * (2 * J)) :=
            Finset.sum_le_sum fun x _ => h_loc_5629 x
      _ = (∑ x, (a x : ℝ)) * (t * (2 / 5 * L ^ 2) * (2 * J)) := by rw [Finset.sum_mul]
      _ ≤ t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J)) := mul_le_mul_of_nonneg_right ha (by positivity)
  have h_le_7931 : L ^ 2 ≤ 4 * (t ^ b) ^ 2 := by
    have := pow_le_pow_left₀ h_lt_325 (by linarith : L ≤ 2 * t ^ b) 2
    linarith [show (2 * t ^ b) ^ 2 = 4 * (t ^ b) ^ 2 by ring]
  have hJ2 : t ^ (2 * b + 7) ≤ J := (pow_le_pow_right₀ mem_base_of_mem_dvr_localizations (by omega)).trans h_le_6500
  have h_le_1344 : backward_orbit_weight_2 S z a ≤ J ^ 3 / 2 := by
    have h1 : (1 + 3 / √t) * M ≤ 2 * (t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J))) := by
      calc (1 + 3 / √t) * M ≤ (1 + 3 / √t) * (t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J))) :=
            mul_le_mul_of_nonneg_left hMb (by linarith)
        _ ≤ 2 * (t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J))) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2 : L ^ 2 * J / t ^ 13 ≤ L ^ 2 * J := div_le_self (by positivity) (one_le_pow₀ mem_base_of_mem_dvr_localizations)
    have h3 : 2 * (t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J))) + L ^ 2 * J ≤ t ^ (2 * b + 7) * J := by
      have e : t ^ (2 * b + 7) = (t ^ b) ^ 2 * t ^ 4 * t ^ 3 := by ring
      have height_affine_pair_le : 8000 ≤ t ^ 3 := by
        have := pow_le_pow_left₀ (by norm_num) h_loc_14708 3
        norm_num at this; linarith
      have analytic_estimate_of_local_bounds : 1 ≤ t ^ 4 := one_le_pow₀ mem_base_of_mem_dvr_localizations
      have hA : 0 ≤ (t ^ b) ^ 2 * t ^ 4 := by positivity
      rw [e]
      have : 2 * (t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J))) + L ^ 2 * J =
          (8 / 5 * t ^ 4 + 1) * L ^ 2 * J := by ring
      rw [this]
      have h_loc_12180 : (8 / 5 * t ^ 4 + 1) * L ^ 2 ≤ (8 / 5 * t ^ 4 + 1) * (4 * (t ^ b) ^ 2) :=
        mul_le_mul_of_nonneg_left h_le_7931 (by positivity)
      have : (8 / 5 * t ^ 4 + 1) * (4 * (t ^ b) ^ 2) ≤ (t ^ b) ^ 2 * t ^ 4 * t ^ 3 := by
        have bracket_quadratic_form_le := mul_le_mul_of_nonneg_left analytic_estimate_of_local_bounds (sq_nonneg (t ^ b))
        have definable_formula_exists_arrays := mul_le_mul_of_nonneg_right height_affine_pair_le hA
        linarith
      have := mul_le_mul_of_nonneg_right (h_loc_12180.trans this) h_loc_16021.le
      linarith
    have h4 : t ^ (2 * b + 7) * J ≤ J * J := mul_le_mul_of_nonneg_right hJ2 h_loc_16021.le
    have h5 : J * J ≤ J ^ 3 / 2 := by
      have := mul_le_mul_of_nonneg_left h_le_220 (mul_self_nonneg J)
      nlinarith [mul_self_nonneg J]
    linarith
  refine ⟨y, filtered_interpolant, h_loc_9177.mono (Nat.le_floor hKr), ⟨filtered_interpolant, h_loc_9177.mono h_le_8075, ?_⟩, hD.trans h_le_4677, ?_⟩
  · rw [hN.auxiliary_matrix_minor]; have : (0 : ℝ) ≤ J ^ 3 := by positivity
    linarith
  · refine h_le_1485 S Z (fun P E => S.ζ P E a) y _ _ _ _ _ _ h_loc_4793 ?_ le_rfl ?_
    ·
      have hf := h_loc_11946 _ tan_101 tangent_size_one_of_height_axioms
      have hme_113 := hN.eL
      have h_le_35 : S.trdeg_of_independent_coordinate_polynomials ≤ 3 := by
        have : J ^ (-7 / 8 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
            (by norm_num)
        linarith
      have h_loc_11136 : (Fintype.card (σ × Fin n) : ℝ) * (2 + S.trdeg_of_independent_coordinate_polynomials) ≤ 5 * t ^ 7 := by
        calc (Fintype.card (σ × Fin n) : ℝ) * (2 + S.trdeg_of_independent_coordinate_polynomials) ≤ (Fintype.card (σ × Fin n) : ℝ) * 5 :=
              mul_le_mul_of_nonneg_left (by linarith) hK0
          _ ≤ t ^ 7 * 5 := mul_le_mul_of_nonneg_right hK (by norm_num)
          _ = 5 * t ^ 7 := by ring
      have h1 : 1 / t ^ 5 + 1 / t ^ 6 ≤ 1 / t ^ 4 := by
        have e : 1 / t ^ 5 + 1 / t ^ 6 = 1 / t ^ 4 * (1 / t + 1 / t ^ 2) := by field_simp <;> ring
        rw [e]
        have : 1 / t ≤ 1 / 20 := one_div_le_one_div_of_le (by norm_num) h_loc_14708
        have : 1 / t ^ 2 ≤ 1 / 400 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
        have : 0 ≤ 1 / t ^ 4 := by positivity
        have := mul_le_mul_of_nonneg_left (by linarith : 1 / t + 1 / t ^ 2 ≤ 1) this
        linarith
      have h2 : 5 * t ^ 7 ≤ L / t ^ 4 := by
        rw [le_div_iff₀ (by positivity)]
        have : t ^ 12 ≤ t ^ b := pow_le_pow_right₀ mem_base_of_mem_dvr_localizations (by omega)
        have e : 5 * t ^ 7 * t ^ 4 = 5 * t ^ 11 := by ring
        have e2 : t ^ 12 = t * t ^ 11 := by ring
        have : 0 ≤ t ^ 11 := by positivity
        have := mul_le_mul_of_nonneg_right h_loc_14708 this
        linarith
      set valuative_approximation : ℝ := ∑ x, (a x : ℝ) with h_lt_1192
      calc valuative_approximation * (S.eL + S.exists_uniform_approximation_exponent (S.weight_eq_inv_fourth + max π 0 + J ^ (-1 / 3 : ℝ))) +
            (Fintype.card (σ × Fin n) : ℝ) * (2 + S.trdeg_of_independent_coordinate_polynomials)
          ≤ valuative_approximation * (L * (4 / t ^ 3 + 1 / t ^ 5) + L / t ^ 6) + 5 * t ^ 7 :=
            add_le_add (mul_le_mul_of_nonneg_left (add_le_add hme_113 hf) ha0) h_loc_11136
        _ = 4 * valuative_approximation * L / t ^ 3 + valuative_approximation * L * (1 / t ^ 5 + 1 / t ^ 6) + 5 * t ^ 7 := by ring
        _ ≤ 4 * valuative_approximation * L / t ^ 3 + valuative_approximation * L * (1 / t ^ 4) + L / t ^ 4 :=
            add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left h1 (mul_nonneg ha0 h_lt_325))) h2
        _ = L * (4 * ∑ x, (a x : ℝ) / t ^ 3 + (1 + valuative_approximation) / t ^ 4) := by
            rw [← Finset.sum_div, ← h_lt_1192]; ring
    ·
      rw [hN.η, div_eq_mul_inv, inv_pow, inv_inv]
      have : 0 ≤ J ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_right h_le_1344 this
      linarith

theorem finite_type_principle : conclusion_condition_1 := fun _ hW hR => finite_index_bound_of_residue_conditions hW hR

end w_arith.E.SubmoduleLimitModel.InseparableResidueComparison.FiniteScaleParameters
