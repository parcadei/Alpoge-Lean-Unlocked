import P.ModelLiftingPrinciples_M89658

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition NumberField translated_modular_norm

namespace prime_splitting_condition_2

private theorem twentieth_root_pow {J : ℝ} (blo_104 : 0 ≤ J) (k : ℕ) :
    (J ^ (1 / 20 : ℝ)) ^ k = J ^ ((k : ℝ) / 20) := by
  rw [← Real.rpow_mul_natCast blo_104]
  congr 1
  ring

private theorem fractional_powers_of_common_root {J : ℝ} (blo_104 : 0 ≤ J) :
    ∃ v : ℝ, 0 ≤ v ∧ J = v ^ 20 ∧ J ^ (1 / 10 : ℝ) = v ^ 2 ∧ J ^ (1 / 5 : ℝ) = v ^ 4 ∧
      J ^ (3 / 5 : ℝ) = v ^ 12 ∧ J ^ (5 / 4 : ℝ) = v ^ 25 := by
  refine ⟨J ^ (1 / 20 : ℝ), Real.rpow_nonneg blo_104 _, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [twentieth_root_pow blo_104] <;> norm_num

end prime_splitting_condition_2

set_option maxHeartbeats 400000 in
theorem number_field_real_bound : core_reduction := by
  intro hf pb A n S₀ S b C Q V U p j₀ J t G Ω hP
  obtain ⟨core_of_structural_hypotheses, hlt, -, ⟨h_arg_3286, -, h_arg_4649⟩, exists_homogeneous_specialization, h_arg_14638, h_le_2407, trace_bound_of_entry_bounds, hcard, h_le_8075, -, hnt⟩ := pb hP
  obtain ⟨h_le_8450, form_nonneg_of_mem, h_le_2579, h_le_1175, hUt⟩ := hP.par.hundred_le_Q
  obtain ⟨hc₀, h_le_2342, h_loc_11775, homogeneous_pred, hκ, -, h_loc_21879, hη⟩ := hP.above.eq
  obtain ⟨-, -, -, h_le_3117⟩ := hP.par.size
  have h_loc_22886 : (20 : ℝ) ≤ J := hP.exi_138.scale_power_mul_succ_le
  have h_loc_16021 : 0 ≤ J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  obtain ⟨v, height_cons_one_le_sum, h_lt_451, hlo_156, h5, h_le_2910, h_loc_16838⟩ := prime_splitting_condition_2.fractional_powers_of_common_root h_loc_16021
  have hq : (100 : ℝ) ≤ Q := by exact_mod_cast h_le_8450
  have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ Q := by linarith
  have tan_101 : (0 : ℝ) < Q := by linarith
  have h_loc_10071 : (Q : ℝ) ^ 100 ≤ U := by
    have h_loc_3196 : Q ^ 100 ≤ U := (Nat.le_mul_of_pos_right _ (by omega)).trans h_arg_3286
    exact_mod_cast h_loc_3196
  have hu : (100 : ℝ) ≤ U := hq.trans ((le_self_pow₀ tangent_size_one_of_height_axioms (by norm_num)).trans h_loc_10071)
  have hu1 : (1 : ℝ) ≤ U := by linarith
  have hut : ∀ k ≤ 60, (U : ℝ) ^ k ≤ t := fun k hk => (pow_le_pow_right₀ hu1 hk).trans hUt
  have mem_base_of_mem_dvr_localizations : 1 ≤ t := (one_le_pow₀ hu1).trans hUt
  have exc_101 : 0 ≤ t := by linarith
  have hqt : ∀ k ≤ 300, (Q : ℝ) ^ k ≤ t := fun k hk =>
    calc (Q : ℝ) ^ k ≤ (Q : ℝ) ^ 300 := pow_le_pow_right₀ tangent_size_one_of_height_axioms hk
      _ = ((Q : ℝ) ^ 100) ^ 3 := by ring
      _ ≤ (U : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) h_loc_10071 3
      _ ≤ t := hut 3 (by norm_num)
  rw [hlo_156] at hlt
  have h_le_6593 : (0 : ℝ) ≤ S.lam := S.lam.2
  have h_le_5226 : (1 : ℝ) ≤ S.lam := (one_le_pow₀ mem_base_of_mem_dvr_localizations).trans core_of_structural_hypotheses
  have h_le_3154 : ∀ k ≤ 49, t ^ k ≤ v ^ 2 := fun k hk =>
    calc t ^ k ≤ t ^ 49 := pow_le_pow_right₀ mem_base_of_mem_dvr_localizations hk
      _ = t ^ 20 * t ^ 29 := by ring
      _ ≤ S.lam * t ^ 29 := by gcongr
      _ ≤ v ^ 2 := hlt
  have h_loc_27 : (S.lam : ℝ) ≤ v ^ 2 := (le_mul_of_one_le_right h_le_6593 (one_le_pow₀ mem_base_of_mem_dvr_localizations)).trans hlt
  have htv : t ≤ v := by
    have h2 : t ^ 2 ≤ v ^ 2 := h_le_3154 2 (by norm_num)
    exact (pow_le_pow_iff_left₀ exc_101 height_cons_one_le_sum (by norm_num)).1 h2
  have hv1 : 1 ≤ v := mem_base_of_mem_dvr_localizations.trans htv
  have h_loc_23247 : ∀ {a c : ℕ}, a ≤ c → v ^ a ≤ v ^ c := fun h => pow_le_pow_right₀ hv1 h
  have hqv : ∀ k ≤ 300, ∀ m ≠ 0, (Q : ℝ) ^ k ≤ v ^ m := fun k hk m hm =>
    ((hqt k hk).trans htv).trans (le_self_pow₀ hv1 hm)
  have h_le_5458 : t ≤ v ^ 2 := by simpa using h_le_3154 1 (by norm_num)
  have h_le_5468 : v ^ 2 ≤ J := h_lt_451 ▸ h_loc_23247 (by norm_num)
  have htJ : t ≤ J := h_le_5458.trans h_le_5468
  have h_loc_3267 : (S.lam : ℝ) ≤ J := h_loc_27.trans h_le_5468
  have h_le_6852 : ∀ k ≤ 300, (Q : ℝ) ^ k ≤ J := fun k hk => (hqt k hk).trans htJ
  have hρ : (⌊v ^ 2⌋₊ : ℝ) ≤ v ^ 2 := Nat.floor_le (by positivity)
  have h_lt_505 : (0 : ℝ) ≤ ⌊v ^ 2⌋₊ := Nat.cast_nonneg _
  have h_le_4163 : 1 ≤ (U : ℝ) ^ 9 * S.lam := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hu1) h_le_5226
  have h_loc_14869 : ((arithmetic_scale S V U J t).ρ : ℝ) ≤ 2 * (U : ℝ) ^ 9 * S.lam := by
    have := Nat.ceil_lt_add_one (R := ℝ) (a := (U : ℝ) ^ 9 * S.lam) (by linarith)
    change ((⌈(U : ℝ) ^ 9 * S.lam⌉₊ : ℕ) : ℝ) ≤ _
    linarith
  have h_le_3298 : 1 ≤ (arithmetic_scale S V U J t).ρ := Nat.ceil_pos.2 (lt_of_lt_of_le one_pos h_le_4163)
  have h_loc_15566 : (Q : ℝ) ^ 122 * ((Q : ℝ) ^ 45 * ((arithmetic_scale S V U J t).ρ : ℝ)) ≤ v ^ 2 :=
    calc (Q : ℝ) ^ 122 * ((Q : ℝ) ^ 45 * ((arithmetic_scale S V U J t).ρ : ℝ))
          ≤ (Q : ℝ) ^ 122 * ((Q : ℝ) ^ 45 * (2 * (U : ℝ) ^ 9 * S.lam)) := by gcongr
      _ = S.lam * ((Q : ℝ) ^ 167 * (2 * (U : ℝ) ^ 9)) := by ring
      _ ≤ S.lam * (t * t) := by
          gcongr
          · exact hqt 167 (by norm_num)
          · calc 2 * (U : ℝ) ^ 9 ≤ U * (U : ℝ) ^ 9 := by gcongr; linarith
              _ = (U : ℝ) ^ 10 := by ring
              _ ≤ t := hut 10 (by norm_num)
      _ ≤ S.lam * t ^ 29 := by
          rw [← sq]; exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ mem_base_of_mem_dvr_localizations (by norm_num)) h_le_6593
      _ ≤ v ^ 2 := hlt
  have h_mem_2487 : (Ω.r : ℝ) ≤ U := by exact_mod_cast h_arg_4649
  obtain ⟨-, -, -, -, -, -, -, h_loc_2318, -⟩ := hf (0 : 𝓞 A.F) 0
  have h_le_4447 : 0 ≤ number_field_constant_1 A.F n := by unfold number_field_constant_1; positivity
  have h_le_6123 : 0 ≤ matrix_height_constant A.F := hP.par.size.2.1
  have h_loc_15459 : (Q : ℝ) * number_field_prime_constant A.F ≤ J :=
    calc (Q : ℝ) * number_field_prime_constant A.F ≤ (Q : ℝ) ^ 100 * number_field_prime_constant A.F := by
          gcongr; exact le_self_pow₀ tangent_size_one_of_height_axioms (by norm_num)
      _ ≤ (Q : ℝ) ^ 100 * (matrix_height_constant A.F + number_field_prime_constant A.F + number_field_constant_1 A.F n) := by
          gcongr; linarith
      _ ≤ J := h_le_3117
  have h_le_3656 : number_field_prime_constant A.F ≤ J / Q := by
    rw [le_div_iff₀ tan_101, mul_comm]; exact h_loc_15459
  refine
    { hundred_le_Q := h_le_8450
      cast_index_pos := form_nonneg_of_mem
      scale_error_le_fourth_pow := h_le_2579
      scale_power_mul_succ_le := h_le_6852 60 (by norm_num)
      scale_product_le_lambda := ?_
      exists_integral_lift_of_integer := ?_
      tr := ?_
      scaled_observable_preserves_invariant_tensors := ?_
      low := ?_
      prime_density_constant := ?_
      log_terms_le_fractional_powers := ?_
      analytic_component_size := ?_
      bounded_complexity_polynomial_locus := ?_
      exists_group_factorization := ?_
      nodes := ?_
      dist_segment_le_max := ?_
      field := ?_
      depth := hP.par.depth.2.2 }
  ·
    change (Q : ℝ) ^ 60 ≤ (S.lam : ℝ)
    exact (hqt 60 (by norm_num)).trans ((le_self_pow₀ mem_base_of_mem_dvr_localizations (by norm_num)).trans core_of_structural_hypotheses)
  ·
    change (S.lam : ℝ) ^ 2 / 3 ≤ S.κ ∧ S.κ ≤ 2 / 5 * (S.lam : ℝ) ^ 2
    rw [hκ, homogeneous_pred]
    obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, -, scaled_product_le_scaled_sq⟩ := hP.num.exists_integral_lift_of_integer
    exact ⟨shifted_commutator_sandwich_eq_zero.trans mul_106, scaled_product_le_scaled_sq⟩
  ·
    change S.trdeg_of_independent_coordinate_polynomials ≤ 1 / (Q : ℝ) ^ 60 ∧ S.η ≤ 1 / (Q : ℝ) ^ 60
    refine ⟨trace_bound_of_entry_bounds.trans (one_div_le_one_div_of_le (by positivity) (hqt 60 (by norm_num))), ?_⟩
    rw [hη, hP.num.η, inv_pow, one_div]
    exact inv_anti₀ (by positivity) ((h_le_6852 60 (by norm_num)).trans (le_self_pow₀ hJ1 (by norm_num)))
  ·
    change S.scaled_observable_preserves_invariant_tensors ≤ J / (Q : ℝ) ^ 60
    rw [h_le_2910] at exists_homogeneous_specialization
    rw [le_div_iff₀ (by positivity)]
    have h_loc_9582 : (Q : ℝ) ^ 60 ≤ v ^ 8 := hqv 60 (by norm_num) 8 (by norm_num)
    calc S.scaled_observable_preserves_invariant_tensors * (Q : ℝ) ^ 60 ≤ v ^ 12 * v ^ 8 := mul_le_mul exists_homogeneous_specialization h_loc_9582 (by positivity) (by positivity)
      _ = J := by rw [h_lt_451]; ring
  ·
    change Q ^ 200 * ⌊J ^ (1 / 10 : ℝ)⌋₊ ≤ S.ThetaAdditionLaw ∧
      (Q : ℝ) ^ 200 * ((⌊J ^ (1 / 10 : ℝ)⌋₊ : ℕ) : ℝ) * J ^ 2 ≤ S.auxiliary_matrix_minor ∧ J ≤ J ^ 2 ∧
        (S.lam : ℝ) ≤ ((⌊J ^ (1 / 10 : ℝ)⌋₊ : ℕ) : ℝ)
    rw [hlo_156]
    have h_loc_16284 : (Q : ℝ) ^ 200 ≤ v ^ 2 := (hqt 200 (by norm_num)).trans h_le_5458
    have h4 : (Q : ℝ) ^ 200 * (⌊v ^ 2⌋₊ : ℝ) ≤ v ^ 4 :=
      calc (Q : ℝ) ^ 200 * (⌊v ^ 2⌋₊ : ℝ) ≤ v ^ 2 * v ^ 2 := mul_le_mul h_loc_16284 hρ h_lt_505 (by positivity)
        _ = v ^ 4 := by ring
    refine ⟨?_, ?_, le_self_pow₀ hJ1 (by norm_num), ?_⟩
    · have : (Q : ℝ) ^ 200 * (⌊v ^ 2⌋₊ : ℝ) ≤ S.ThetaAdditionLaw := h4.trans (h5 ▸ h_le_8075)
      exact_mod_cast this
    · rw [h_loc_21879, hP.num.auxiliary_matrix_minor]
      calc (Q : ℝ) ^ 200 * (⌊v ^ 2⌋₊ : ℝ) * J ^ 2 ≤ v ^ 4 * J ^ 2 := by gcongr
        _ ≤ J * J ^ 2 := by gcongr; exact h_lt_451 ▸ h_loc_23247 (by norm_num)
        _ = J ^ 3 := by ring
    · have hN : (S.lam : ℝ) = ((⌈t ^ b⌉₊ : ℕ) : ℝ) := by rw [homogeneous_pred]; exact hP.num.lam
      rw [hN]
      exact_mod_cast Nat.le_floor (hN ▸ h_loc_27)
  ·
    change 0 ≤ S.prime_density_constant ∧ (Q : ℝ) ^ 20 * S.prime_density_constant ≤ J ^ 6 ∧
      (Q : ℝ) ^ 20 * (((⌊J ^ (1 / 10 : ℝ)⌋₊ : ℕ) : ℝ) * J ^ 2) ≤ S.η * J ^ 6
    rw [hlo_156, hη, hP.num.η]
    have h21 : 24 * (Q : ℝ) ^ 20 ≤ J :=
      calc 24 * (Q : ℝ) ^ 20 ≤ Q * (Q : ℝ) ^ 20 := by gcongr; linarith
        _ = (Q : ℝ) ^ 21 := by ring
        _ ≤ J := h_le_6852 21 (by norm_num)
    have h_le_6587 : (Q : ℝ) ^ 20 ≤ v ^ 2 :=
      (hqt 20 (by norm_num)).trans h_le_5458
    refine ⟨h_arg_14638, ?_, ?_⟩
    · calc (Q : ℝ) ^ 20 * S.prime_density_constant ≤ (Q : ℝ) ^ 20 * (24 * J ^ 5) := by gcongr
        _ = (24 * (Q : ℝ) ^ 20) * J ^ 5 := by ring
        _ ≤ J * J ^ 5 := by gcongr
        _ = J ^ 6 := by ring
    · have differential_compatibility_5 : J⁻¹ ^ 2 * J ^ 6 = J ^ 4 := by
        have : J ≠ 0 := by linarith
        field_simp
      rw [differential_compatibility_5]
      calc (Q : ℝ) ^ 20 * ((⌊v ^ 2⌋₊ : ℝ) * J ^ 2) ≤ v ^ 2 * (v ^ 2 * J ^ 2) := by gcongr
        _ = v ^ 4 * J ^ 2 := by ring
        _ ≤ J ^ 2 * J ^ 2 := by
            gcongr; rw [h_lt_451, ← pow_mul]; exact h_loc_23247 (by norm_num)
        _ = J ^ 4 := by ring
  ·
    change (Q : ℝ) ^ 60 * J ^ 6 < S.card
    calc (Q : ℝ) ^ 60 * J ^ 6 ≤ J * J ^ 6 := by gcongr; exact h_le_6852 60 (by norm_num)
      _ = J ^ 7 := by ring
      _ < J ^ 8 := pow_lt_pow_right₀ (by linarith) (by norm_num)
      _ ≤ S.card := hcard
  ·
    change 0 < Real.exp (-10 * t) ∧
      (Q : ℝ) ^ 80 * 2 ^ Ω.r * Real.exp (n * S.residue_polynomial_1 - t ^ 2) ≤ Real.exp (-10 * t)
    rw [h_loc_11775, hP.num.residue_polynomial_1]
    refine ⟨Real.exp_pos _, ?_⟩
    have exists_log_height_bound_of_monic : (Ω.r : ℝ) ≤ t := by linarith [hut 1 (by norm_num), pow_one (U : ℝ)]
    have h_le_4404 : (2 : ℝ) ^ Ω.r ≤ Real.exp t :=
      calc (2 : ℝ) ^ Ω.r ≤ Real.exp 1 ^ Ω.r :=
            pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) _
        _ = Real.exp (Ω.r * 1) := (Real.exp_nat_mul 1 Ω.r).symm
        _ ≤ Real.exp t := Real.exp_le_exp.2 (by linarith)
    have h_loc_414 : (Q : ℝ) ^ 80 ≤ Real.exp t :=
      (hqt 80 (by norm_num)).trans (by linarith [Real.add_one_le_exp t])
    have coefficient_linear_map_3 : (n : ℝ) * (11 * t) - t ^ 2 ≤ -20 * t :=
      calc (n : ℝ) * (11 * t) - t ^ 2 = t * (11 * n - t) := by ring
        _ ≤ t * (-20) := mul_le_mul_of_nonneg_left (by linarith) exc_101
        _ = -20 * t := by ring
    calc (Q : ℝ) ^ 80 * 2 ^ Ω.r * Real.exp (n * (11 * t) - t ^ 2)
          ≤ Real.exp t * Real.exp t * Real.exp (-20 * t) := by
          gcongr
      _ = Real.exp (-18 * t) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-10 * t) := Real.exp_le_exp.2 (by linarith)
  ·
    change 1 ≤ t ^ 2 ∧ 0 ≤ S.residue_polynomial_1 ∧ t ^ 2 + S.residue_polynomial_1 ≤ J / (Q : ℝ) ^ 60 ∧
      J / (Q : ℝ) ^ 12 + 3 * t ^ 2 + 2 * 0 * (Ω.r : ℝ) ≤ J / (Q : ℝ) ^ 12 + 3 * t ^ 2 ∧
        J / (Q : ℝ) ^ 12 + 3 * t ^ 2 ≤ 2 * (J / (Q : ℝ) ^ 12) ∧ (0 : ℝ) ≤ 0
    rw [h_loc_11775, hP.num.residue_polynomial_1]
    refine ⟨one_le_pow₀ mem_base_of_mem_dvr_localizations, by linarith, ?_, by simp, ?_, le_rfl⟩
    · rw [le_div_iff₀ (by positivity)]
      calc (t ^ 2 + 11 * t) * (Q : ℝ) ^ 60 ≤ (12 * t ^ 2) * (Q : ℝ) ^ 60 := by
            gcongr; linarith [le_self_pow₀ mem_base_of_mem_dvr_localizations two_ne_zero]
        _ = t ^ 2 * (12 * (Q : ℝ) ^ 60) := by ring
        _ ≤ t ^ 2 * t := by
            gcongr
            calc 12 * (Q : ℝ) ^ 60 ≤ Q * (Q : ℝ) ^ 60 := by gcongr; linarith
              _ = (Q : ℝ) ^ 61 := by ring
              _ ≤ t := hqt 61 (by norm_num)
        _ = t ^ 3 := by ring
        _ ≤ J := (h_le_3154 3 (by norm_num)).trans h_le_5468
    · have hlo_102 : 3 * t ^ 2 ≤ J / (Q : ℝ) ^ 12 := by
        rw [le_div_iff₀ (by positivity)]
        calc 3 * t ^ 2 * (Q : ℝ) ^ 12 = t ^ 2 * (3 * (Q : ℝ) ^ 12) := by ring
          _ ≤ t ^ 2 * (Q * (Q : ℝ) ^ 12) := by gcongr; linarith
          _ = t ^ 2 * (Q : ℝ) ^ 13 := by ring
          _ ≤ t ^ 2 * t := by gcongr; exact hqt 13 (by norm_num)
          _ = t ^ 3 := by ring
          _ ≤ J := (h_le_3154 3 (by norm_num)).trans h_le_5468
      linarith
  ·
    intro P h_loc_19122
    obtain ⟨p1, p2⟩ := hP.num.exists_group_factorization P.1 (hP.above.mem P h_loc_19122)
    refine ⟨?_, p2⟩
    change (S.lam : ℝ) ^ 3 ≤ ((P.1 : ℕ) : ℝ)
    calc (S.lam : ℝ) ^ 3 ≤ J ^ 3 := pow_le_pow_left₀ h_le_6593 h_loc_3267 3
      _ ≤ J ^ 10 := pow_le_pow_right₀ hJ1 (by norm_num)
      _ ≤ _ := p1
  ·
    change Q ^ 122 ≤ Q ^ 122 ∧ Q ^ 122 * (Q ^ 45 * (arithmetic_scale S V U J t).ρ) ≤ ⌊J ^ (1 / 10 : ℝ)⌋₊ ∧
      ((Q ^ 122 : ℕ) : ℝ) * J ^ (5 / 4 : ℝ) ≤ J ^ 2 ∧ 2 * Q ^ 122 < S.pmin ∧
      ((Q ^ 122 : ℕ) : ℝ) ≤ Real.exp (t ^ 2) ∧
      prime_counting_scale S.c₀ (Q ^ 122) (Q ^ 45 * (arithmetic_scale S V U J t).ρ) (Q ^ 122) ≤ J ∧
      20 * (((⌊J ^ (1 / 10 : ℝ)⌋₊ : ℕ) : ℝ)) ^ 2 * J ≤ J ^ 2 ∧ ((⌊J ^ (1 / 10 : ℝ)⌋₊ : ℕ) : ℝ) ≤ J
    rw [hlo_156, h_loc_16838]
    have h_loc_7538 : (⌊v ^ 2⌋₊ : ℝ) ≤ J := hρ.trans h_le_5468
    refine ⟨le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, h_loc_7538⟩
    · apply Nat.le_floor
      push_cast
      exact h_loc_15566
    · push_cast
      have h_lt_190 : (Q : ℝ) ^ 122 ≤ v ^ 15 := hqv 122 (by norm_num) 15 (by norm_num)
      calc (Q : ℝ) ^ 122 * v ^ 25 ≤ v ^ 15 * v ^ 25 := by gcongr
        _ = J ^ 2 := by rw [h_lt_451]; ring
    · rw [h_le_2342]
      have hp : (2 * (Q : ℝ) ^ 122) < S₀.pmin :=
        calc 2 * (Q : ℝ) ^ 122 < Q * (Q : ℝ) ^ 122 := by gcongr; linarith
          _ = (Q : ℝ) ^ 123 := by ring
          _ ≤ J := h_le_6852 123 (by norm_num)
          _ ≤ J ^ 10 := le_self_pow₀ hJ1 (by norm_num)
          _ ≤ S₀.pmin := hP.num.pmin
      exact_mod_cast hp
    · push_cast
      calc (Q : ℝ) ^ 122 ≤ t := hqt 122 (by norm_num)
        _ ≤ t ^ 2 := le_self_pow₀ mem_base_of_mem_dvr_localizations (by norm_num)
        _ ≤ Real.exp (t ^ 2) := by linarith [Real.add_one_le_exp (t ^ 2)]
    · rw [hc₀]
      unfold prime_counting_scale
      push_cast
      have h_loc_24386 : (0 : ℝ) ≤ (Q : ℝ) ^ 122 * ((Q : ℝ) ^ 45 * ((arithmetic_scale S V U J t).ρ : ℝ)) := by
        positivity
      generalize (Q : ℝ) ^ 122 * ((Q : ℝ) ^ 45 * ((arithmetic_scale S V U J t).ρ : ℝ)) = X at h_loc_24386 h_loc_15566 ⊢
      have hc : 4000 * (Q : ℝ) ^ 122 ≤ v ^ 14 :=
        calc 4000 * (Q : ℝ) ^ 122 ≤ Q * Q * (Q : ℝ) ^ 122 := by gcongr; nlinarith
          _ = (Q : ℝ) ^ 124 := by ring
          _ ≤ v ^ 14 := hqv 124 (by norm_num) 14 (by norm_num)
      calc (2000 : ℝ) * X ^ 2 * Real.log (2 * (Q : ℝ) ^ 122 * X)
            ≤ 2000 * X ^ 2 * (2 * (Q : ℝ) ^ 122 * X) :=
            mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity)) (by positivity)
        _ = (4000 * (Q : ℝ) ^ 122) * X ^ 3 := by ring
        _ ≤ v ^ 14 * (v ^ 2) ^ 3 := by gcongr
        _ = J := by rw [h_lt_451]; ring
    · calc 20 * (⌊v ^ 2⌋₊ : ℝ) ^ 2 * J ≤ 20 * (v ^ 2) ^ 2 * J := by gcongr
        _ ≤ v ^ 20 * J := by
            gcongr
            calc 20 * (v ^ 2) ^ 2 ≤ v * v ^ 4 := by rw [← pow_mul]; gcongr; linarith
              _ = v ^ 5 := by ring
              _ ≤ v ^ 20 := h_loc_23247 (by norm_num)
        _ = J ^ 2 := by rw [← h_lt_451]; ring
  ·
    change Q ^ 45 * (arithmetic_scale S V U J t).ρ ≤ Q ^ 45 * (arithmetic_scale S V U J t).ρ ∧
      1 ≤ (arithmetic_scale S V U J t).ρ ∧ (Q : ℝ) ^ 30 * (S.lam : ℝ) ^ 2 * J ≤ J ^ (5 / 4 : ℝ) ∧
      6 * √(((Q ^ 45 * (arithmetic_scale S V U J t).ρ : ℕ) : ℝ)) ≤ (S.lam : ℝ) / (Q : ℝ) ^ 60
    refine ⟨le_rfl, h_le_3298, ?_, ?_⟩
    · rw [h_loc_16838]
      have h4 : (Q : ℝ) ^ 30 * (S.lam : ℝ) ^ 2 ≤ v ^ 4 :=
        calc (Q : ℝ) ^ 30 * (S.lam : ℝ) ^ 2 ≤ t ^ 58 * (S.lam : ℝ) ^ 2 := by
              gcongr; exact (hqt 30 (by norm_num)).trans (le_self_pow₀ mem_base_of_mem_dvr_localizations (by norm_num))
          _ = ((S.lam : ℝ) * t ^ 29) ^ 2 := by ring
          _ ≤ (v ^ 2) ^ 2 := by gcongr
          _ = v ^ 4 := by ring
      calc (Q : ℝ) ^ 30 * (S.lam : ℝ) ^ 2 * J ≤ v ^ 4 * v ^ 20 := by rw [h_lt_451]; gcongr
        _ = v ^ 24 := by ring
        _ ≤ v ^ 25 := h_loc_23247 (by norm_num)
    · push_cast
      have h_loc_728 : (0 : ℝ) < 6 * (Q : ℝ) ^ 60 := by positivity
      have hs : √((Q : ℝ) ^ 45 * ((arithmetic_scale S V U J t).ρ : ℝ)) ≤
          (S.lam : ℝ) / (6 * (Q : ℝ) ^ 60) := by
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        rw [div_pow, le_div_iff₀ (by positivity)]
        have h_loc_14054 : 72 * (Q : ℝ) ^ 165 * (U : ℝ) ^ 9 ≤ S.lam :=
          calc 72 * (Q : ℝ) ^ 165 * (U : ℝ) ^ 9 ≤ Q * (Q : ℝ) ^ 165 * (U : ℝ) ^ 9 := by
                gcongr; linarith
            _ = (Q : ℝ) ^ 166 * (U : ℝ) ^ 9 := by ring
            _ ≤ t * t := by gcongr; exacts [hqt 166 (by norm_num), hut 9 (by norm_num)]
            _ = t ^ 2 := by ring
            _ ≤ t ^ 20 := pow_le_pow_right₀ mem_base_of_mem_dvr_localizations (by norm_num)
            _ ≤ S.lam := core_of_structural_hypotheses
        calc (Q : ℝ) ^ 45 * ((arithmetic_scale S V U J t).ρ : ℝ) * (6 * (Q : ℝ) ^ 60) ^ 2
              ≤ (Q : ℝ) ^ 45 * (2 * (U : ℝ) ^ 9 * S.lam) * (6 * (Q : ℝ) ^ 60) ^ 2 := by gcongr
          _ = S.lam * (72 * (Q : ℝ) ^ 165 * (U : ℝ) ^ 9) := by ring
          _ ≤ S.lam * S.lam := by gcongr
          _ = (S.lam : ℝ) ^ 2 := by ring
      calc 6 * √((Q : ℝ) ^ 45 * ((arithmetic_scale S V U J t).ρ : ℝ))
            ≤ 6 * ((S.lam : ℝ) / (6 * (Q : ℝ) ^ 60)) := by gcongr
        _ = (S.lam : ℝ) / (Q : ℝ) ^ 60 := by field_simp
  ·
    change number_field_prime_constant A.F ≤ J ∧ (Ω.r : ℝ) ≤ J / (Q : ℝ) ∧ ∀ I, lie_hom_of_commutator (Ω.mon I) ≤ J / (Q : ℝ)
    refine ⟨h_le_3656.trans (div_le_self h_loc_16021 tangent_size_one_of_height_axioms), ?_, fun I => (Ω.le I).trans h_le_3656⟩
    rw [le_div_iff₀ tan_101]
    calc (Ω.r : ℝ) * Q ≤ U * U := by
          gcongr; exact_mod_cast (le_self_pow₀ tangent_size_one_of_height_axioms (by norm_num)).trans h_loc_10071
      _ = (U : ℝ) ^ 2 := by ring
      _ ≤ J := (hut 2 (by norm_num)).trans htJ
end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
