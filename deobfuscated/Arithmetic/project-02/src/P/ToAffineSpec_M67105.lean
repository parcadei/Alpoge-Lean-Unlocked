import P.Ground_M20203
import P.ExistsPeriodEndomorphism_M49711

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.Local_1

open Module
open scoped NNReal Classical

theorem to_affine_spec : lift_of_valuation_and_nonresonance := by
  intro G h_loc_21030 h_le_1259 hF L Ω F _ _ _ _ _ _ t hB X b S M hM β y hy
  have hC := G.has_100
  have hV := hM.toCompatibleValuationReductions
  obtain ⟨-, -, x1, deformed_anticommutator⟩ := h_loc_21030 L Ω F t hB X b S M hM β
  have h_mem_1919 := M.algebra_map_mem_of_valuation_le_one hC hV β (b.valuation_algebra_map_le_one (β.2.val y))
  suffices h : ∃ a ∈ M.Pol_101 β, M.red β.1 a = y - algebraMap L _ (β.2.val y) ∧ (β ∈ S.filtration_data_of_injective_cast → M.v (S.adj_100 β).1 a < 1) by
    obtain ⟨a, a1, a2, a3⟩ := h
    refine ⟨_, (M.ring hC β).add_mem a1 h_mem_1919, ?_, fun hβ => ?_⟩
    · rw [hV.residue_reduction_add _ _ _ a1.2.1 h_mem_1919.2.1, a2, hV.map_algebra_map_eq_algebra_map_residue, sub_add_cancel]
    · rw [hV.residue_reduction_add _ _ _ a1.2.2 h_mem_1919.2.2, (hV.ad_mul_vec_eq_zero_map _ _ a1.2.2).mpr (a3 hβ), hV.map_algebra_map_eq_algebra_map_residue, zero_add]
  have h1 := β.2.vanishing_order_sub_value hC hy
  generalize y - algebraMap L _ (β.2.val y) = y' at h1
  rcases eq_or_ne y' 0 with rfl | frame_residual
  · exact ⟨0, (M.ring hC β).zero_mem, hV.red_zero _, fun _ => by simp⟩
  obtain ⟨f, hf, rfl⟩ := hV.exists_at_valuation β.1 y'
  have f1 := (hV.valuation_eq_one_iff_red_ne_zero hf).mpr frame_residual
  obtain ⟨e, k, m, u, he, -, hm, hu, complex_linear_part_basis, -⟩ := hF L Ω F t hB X b S M hM β f fun h => by simp [h] at f1
  have cl := fun ξ hξ => (h_le_1259 L Ω F t hB X b S M hM β).1 ξ (hm ξ hξ)
  have tendsto_inv_pow_at_top_zero := (hV.valuation_eq_one_iff_red_ne_zero x1.le).mp x1
  obtain ⟨p1, j, p2⟩ : M.v β.1 (m.prod fun ξ j => (M.par β - algebraMap Ω F ξ) ^ j) = 1 ∧
      ∃ j : ℤ, M.red β.1 (m.prod fun ξ j => (M.par β - algebraMap Ω F ξ) ^ j) = M.red β.1 (M.par β) ^ j :=
    Finset.prod_induction _ (fun g => M.v β.1 g = 1 ∧ ∃ j : ℤ, M.red β.1 g = M.red β.1 (M.par β) ^ j)
      (fun g g' ⟨h1, j, h2⟩ ⟨h3, j', h4⟩ => ⟨by rw [map_mul, h1, h3, one_mul], j + j', by
        rw [hV.reduce_prime_pow_mul _ _ _ h1.le h3.le, h2, h4, zpow_add₀ tendsto_inv_pow_at_top_zero]⟩) ⟨map_one _, 0, by rw [hV.pow_succ_le_sup, zpow_zero]⟩
      fun ξ hξ => ⟨by rw [map_zpow₀, (cl ξ hξ).1, one_zpow], m ξ, by rw [hV.residue_zpow_1 (cl ξ hξ).1, (cl ξ hξ).2.1]⟩
  generalize (m.prod fun ξ j => (M.par β - algebraMap Ω F ξ) ^ j) = p at *
  obtain ⟨u1, mem_subfield_of_algebraic_sequence⟩ := hu.2 β (.inl rfl)
  have exp_ad_of_small_fixed_vector : ∀ i : ℤ, M.v β.1 (M.par β ^ i) = 1 := fun i => by rw [map_zpow₀, x1, one_zpow]
  have be : b.1 e = 1 := by rwa [complex_linear_part_basis, hV.valuation_smul, map_mul, map_mul, exp_ad_of_small_fixed_vector, p1, u1, mul_one, mul_one, mul_one] at f1
  have e1 : M.red β.1 f = M.red β.1 (e • (M.par β ^ (k + j) * u)) := by
    have h0 := (hV.ext β.1 e).trans be
    have h2 := hV.valuation_mul_le_one_1 (exp_ad_of_small_fixed_vector k).le p1.le
    rw [complex_linear_part_basis, Algebra.smul_def, Algebra.smul_def, hV.reduce_prime_pow_mul _ _ _ h0.le (hV.valuation_mul_le_one_1 h2 u1.le),
      hV.reduce_prime_pow_mul _ _ _ h0.le (hV.valuation_mul_le_one_1 (exp_ad_of_small_fixed_vector _).le u1.le), hV.reduce_prime_pow_mul _ _ _ h2 u1.le,
      hV.reduce_prime_pow_mul _ _ _ (exp_ad_of_small_fixed_vector _).le u1.le, hV.reduce_prime_pow_mul _ _ _ (exp_ad_of_small_fixed_vector k).le p1.le, p2, hV.residue_zpow_1 x1, hV.residue_zpow_1 x1,
      zpow_add₀ tendsto_inv_pow_at_top_zero]
  obtain ⟨l, analytic_at_of_local_condition, -, hl⟩ := hV.exists_residue_smul_reduction (G.valuation_group_data.mean L Ω t hB) be (hV.valuation_mul_le_one_1 (exp_ad_of_small_fixed_vector (k + j)).le u1.le)
  have h2 := h1.resolve_left frame_residual
  rw [e1, hl, β.2.valuation_mul_constant hC.intermediate_field_polynomial_condition_holds_6 hC.field_algebra_condition analytic_at_of_local_condition, hV.reduce_prime_pow_mul _ _ _ (exp_ad_of_small_fixed_vector _).le u1.le, hV.residue_zpow_1 x1,
    hC.intermediate_field_polynomial_condition_holds_6 _ _ _ _ _ (zpow_ne_zero _ tendsto_inv_pow_at_top_zero) (β.2.ne_zero_of_congruent_one hC mem_subfield_of_algebraic_sequence), β.2.valuation_exponent_zpow_1 hC.intermediate_field_polynomial_condition_holds_6 tendsto_inv_pow_at_top_zero,
    (hM.par β).2.1, β.2.order_eq_zero_of_congr_one hC mem_subfield_of_algebraic_sequence] at h2
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k + j by omega)
  rw [hn, zpow_natCast] at e1
  refine ⟨_, ?_, e1.symm, fun hβ => ?_⟩
  · rw [Algebra.smul_def]
    exact (M.ring hC β).mul_mem (M.algebra_map_mem_of_valuation_le_one hC hV β be.le)
      ((M.ring hC β).mul_mem (M.pow_mem_polynomial_atlas hC β (hM.par β).1 n) hu.local_section_valuation_estimate)
  · rw [hV.valuation_smul, be, map_mul, hu.valuation_eq_one_of_one, one_mul, mul_one, map_pow, pow_lt_one_iff (by omega)]
    exact (ratio_multiplier_pos_iff ((map_ne_zero (M.v (S.adj_100 β).1)).mpr fun h => by simp [h] at x1)).mp (deformed_anticommutator hβ).1

end w_arith.IntermediateFieldIndependence_2.Local_1
