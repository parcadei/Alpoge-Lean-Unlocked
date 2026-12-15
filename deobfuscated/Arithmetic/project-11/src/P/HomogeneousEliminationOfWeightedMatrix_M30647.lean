import P.LocalComponentLifting_M78262
import P.CardCarryPairsLe_M32900

open scoped NNReal
noncomputable section
namespace w_arith.E.PrimePowerResidues
open Ari_102 Ari_102.PrimeLocalAnalysis
open w_arith.Pri_100 (Ari_100 hom_200 weight_pairing_of_twisted_conjugacy)

private theorem homogeneous_elimination_of_weighted_matrix {s : Sc} {p : ℕ} {η : ℝ} (h0 : 0 < η) (h4 : η < 1 / 4) (hl : 2 ≤ s.lam)
    (blo_104 : 768 * s.lam ^ 2 ≤ s.J) (hp : s.J ^ 10 ≤ p) : HomogeneousEliminationData p η s.lam := by
  have hJ1 : 1 ≤ s.J := by nlinarith
  have h_le_8376 : s.J ≤ p := (le_self_pow₀ hJ1 (by norm_num)).trans hp
  refine ⟨?_, h0, h4, hl, by nlinarith⟩
  exact_mod_cast (show (7 : ℝ) ≤ p by nlinarith)

private theorem entropy_error_le_one_1 {s : Sc} (hl : 2 ≤ s.lam) (blo_104 : 768 * s.lam ^ 2 ≤ s.J) :
    16 * (s.height_one_prime_weight : ℝ) * √(Real.binEntropy (2 * s.J⁻¹ ^ 3) + 2 * s.J⁻¹ ^ 3 * s.J) ≤ 1 := by
  have h_loc_16021 : 0 < s.J := by nlinarith
  have hx0 : 0 ≤ s.J⁻¹ := inv_nonneg.2 h_loc_16021.le
  have hx : 2 * s.J⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one h_loc_16021]; nlinarith
  have hH := ResidueSums.bin_entropy_le_two_mul_sqrt (q := 2 * s.J⁻¹ ^ 3) (by positivity) (by nlinarith [pow_two_nonneg s.J⁻¹])
  have hsq : √(2 * s.J⁻¹ ^ 3) ≤ s.J⁻¹ := Real.sqrt_le_iff.2 ⟨hx0, by nlinarith [pow_two_nonneg s.J⁻¹]⟩
  have hxJ : s.J⁻¹ * s.J = 1 := inv_mul_cancel₀ h_loc_16021.ne'
  have hy : Real.binEntropy (2 * s.J⁻¹ ^ 3) + 2 * s.J⁻¹ ^ 3 * s.J ≤ 3 * s.J⁻¹ := by
    have : 2 * s.J⁻¹ ^ 3 * s.J = 2 * s.J⁻¹ ^ 2 := by rw [pow_succ, mul_assoc, mul_assoc, hxJ, mul_one]
    nlinarith
  have hy0 : 0 ≤ Real.binEntropy (2 * s.J⁻¹ ^ 3) + 2 * s.J⁻¹ ^ 3 * s.J :=
    add_nonneg (Real.binEntropy_nonneg (by positivity) (by nlinarith [pow_two_nonneg s.J⁻¹])) (by positivity)
  have h_le_2706 : 768 * s.lam ^ 2 * s.J⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one h_loc_16021]; exact blo_104
  rw [Sc.height_one_prime_weight, Real.coe_toNNReal _ (by linarith)]
  refine (pow_le_one_iff_of_nonneg (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt hy0]
  nlinarith

section Bounds
variable [K : Ari_100] {n a : ℕ} {s : Sc}

private theorem explicit_growth_inequalities [hn : Pri_100.has_normalized_inverse_data (n : ℝ)] (h : BoundedAdjointLattice n a s) :
    11 * (n : ℝ) + 4 ≤ hom_200 s ∧ hom_200 s ^ 2 ≤ s.lam ∧ 768 * s.lam ^ 2 ≤ s.J ∧
      (2 * s.J ^ 10) ^ (n + 3) * s.J ^ 20 ≤ s.exists_valuation_adapted_coordinates n 10 := by
  have ev {q : Sc → Prop} (hq : ∀ᶠ s' in Pri_100.valuation_bound_of_canonical_data, q s') : q s := Pri_100.eventually_iff_affine_relations.1 hq s h.ok
  refine ⟨ev (Pri_100.eval_threshold_atom _ (Pri_100.tre_100 (by linarith [hn.le, K.m.cast_nonneg (α := ℝ)]))), ?_,
    ev (Pri_100.eventually_mul_pow_le_scale 768 2 (Pri_100.le_threshold_of_le_million (by norm_num)) (Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega))),
    (ev (Pri_100.eventually_pairing_and_power_bounds n (C₀ := 10) (by norm_num))).2.2⟩
  simpa using ev (Pri_100.aeval_bind_of_aeval_eq 1 2 (Pri_100.le_threshold_of_le_million (by norm_num)) (Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega)))

private theorem scale_pos_and_lt_quarter (h : BoundedAdjointLattice n a s) (ht : 4 ≤ hom_200 s) :
    0 < scale_value n a s ∧ scale_value n a s < 1 / 4 := by
  have mem_base_of_mem_dvr_localizations : 1 ≤ hom_200 s := by linarith
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast h.order
  have ten_101 : hom_200 s ^ 2 ≤ hom_200 s ^ (2 * a) := pow_le_pow_right₀ mem_base_of_mem_dvr_localizations (by linarith [h.accuracy])
  have h_loc_12586 : (eventual_branched_fiber_bound n a s : ℝ) = 8 * n * hom_200 s ^ (2 * a) := Real.coe_toNNReal _ (by positivity)
  have height_pair_one : 16 ≤ hom_200 s ^ 2 := by nlinarith
  have hA : 8 * hom_200 s ^ 2 ≤ (eventual_branched_fiber_bound n a s : ℝ) := by rw [h_loc_12586]; nlinarith
  have hq : 2 / (eventual_branched_fiber_bound n a s : ℝ) ≤ 1 / 64 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have he : weight_pairing_of_twisted_conjugacy s = (hom_200 s ^ 2)⁻¹ := by rw [Pri_100.weight_pairing_of_twisted_conjugacy, inv_pow]
  have lie_bracket_eq_zero_of_ne : weight_pairing_of_twisted_conjugacy s ≤ 1 / 16 := by rw [he]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  refine ⟨add_pos (by rw [he]; positivity) (div_pos two_pos (by linarith)), ?_⟩
  rw [scale_value]; linarith

end Bounds

theorem residue_configuration_criterion : residue_configuration_condition_1 := by
  intro _ n a s _ _ h p
  obtain ⟨ht, core_of_structural_hypotheses, blo_104, hbase⟩ := explicit_growth_inequalities h
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h.order
  have analytic_estimate_of_local_bounds : 4 ≤ hom_200 s := by linarith
  have hl : 2 ≤ s.lam := by nlinarith
  have hJ1 : 1 ≤ s.J := by nlinarith
  obtain ⟨hp1, hp2⟩ : s.J ^ 10 ≤ ((p.1 : ℕ) : ℝ) ∧ ((p.1 : ℕ) : ℝ) ≤ 2 * s.J ^ 10 := p.2
  obtain ⟨hu0, h_lt_332⟩ := scale_pos_and_lt_quarter h analytic_estimate_of_local_bounds
  have he : weight_pairing_of_twisted_conjugacy s = (hom_200 s ^ 2)⁻¹ := by rw [Pri_100.weight_pairing_of_twisted_conjugacy, inv_pow]
  have he0 : 0 < weight_pairing_of_twisted_conjugacy s := by rw [he]; positivity
  have h_lt_1240 : weight_pairing_of_twisted_conjugacy s < 1 / 4 := by rw [he]; exact inv_lt_of_inv_lt₀ (by norm_num) (by nlinarith)
  have hP := homogeneous_elimination_of_weighted_matrix hu0 h_lt_332 hl blo_104 hp1
  have h_ne_zero_180 : (s.height_one_prime_weight : ℝ) = s.lam := Real.coe_toNNReal _ (by linarith)
  have hθ : (nonnegative_scale_1 (scale_value n a s) s.lam : ℝ) = s.lam * (2 - scale_value n a s / 2) :=
    Real.coe_toNNReal _ (mul_nonneg (by linarith) (by linarith))
  have hR : (nonnegative_scale_3 (scale_value n a s) s.lam : ℝ) = s.lam * (1 + scale_value n a s / 2) :=
    Real.coe_toNNReal _ (mul_nonneg (by linarith) (by linarith))
  rw [h_ne_zero_180]
  refine ⟨⟨hP.meromorphic_data, ?_, ?_, ⟨?_, analytic_estimate_of_local_bounds, ?_⟩, entropy_error_le_one_1 hl blo_104⟩, homogeneous_elimination_of_weighted_matrix he0 h_lt_1240 hl blo_104 hp1, hP, ?_⟩
  · apply NNReal.eq
    rw [NNReal.coe_add, NNReal.coe_mul, hθ, hR, h_ne_zero_180]
    push_cast; ring
  · rw [← NNReal.coe_le_coe, ← NNReal.coe_le_coe, ← NNReal.coe_le_coe]
    push_cast
    rw [hθ, hR, h_ne_zero_180]
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · have hp0 : 0 < ((p.1 : ℕ) : ℝ) := by nlinarith [one_le_pow₀ (n := 10) hJ1]
    have exh_100 : Real.log ((p.1 : ℕ) : ℝ) ≤ 1 + 10 * hom_200 s :=
      calc Real.log ((p.1 : ℕ) : ℝ) ≤ Real.log (2 * s.J ^ 10) := Real.log_le_log hp0 hp2
        _ = Real.log 2 + 10 * Real.log s.J := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
        _ ≤ 1 + 10 * hom_200 s := by linarith [Real.log_two_lt_d9, h.ok.2.2.2]
    calc (n : ℝ) * Real.log ((p.1 : ℕ) : ℝ) ≤ n * (1 + 10 * hom_200 s) := by gcongr
      _ ≤ hom_200 s ^ 2 := by nlinarith
  · nlinarith
  · have h_le_5821 : 1 ≤ 2 * s.J ^ 10 := by nlinarith [one_le_pow₀ (n := 10) hJ1]
    rw [Sc.hom_100, pow_one]
    push_cast
    calc ((p.1 : ℕ) : ℝ) ^ n ≤ (2 * s.J    ^ 10) ^ n := pow_le_pow_left₀ (by positivity) hp2 n
      _ ≤ (2 * s.J ^ 10) ^ (n + 3) * s.J   ^ 20 :=
        (pow_le_pow_right₀ h_le_5821 (by omega)).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hJ1))
      _ ≤ s.exists_valuation_adapted_coordinates n 10 := hbase
      _ ≤ (s.exists_valuation_adapted_coordinates n 10 : ℝ) + 2 := by linarith

end w_arith.E.PrimePowerResidues
