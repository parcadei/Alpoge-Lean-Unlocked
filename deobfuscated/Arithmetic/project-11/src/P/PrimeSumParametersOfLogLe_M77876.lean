import P.AbcNaturalInequalityOfTower_M12451
import P.PrimeWindowBounds_M39810
import P.PrimeWindowBounds_M70215
import P.ModularPrimeConditionHolds_M78325
import P.SixteenMulPowLe_M15264
import P.PrimeModularRelation_M28769
import P.FiniteResidueCriterion_M33051
import P.PrimeResidueClassTheorem_M68042

noncomputable section
namespace w_arith.PrimeSumEstimates
open Ari_102 Ari_102.number_field_zeta_condition Ari_102.number_field_zeta_condition.scale_lift_block_sum_laws MetricCone E E.PrimeSums E.PrimeResidueEstimates

theorem prime_sum_parameters_of_log_le {n : ℕ} {J t : ℝ} (hT : 10 ^ 6 * ((ExplicitBounds_1.max_with_floor_ten 2000 n : ℝ) + 1) ^ 3 ≤ t) (blo_104 : t ^ (residue_index n * 530) ≤ J)
    (exh_100 : Real.log J ≤ t) : ExplicitBounds_1.PrimeSumParameters_2 n (residue_index n) (residue_index n * 530) 2000 J t := by
  have m0 : (0 : ℝ) ≤ ExplicitBounds_1.max_with_floor_ten 2000 n := Nat.cast_nonneg _
  have m1 : (n : ℝ) ≤ ExplicitBounds_1.max_with_floor_ten 2000 n := Nat.cast_le.2 (le_trans (le_max_left n 10) (le_max_left _ _))
  have dot_product_singleton_words : 2000 ≤ ExplicitBounds_1.max_with_floor_ten 2000 n := le_max_right _ _
  have mem_of_coordinate_extension : (ExplicitBounds_1.max_with_floor_ten 2000 n : ℝ) + 1 ≤ ((ExplicitBounds_1.max_with_floor_ten 2000 n : ℝ) + 1) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have lin : 10 ^ 6 * ((ExplicitBounds_1.max_with_floor_ten 2000 n : ℝ) + 1) ≤ t := by linarith
  have t2 : (2000 : ℝ) ≤ t := by linarith
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ k ≤ residue_index n * 530, t ^ k ≤ J := fun k hk => (pow_le_pow_right₀ (by linarith) hk).trans blo_104
  have symplectic_pairing_from_rows : t ≤ J := by simpa using exists_uniform_valuation_bound_of_is_algebraic 1 (by unfold residue_index; omega)
  have one : 1 ≤ Real.log t := (Real.le_log_iff_exp_le (by linarith)).2 (by linarith [Real.exp_one_lt_d9])
  have hC : t ^ (residue_index n * 530) ≤ J := blo_104
  have OrthogonalParitySystem : ((residue_index n * 530 : ℕ) : ℝ) ≤ t :=
    calc ((residue_index n * 530 : ℕ) : ℝ) ≤ (residue_index n * 530 : ℕ) * Real.log t :=
          le_mul_of_one_le_right (Nat.cast_nonneg _) one
      _ = Real.log (t ^ (residue_index n * 530)) := (Real.log_pow _ _).symm
      _ ≤ Real.log J := Real.log_le_log (by positivity) hC
      _ ≤ t := exh_100
  exact ⟨exh_100, by linarith, by unfold residue_index; omega, ⟨OrthogonalParitySystem, by linarith, by nlinarith⟩, hC,
    exists_uniform_valuation_bound_of_is_algebraic _ (by unfold residue_index; omega)⟩

theorem log_le_of_power_bound {n K : ℕ} {J t : ℝ} (hn : 0 < n) (hT : 10 ^ 6 * ((ExplicitBounds_1.max_with_floor_ten 2000 n : ℝ) + 1) ^ 3 ≤ t) (blo_104 : t ^ K ≤ J)
    (h : 5 * (2 * Real.log J + 4) ^ n ≤ √t) : Real.log J ≤ t := by
  have m0 : (0 : ℝ) ≤ ExplicitBounds_1.max_with_floor_ten 2000 n := Nat.cast_nonneg _
  have mem_of_coordinate_extension : (1 : ℝ) ≤ ((ExplicitBounds_1.max_with_floor_ten 2000 n : ℝ) + 1) ^ 3 := one_le_pow₀ (by linarith)
  have t1 : (1 : ℝ) ≤ t := by linarith
  have analytic_at_of_local_condition : 0 ≤ Real.log J := Real.log_nonneg ((one_le_pow₀ t1).trans blo_104)
  have exists_uniform_valuation_bound_of_is_algebraic : 2 * Real.log J + 4 ≤ (2 * Real.log J + 4) ^ n := le_self_pow₀ (by linarith) hn.ne'
  have sq : √t ≤ t := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  linarith

theorem finite_log_sum_condition_holds : finite_log_sum_condition_1 := by
  intro hL A d hc n J t 𝔖 hn hT blo_104 h_linIndep_45 h𝔖 card
  have hB := prime_sum_parameters_of_log_le hT blo_104 (log_le_of_power_bound hn hT blo_104 h_linIndep_45)
  have h_loc_10824 : (20 : ℝ) ≤ t := by linarith [hB.parameter_bounds_1.2.1, Nat.cast_nonneg (α := ℝ) n]
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ k ≤ residue_index n * 530, t ^ k ≤ J := fun k hk => (pow_le_pow_right₀ (by linarith) hk).trans blo_104
  have lifts := hL d hc n J t hn hT hB.pow_le_budget h_linIndep_45
  have small : 3 * PrimeSums.weight_pairing_of_twisted_conjugacy t < 1 - 1 / 2 := by
    have : PrimeSums.weight_pairing_of_twisted_conjugacy t ≤ (20 : ℝ)⁻¹ ^ 2 := pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) h_loc_10824) 2
    linarith
  obtain ⟨ζ, ζ', residue_weight_bounds_2, extend_valuation_transfer⟩ := moment_bound_of_admissibility (θ := 1 / 2) le_rfl (by norm_num) (by linarith [hB.twenty_le_base])
    (by linarith) small (exists_uniform_valuation_bound_of_is_algebraic _ (by unfold residue_index; omega)) (by linarith [hB.twenty_le_index]) lifts
  obtain ⟨S, num, sizes, e, -⟩ := PrimeSums.FlatUltrafilterModel.prime_residue_class_theorem (ExplicitBounds_1.finite_prime_estimate ExplicitBounds_1.finite_prime_comparison)
    (PrimeSums.FlatUltrafilterModel.prime_modular_bound PrimeSums.FlatUltrafilterModel.prime_residue_condition_holds_16) (PrimeSums.FlatUltrafilterModel.prime_modular_relation_1 ExplicitBounds_1.prime_finset_bound_holds)
    PrimeSums.FlatUltrafilterModel.finite_residue_criterion_2 PrimeSums.FlatUltrafilterModel.complex_embedding_condition.modular_prime_condition_holds_1
    ⟨residue_index n, residue_index n * 530, 2000, J, t, hc, hB, ζ, ζ', residue_weight_bounds_2, extend_valuation_transfer⟩ 𝔖 h𝔖 card
  exact ⟨S, num, by rw [e]; exact hB, sizes⟩

end w_arith.PrimeSumEstimates
