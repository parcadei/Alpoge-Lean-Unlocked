import P.LogBoundOfPlaceEstimates_M08044
import P.ExistsCoordinateRepresentatives_M73812

noncomputable section
namespace w_arith.triple_place_condition
open Ari_102 Ari_102.number_field_zeta_condition Ari_102.number_field_zeta_condition.scale_lift_block_sum_laws MetricCone E E.PrimeSums E.PrimePowerResidues

theorem special_linear_log_scale_bound {n : ℕ} {J t : ℝ} (hT : 10 ^ 6 * ((mem_sup_multiples_iff 2000 n : ℝ) + 1) ^ 3 ≤ t) (blo_104 : t ^ logarithmic_growth_index_1 n ≤ J)
    (exh_100 : Real.log J ≤ t) : ContainsSpecialLinear_1 n (logarithmic_scale n) (logarithmic_scale n * log_growth_index n) 2000 J t := by
  have m0 : (0 : ℝ) ≤ mem_sup_multiples_iff 2000 n := Nat.cast_nonneg _
  have m1 : (n : ℝ) ≤ mem_sup_multiples_iff 2000 n := Nat.cast_le.2 (le_trans (le_max_left n 10) (le_max_left _ _))
  have dot_product_singleton_words : 2000 ≤ mem_sup_multiples_iff 2000 n := le_max_right _ _
  have mem_of_coordinate_extension : (mem_sup_multiples_iff 2000 n : ℝ) + 1 ≤ ((mem_sup_multiples_iff 2000 n : ℝ) + 1) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have lin : 10 ^ 6 * ((mem_sup_multiples_iff 2000 n : ℝ) + 1) ≤ t := by linarith
  have t2 : (2000 : ℝ) ≤ t := by linarith
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ k ≤ logarithmic_growth_index_1 n, t ^ k ≤ J := fun k hk => (pow_le_pow_right₀ (by linarith) hk).trans blo_104
  have symplectic_pairing_from_rows : t ≤ J := by simpa using exists_uniform_valuation_bound_of_is_algebraic 1 (by unfold logarithmic_growth_index_1; omega)
  have one : 1 ≤ Real.log t := (Real.le_log_iff_exp_le (by linarith)).2 (by linarith [Real.exp_one_lt_d9])
  have hC : t ^ (logarithmic_scale n * log_growth_index n) ≤ J := exists_uniform_valuation_bound_of_is_algebraic _ (by unfold logarithmic_growth_index_1; omega)
  have OrthogonalParitySystem : ((logarithmic_scale n * log_growth_index n : ℕ) : ℝ) ≤ t :=
    calc ((logarithmic_scale n * log_growth_index n : ℕ) : ℝ) ≤ (logarithmic_scale n * log_growth_index n : ℕ) * Real.log t :=
          le_mul_of_one_le_right (Nat.cast_nonneg _) one
      _ = Real.log (t ^ (logarithmic_scale n * log_growth_index n)) := (Real.log_pow _ _).symm
      _ ≤ Real.log J := Real.log_le_log (by positivity) hC
      _ ≤ t := exh_100
  exact ⟨exh_100, by linarith, by unfold logarithmic_scale; omega, ⟨OrthogonalParitySystem, by linarith, by nlinarith⟩, hC,
    exists_uniform_valuation_bound_of_is_algebraic _ (by unfold logarithmic_growth_index_1; omega)⟩

theorem generator_index : finite_log_condition_2 := by
  intro hL A d hc n J t 𝔖 hn hT blo_104 exh_100 h𝔖 card
  have hB := special_linear_log_scale_bound hT blo_104 exh_100
  have h_loc_10824 : (20 : ℝ) ≤ t := by linarith [hB.two_le_order.2.1, Nat.cast_nonneg (α := ℝ) n]
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ k ≤ logarithmic_growth_index_1 n, t ^ k ≤ J := fun k hk => (pow_le_pow_right₀ (by linarith) hk).trans blo_104
  have lifts := hL d hc n J t hn hT hB.pow_le_index exh_100
  have small : 3 * PrimeSums.weight_pairing_of_twisted_conjugacy t < 1 - 1 / 2 := by
    have : PrimeSums.weight_pairing_of_twisted_conjugacy t ≤ (20 : ℝ)⁻¹ ^ 2 := pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) h_loc_10824) 2
    linarith
  obtain ⟨ζ, ζ', residue_weight_bounds_2, extend_valuation_transfer⟩ := moment_bound_of_admissibility (θ := 1 / 2) le_rfl (by norm_num) (by linarith [hB.twenty_le_exponent])
    (by linarith) small (exists_uniform_valuation_bound_of_is_algebraic _ (by unfold logarithmic_growth_index_1; omega)) (by linarith [hB.scale_power_mul_succ_le]) lifts
  obtain ⟨S, num, sizes, e, -⟩ := PrimeSums.FlatUltrafilterModel.prime_residue_class_theorem (w_arith.E.FlatUltrafilterModel.InseparableResidueComparison.prime_residue_condition_holds_12 w_arith.E.FlatUltrafilterModel.InseparableResidueComparison.prime_residue_condition_holds_2)
    (PrimeSums.FlatUltrafilterModel.prime_modular_bound PrimeSums.FlatUltrafilterModel.prime_residue_condition_holds_16) (PrimeSums.FlatUltrafilterModel.prime_modular_relation_1 w_arith.E.FlatUltrafilterModel.prime_reduction_condition_holds_1)
    PrimeSums.FlatUltrafilterModel.finite_residue_criterion_2 PrimeSums.FlatUltrafilterModel.complex_embedding_condition.modular_prime_condition_holds_1
    ⟨logarithmic_scale n, logarithmic_scale n * log_growth_index n, 2000, J, t, hc, hB, ζ, ζ', residue_weight_bounds_2, extend_valuation_transfer⟩ 𝔖 h𝔖 card
  exact ⟨S, num, by rw [e]; exact hB, sizes⟩

end w_arith.triple_place_condition
