import P.ModularPrimeConditionHolds_M78325
import P.SixteenMulPowLe_M15264
import P.PrimeModularRelation_M28769
import P.FiniteResidueCriterion_M33051
import P.PrimeResidueClassTheorem_M68042
import P.PrimeModularRelation_M29501
import P.PrimeResidueConditionHolds_M00409

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.PrimeSums
open Ari_102 Ari_102.number_field_zeta_condition Ari_102.number_field_zeta_condition.scale_lift_block_sum_laws MetricCone

theorem polynomial_criterion_of_many_equations {M n : ℕ} {c₀ J t : ℝ} (hM : c₀ ≤ M) (hT : 10 ^ 6 * ((mem_sup_multiples_iff M n : ℝ) + 1) ^ 3 ≤ t)
    (hK : t ^ modular_index_bound M n ≤ J) (exh_100 : Real.log J ≤ t) :
    ContainsSpecialLinear_1 n (auxiliary_coefficient_bound M n) (prime_level_bound M n) c₀ J t ∧ ∀ k ≤ modular_index_bound M n, t ^ k ≤ J := by
  have m0 : (0 : ℝ) ≤ mem_sup_multiples_iff M n := Nat.cast_nonneg _
  have m1 : (n : ℝ) ≤ mem_sup_multiples_iff M n := Nat.cast_le.2 (le_trans (le_max_left n 10) (le_max_left _ _))
  have ad_cube_apply_eq_ad_apply : (M : ℝ) ≤ mem_sup_multiples_iff M n := Nat.cast_le.2 (le_max_right _ _)
  have mem_of_coordinate_extension : (mem_sup_multiples_iff M n : ℝ) + 1 ≤ ((mem_sup_multiples_iff M n : ℝ) + 1) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have lin : 10 ^ 6 * ((mem_sup_multiples_iff M n : ℝ) + 1) ≤ t := by linarith
  have h_loc_10824 : (20 : ℝ) ≤ t := by linarith
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ k ≤ modular_index_bound M n, t ^ k ≤ J := fun k hk => (pow_le_pow_right₀ (by linarith) hk).trans hK
  have hC : t ^ prime_level_bound M n ≤ J := exists_uniform_valuation_bound_of_is_algebraic _ (by unfold modular_index_bound; omega)
  have one : 1 ≤ Real.log t := (Real.le_log_iff_exp_le (by linarith)).2 (by linarith [Real.exp_one_lt_d9])
  have OrthogonalParitySystem : (prime_level_bound M n : ℝ) ≤ t :=
    calc (prime_level_bound M n : ℝ) ≤ prime_level_bound M n * Real.log t := le_mul_of_one_le_right (Nat.cast_nonneg _) one
      _ = Real.log (t ^ prime_level_bound M n) := (Real.log_pow _ _).symm
      _ ≤ Real.log J := Real.log_le_log (by positivity) hC
      _ ≤ t := exh_100
  have pos : 1 ≤ 1755 ^ n := Nat.one_le_pow _ _ (by norm_num)
  refine ⟨⟨exh_100, h_loc_10824.trans (by simpa using exists_uniform_valuation_bound_of_is_algebraic 1 (by unfold modular_index_bound; omega)), by unfold auxiliary_coefficient_bound; omega,
    ⟨OrthogonalParitySystem, by linarith, by nlinarith⟩, hC, exists_uniform_valuation_bound_of_is_algebraic _ (by unfold modular_index_bound; omega)⟩, exists_uniform_valuation_bound_of_is_algebraic⟩

theorem exists_coordinate_representatives_1 {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) {c₀ : ℝ} {M n : ℕ} {J t : ℝ} (hc : d.UniformBoxBounds c₀) (hM : c₀ ≤ M)
    (hT : 10 ^ 6 * ((mem_sup_multiples_iff M n : ℝ) + 1) ^ 3 ≤ t) (hK : t ^ modular_index_bound M n ≤ J) (exh_100 : Real.log J ≤ t) (𝔖 : Finset ℝ)
    (h𝔖 : ∀ z ∈ 𝔖, t ^ 2 ≤ z ∧ z ≤ 2 * J) (card : 100 * (n : ℝ) * 𝔖.card ≤ t ^ 3) :
    ∃ S : ThresholdIndexedPath d n, FiniteScaleParameters S (auxiliary_coefficient_bound M n) J t ∧ ContainsSpecialLinear_1 n (auxiliary_coefficient_bound M n) (prime_level_bound M n) S.c₀ J t ∧ S.sizes = 𝔖 ∧ S.c₀ = c₀ := by
  obtain ⟨hB, exists_uniform_valuation_bound_of_is_algebraic⟩ := polynomial_criterion_of_many_equations hM hT hK exh_100
  have m1 : n ≤ mem_sup_multiples_iff M n := le_trans (le_max_left n 10) (le_max_left _ _)
  have dot_product_singleton_words : 10 ≤ mem_sup_multiples_iff M n := le_trans (le_max_right n 10) (le_max_left _ _)
  have number_field_polynomial_data_2 : (2 : ℝ) ≤ (mem_sup_multiples_iff M n : ℝ) := by exact_mod_cast (show 2 ≤ mem_sup_multiples_iff M n by omega)
  have core_condition_22 : c₀ ≤ (mem_sup_multiples_iff M n : ℝ) := hM.trans (Nat.cast_le.2 (le_max_right _ _))
  have h_loc_10824 : (20 : ℝ) ≤ t := by linarith [hB.two_le_order.2.1, Nat.cast_nonneg (α := ℝ) n]
  have lifts := w_arith.Pri_100.uniform_box_degree_estimate d hc (b := auxiliary_coefficient_bound M n) (c := bounded_projection_weight n) le_rfl m1 dot_product_singleton_words number_field_polynomial_data_2 core_condition_22 le_rfl le_rfl hT
    (exists_uniform_valuation_bound_of_is_algebraic _ (by unfold modular_index_bound; omega)) exh_100
  have small : 3 * weight_pairing_of_twisted_conjugacy t < 1 - 1 / 2 := by
    have : weight_pairing_of_twisted_conjugacy t ≤ (20 : ℝ)⁻¹ ^ 2 := pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) h_loc_10824) 2
    linarith
  obtain ⟨ζ, ζ', residue_weight_bounds_2, extend_valuation_transfer⟩ := moment_bound_of_admissibility (θ := 1 / 2) le_rfl (by norm_num) (by linarith [hB.twenty_le_exponent])
    (by linarith) small (exists_uniform_valuation_bound_of_is_algebraic _ (by unfold modular_index_bound; omega)) (by linarith [hB.scale_power_mul_succ_le]) lifts
  obtain ⟨S, num, sizes, e, -⟩ := FlatUltrafilterModel.prime_residue_class_theorem (w_arith.E.FlatUltrafilterModel.InseparableResidueComparison.prime_residue_condition_holds_12 w_arith.E.FlatUltrafilterModel.InseparableResidueComparison.prime_residue_condition_holds_2)
    (FlatUltrafilterModel.prime_modular_bound FlatUltrafilterModel.prime_residue_condition_holds_16) (FlatUltrafilterModel.prime_modular_relation_1 w_arith.E.FlatUltrafilterModel.prime_reduction_condition_holds_1) FlatUltrafilterModel.finite_residue_criterion_2 FlatUltrafilterModel.complex_embedding_condition.modular_prime_condition_holds_1
    ⟨auxiliary_coefficient_bound M n, prime_level_bound M n, c₀, J, t, hc, hB, ζ, ζ', residue_weight_bounds_2, extend_valuation_transfer⟩ 𝔖 h𝔖 card
  exact ⟨S, num, by rw [e]; exact hB, sizes, e⟩

end w_arith.E.PrimeSums
