import P.AbcNaturalInequalityOfTower_M12451
import P.ModularPrimeConditionHolds_M78325
import P.SixteenMulPowLe_M15264
import P.PrimeModularRelation_M28769
import P.FiniteResidueCriterion_M33051
import P.PrimeResidueClassTheorem_M68042
import P.PrimeModularRelation_M29501
import P.PrimeResidueConditionHolds_M00409

noncomputable section
namespace w_arith.PrimeSumEstimates
open Ari_102 Ari_102.number_field_zeta_condition Ari_102.number_field_zeta_condition.scale_lift_block_sum_laws MetricCone E E.PrimeSums E.PrimeResidueEstimates

theorem prime_sum_parameters_of_log_le {n : ℕ} {J t : ℝ} (hT : 10 ^ 6 * ((mem_sup_multiples_iff 2000 n : ℝ) + 1) ^ 3 ≤ t)
    (blo_104 : t ^ (residue_index n * 530) ≤ J)
    (exh_100 : Real.log J ≤ t) : ContainsSpecialLinear_1 n (residue_index n) (residue_index n * 530) 2000 J t := by
  have m0 : (0 : ℝ) ≤ mem_sup_multiples_iff 2000 n := Nat.cast_nonneg _
  have m1 : (n : ℝ) ≤ mem_sup_multiples_iff 2000 n := Nat.cast_le.2 (le_trans (le_max_left n 10) (le_max_left _ _))
  have dot_product_singleton_words : 2000 ≤ mem_sup_multiples_iff 2000 n := le_max_right _ _
  have mem_of_coordinate_extension : (mem_sup_multiples_iff 2000 n : ℝ) + 1 ≤ ((mem_sup_multiples_iff 2000 n : ℝ) + 1) ^ 3 :=
      le_self_pow₀ (by linarith) (by norm_num)
  have lin : 10 ^ 6 * ((mem_sup_multiples_iff 2000 n : ℝ) + 1) ≤ t := by linarith
  have t2 : (2000 : ℝ) ≤ t := by linarith
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ k ≤ residue_index n * 530, t ^ k ≤ J :=
      fun k hk => (pow_le_pow_right₀ (by linarith) hk).trans blo_104
  have symplectic_pairing_from_rows : t ≤ J := by simpa using exists_uniform_valuation_bound_of_is_algebraic 1 (by unfold residue_index; omega)
  have one : 1 ≤ Real.log t := (Real.le_log_iff_exp_le (by linarith)).2
      (by linarith [Real.exp_one_lt_d9])
  have hC : t ^ (residue_index n * 530) ≤ J := blo_104
  have OrthogonalParitySystem : ((residue_index n * 530 : ℕ) : ℝ) ≤ t :=
    calc ((residue_index n * 530 : ℕ) : ℝ) ≤ (residue_index n * 530 : ℕ) * Real.log t :=
          le_mul_of_one_le_right (Nat.cast_nonneg _) one
      _ = Real.log (t ^ (residue_index n * 530)) := (Real.log_pow _ _).symm
      _ ≤ Real.log J := Real.log_le_log (by positivity) hC
      _ ≤ t := exh_100
  exact ⟨exh_100, by linarith, by unfold residue_index; omega, ⟨OrthogonalParitySystem, by linarith, by nlinarith⟩, hC,
    exists_uniform_valuation_bound_of_is_algebraic _ (by unfold residue_index; omega)⟩

theorem log_le_of_power_bound {n K : ℕ} {J t : ℝ} (hn : 0 < n)
    (hT : 10 ^ 6 * ((mem_sup_multiples_iff 2000 n : ℝ) + 1) ^ 3 ≤ t) (blo_104 : t ^ K ≤ J)
    (h : 5 * (2 * Real.log J + 4) ^ n ≤ √t) : Real.log J ≤ t := by
  have m0 : (0 : ℝ) ≤ mem_sup_multiples_iff 2000 n := Nat.cast_nonneg _
  have mem_of_coordinate_extension : (1 : ℝ) ≤ ((mem_sup_multiples_iff 2000 n : ℝ) + 1) ^ 3 := one_le_pow₀ (by linarith)
  have t1 : (1 : ℝ) ≤ t := by linarith
  have analytic_at_of_local_condition : 0 ≤ Real.log J := Real.log_nonneg ((one_le_pow₀ t1).trans blo_104)
  have exists_uniform_valuation_bound_of_is_algebraic : 2 * Real.log J + 4 ≤ (2 * Real.log J + 4) ^ n := le_self_pow₀ (by linarith) hn.ne'
  have sq : √t ≤ t := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  linarith

theorem finite_log_sum_condition_holds : finite_log_sum_condition_1 := by
  intro hL A d hc n J t 𝔖 hn hT blo_104 h_linIndep_45 h𝔖 card
  have hB := prime_sum_parameters_of_log_le hT blo_104 (log_le_of_power_bound hn hT blo_104 h_linIndep_45)
  have h_loc_10824 : (20 : ℝ) ≤ t := by linarith [hB.two_le_order.2.1, Nat.cast_nonneg (α := ℝ) n]
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ k ≤ residue_index n * 530, t ^ k ≤ J :=
      fun k hk => (pow_le_pow_right₀ (by linarith) hk).trans blo_104
  have lifts := hL d hc n J t hn hT hB.pow_le_index h_linIndep_45
  have small : 3 * PrimeSums.weight_pairing_of_twisted_conjugacy t < 1 - 1 / 2 := by
    have : PrimeSums.weight_pairing_of_twisted_conjugacy t ≤ (20 : ℝ)⁻¹ ^ 2 :=
        pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) h_loc_10824) 2
    linarith
  obtain ⟨ζ, ζ', residue_weight_bounds_2, extend_valuation_transfer⟩ := moment_bound_of_admissibility (θ := 1 / 2) le_rfl (by norm_num)
      (by linarith [hB.twenty_le_exponent])
    (by linarith) small (exists_uniform_valuation_bound_of_is_algebraic _ (by unfold residue_index; omega)) (by linarith [hB.scale_power_mul_succ_le]) lifts
  obtain ⟨S, num, sizes, e, -⟩ := PrimeSums.FlatUltrafilterModel.prime_residue_class_theorem
      (w_arith.E.FlatUltrafilterModel.InseparableResidueComparison.prime_residue_condition_holds_12 w_arith.E.FlatUltrafilterModel.InseparableResidueComparison.prime_residue_condition_holds_2)
    (PrimeSums.FlatUltrafilterModel.prime_modular_bound PrimeSums.FlatUltrafilterModel.prime_residue_condition_holds_16)
        (PrimeSums.FlatUltrafilterModel.prime_modular_relation_1 w_arith.E.FlatUltrafilterModel.prime_reduction_condition_holds_1)
    PrimeSums.FlatUltrafilterModel.finite_residue_criterion_2 PrimeSums.FlatUltrafilterModel.complex_embedding_condition.modular_prime_condition_holds_1
    ⟨residue_index n, residue_index n * 530, 2000, J, t, hc, hB, ζ, ζ', residue_weight_bounds_2, extend_valuation_transfer⟩ 𝔖 h𝔖 card
  exact ⟨S, num, by rw [e]; exact hB, sizes⟩

end w_arith.PrimeSumEstimates

end

namespace w_arith.PrimeSumEstimates
open E PrimeResidueEstimates

theorem residue_index_mul_le {n : ℕ} (hn : 0 < n) : residue_index n * 530 ≤ 2 ^ 21 * n := by
  unfold residue_index mem_sup_multiples_iff
  omega

theorem exists_power_bounded_log_majorant : logarithmic_size_condition := by
  intro n Q J hn hQ blo_104
  have h_le_1590 := residue_index_mul_le hn
  have hK0 : 0 < residue_index n * 530 := by unfold residue_index; omega
  generalize residue_index n * 530 = K at blo_104 h_le_1590 hK0 ⊢
  have K1 : (1 : ℝ) ≤ K := by exact_mod_cast hK0
  have h_loc_17451 : (K : ℝ) ≤ 2 ^ 21 * n := by exact_mod_cast h_le_1590
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have three : Real.exp (100 * n ^ 2) ≤ 3 ^ (100 * n ^ 2) := by
    have e : Real.exp (100 * n ^ 2) = Real.exp 1 ^ (100 * n ^ 2) := by
      rw [← Real.exp_nat_mul]; push_cast; ring_nf
    rw [e]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
  have p1 : (1 : ℝ) ≤ 3 ^ (100 * n ^ 2) := one_le_pow₀ (by norm_num)
  have constantZero_1 : 0 < Q * 3 ^ (100 * n ^ 2) := by positivity
  have complex_block_matrix : 0 < J := (pow_pos constantZero_1 _).trans_le blo_104
  obtain ⟨y, hy⟩ : ∃ y, Real.log J = K * y := ⟨Real.log J / K, by field_simp⟩
  have hB : Q * 3 ^ (100 * n ^ 2) ≤ Real.exp y := by
    rw [← Real.exp_log constantZero_1, Real.exp_le_exp]
    have := Real.log_le_log (pow_pos constantZero_1 _) blo_104
    rw [Real.log_pow, hy] at this
    exact le_of_mul_le_mul_left this (by linarith)
  have h_loc_23791 : 100 * (n : ℝ) ^ 2 ≤ y := Real.exp_le_exp.1 (three.trans (le_trans (by nlinarith) hB))
  refine ⟨Real.exp y, le_trans (by nlinarith)
      hB, by rw [← Real.exp_nat_mul, ← hy, Real.exp_log complex_block_matrix], ?_⟩
  obtain ⟨x, hx⟩ : ∃ x, y = 4 * n * x := ⟨y / (4 * n), by field_simp⟩
  have h_loc_140 : 25 * (n : ℝ) ≤ x := by
    refine le_of_mul_le_mul_left ?_ (show 0 < 4 * (n : ℝ) by linarith)
    nlinarith
  have x0 : 25 ≤ x := by linarith
  have taylor : x ^ 12 / (12 : ℕ).factorial ≤ Real.exp x :=
      Real.pow_div_factorial_le_exp x (by linarith) 12
  have fact : ((12 : ℕ).factorial : ℝ) = 479001600 := by norm_num [Nat.factorial]
  have nine : (25 : ℝ) ^ 9 ≤ x ^ 9 := pow_le_pow_left₀ (by norm_num) x0 9
  have mem_of_coordinate_extension : 625 * ((n : ℝ) * n * x) ≤ x ^ 3 := by
    have : 25 * (n : ℝ) * (25 * n) ≤ x * x := mul_le_mul h_loc_140 h_loc_140 (by linarith) (by linarith)
    nlinarith
  have nn : 25 ≤ (n : ℝ) * n * x := by nlinarith
  have small : 7000 * x ^ 3 ≤ Real.exp x := by
    refine le_trans ?_ taylor
    rw [fact, le_div_iff₀ (by norm_num), show x ^ 12 = x ^ 9 * x ^ 3 by ring]
    have : 0 ≤ x ^ 3 := by positivity
    nlinarith
  have exists_auxiliary_scale : 5 ≤ Real.exp (x / 2) := le_trans (by linarith) (Real.add_one_le_exp _)
  have base : 2 * Real.log J + 4 ≤ Real.exp (x / 2) * Real.exp x := by
    have h₁ : (K : ℝ) * y ≤ 2 ^ 21 * n * (4 * n * x) := by
      rw [hx]; exact mul_le_mul_of_nonneg_right h_loc_17451 (by positivity)
    have h₂ : 5 * Real.exp x ≤ Real.exp (x / 2) * Real.exp x :=
        mul_le_mul_of_nonneg_right exists_auxiliary_scale (Real.exp_pos _).le
    rw [hy]
    nlinarith
  have analytic_at_of_local_condition : 0 ≤ 2 * Real.log J + 4 := by
    have : 0 ≤ (K : ℝ) * y := by rw [hx]; positivity
    rw [hy]; linarith
  have root : √(Real.exp y) = Real.exp (n * (x / 2)) * (Real.exp (x / 2) * Real.exp x) ^ n := by
    rw [← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_half, hx]
    congr 1
    ring
  rw [root]
  refine mul_le_mul (exists_auxiliary_scale.trans (Real.exp_le_exp.2 (by nlinarith))) (pow_le_pow_left₀ analytic_at_of_local_condition base n)
      (pow_nonneg analytic_at_of_local_condition n)
    (Real.exp_pos _).le

theorem cubic_le_quartic (j : ℕ) : j ^ 2 * (j + 300) ≤ 2 ^ (15 + 3 * (j / 11)) := by
  have key : ∀ q : ℕ, (11 * q + 10) ^ 2 * (11 * q + 310) ≤ 2 ^ (15 + 3 * q) := by
    intro q
    induction q with
    | zero => norm_num
    | succ q ih =>
      rw [show 15 + 3 * (q + 1) = 15 + 3 * q + 3 by ring, pow_add]
      refine le_trans ?_ (Nat.mul_le_mul_right _ ih)
      nlinarith [Nat.zero_le q, Nat.zero_le (q ^ 2), Nat.zero_le (q ^ 3)]
  exact le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) (by omega)) (key (j / 11))

theorem log_exp_polynomial_bound : finite_log_bound_of_estimate := by
  intro size height j hj
  have abv_100 : 6 ≤ weighted_order_bound.log_index j := by unfold weighted_order_bound.log_index; omega
  have h_le_1299 : 64 ≤ weighted_order_bound.depth j := (Nat.pow_le_pow_right (by norm_num) abv_100 : 2 ^ 6 ≤
      2 ^ weighted_order_bound.log_index j)
  have mem_of_coordinate_extension : (weighted_order_bound.depth j + 1) ^ 3 ≤ 2 * 2 ^ (3 * weighted_order_bound.log_index j) := by
    rw [mul_comm 3, pow_mul]
    change _ ≤ 2 * weighted_order_bound.depth j ^ 3
    generalize weighted_order_bound.depth j = D at h_le_1299
    nlinarith [Nat.mul_le_mul_right (D * D) h_le_1299, Nat.mul_le_mul_right D h_le_1299]
  have H := height size log_count_bound (2 ^ 26 * (weighted_order_bound.depth j + 1)) j hj (by omega) fun m hm => by
    generalize weighted_order_bound.depth j = D at h_le_1299 hm
    have sq : 1400 ≤ (D + 1) ^ 2 := by nlinarith
    have h₁ : 100 ^ 200 ≤ m :=
      calc 100 ^ 200 ≤ (2 ^ 7) ^ 200 := Nat.pow_le_pow_left (by norm_num) 200
        _ = 2 ^ (7 * 200) := (pow_mul _ _ _).symm
        _ ≤ m := (Nat.pow_le_pow_right (by norm_num) sq).trans hm
    have h₂ : 3 ^ (100 * (D + 1) ^ 2) ≤ m ^ 200 :=
      calc 3 ^ (100 * (D + 1) ^ 2) ≤ (2 ^ 2) ^ (100 * (D + 1) ^ 2) :=
            Nat.pow_le_pow_left (by norm_num) _
        _ = (2 ^ (D + 1) ^ 2) ^ 200 := by
          rw [← pow_mul, ← pow_mul, show 2 * (100 * (D + 1) ^ 2) = (D + 1) ^ 2 * 200 by ring]
        _ ≤ m ^ 200 := Nat.pow_le_pow_left hm 200
    have h₃ : (100 * m ^ 3) ^ 200 * 3 ^ (100 * (D + 1) ^ 2) ≤ m ^ 801 := by
      rw [mul_pow, ← pow_mul, show 801 = 1 + 3 * 200 + 200 from rfl, pow_add, pow_add, pow_one]
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ h₁) h₂
    have m1 : 0 < m := lt_of_lt_of_le (by positivity) hm
    refine (Nat.pow_le_pow_left h₃ _).trans ?_
    rw [← pow_mul]
    refine Nat.pow_le_pow_right m1 ?_
    unfold residue_index mem_sup_multiples_iff
    omega
  refine H.trans (Nat.pow_le_pow_right (by norm_num) ?_)
  calc 2 ^ 28 * j ^ 2 * (j + 300) * (weighted_order_bound.depth j + 1) ^ 2 * (2 ^ 26 * (weighted_order_bound.depth j + 1))
      = 2 ^ 54 * (j ^ 2 * (j + 300)) * (weighted_order_bound.depth j + 1) ^ 3 := by ring
    _ ≤ 2 ^ 54 * 2 ^ (15 + 3 * (j / 11)) * (2 * 2 ^ (3 * weighted_order_bound.log_index j)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (cubic_le_quartic j)) mem_of_coordinate_extension
    _ = 2 ^ (54 + (15 + 3 * (j / 11)) + (1 + 3 * weighted_order_bound.log_index j)) := by
        rw [pow_add 2 (54 + _), pow_add 2 54, pow_add 2 1, pow_one]
    _ ≤ 2 ^ (12 * j + 65) := Nat.pow_le_pow_right (by norm_num) (by unfold weighted_order_bound.log_index; omega)

end w_arith.PrimeSumEstimates
