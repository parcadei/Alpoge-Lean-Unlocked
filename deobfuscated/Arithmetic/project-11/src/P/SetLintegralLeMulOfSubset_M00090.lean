import P.DimensionBoundImpPolynomialCondition_M57823
import P.UniformCardinalityBoundForPrimeResidue_M51623

namespace ExplicitBounds_1.PolynomialGrowthBounds
open w_arith w_arith.Roth_1 w_arith.PrimeSumEstimates

section valuation_extension_condition_2
variable {x y a b : ℕ}
private theorem set_lintegral_le_mul_of_subset (h : x ≤ 2 ^ a) (h' : y ≤ 2 ^ b) : x * y ≤ 2 ^ (a + b) :=
  (Nat.mul_le_mul h h').trans_eq (pow_add 2 a b).symm
private theorem exists_uniform_power_bound (h : x ≤ 2 ^ a) (k : ℕ) : x ^ k ≤ 2 ^ (a * k) :=
  (Nat.pow_le_pow_left h k).trans_eq (pow_mul 2 a k).symm
private theorem lifted_filtration_mono (h : x ≤ 2 ^ a) (hab : a ≤ b) : x ≤ 2 ^ b := h.trans (Nat.pow_le_pow_right
    two_pos hab)
private theorem lintegral_le_of_exceptional_set (h : x ≤ 2 ^ a) (h' : y ≤ 2 ^ b) (hab : b ≤ a) : x + y ≤ 2 ^ (a + 1) := by
  have := lifted_filtration_mono h' hab
  rw [pow_succ]
  omega
private theorem succ_le_two_pow_succ (h : x ≤ 2 ^ a) : x + 1 ≤ 2 ^ (a + 1) := lintegral_le_of_exceptional_set h (b := 0) le_rfl
    (Nat.zero_le a)
end valuation_extension_condition_2

private theorem self_le_prime_power_window (x : ℕ) : x ≤ 2 ^ x := Nat.lt_two_pow_self.le

theorem prime_residue_bound_le_exp {n k P : ℕ} (hP : 3 ≤ P) (hn : 26 ≤ n) (padic_value_prime_zpow : n ≤ 2 ^ (5 * P))
    (hk : k ≤ 2 ^ (45 * (P * n))) : prime_residue_bound_of_binary_bound log_count_bound 3 2 n k ≤ 2 ^ (2 ^ 51 * (P ^ 2 * n ^ 2 *
        n)) := by
  simp only [prime_residue_bound_of_binary_bound, weighted_order_bound.recursive_index_bound, prime_level_bound_of_quaternary_bound, prime_power_level_bound, weighted_order_bound.log_card_bound]
  rw [show (2 * 2 + 3) * ((4 * 2 + 2) * 3) = 210 from rfl]
  have u : 26 * P ≤ P * n := by nlinarith
  have v : 3 * (P * n * n) ≤ P ^ 2 * n ^ 2 := by nlinarith [Nat.zero_le (P * n * n)]
  have v' : P * n ≤ P * n * n := Nat.le_mul_of_pos_right _ (by omega)
  have differential_generating_system_2 := exists_uniform_power_bound hk 8
  have hX : 2 * (1000 * k ^ 8) + 2 ≤ 2 ^ (361 * (P * n)) :=
    lifted_filtration_mono (lintegral_le_of_exceptional_set (set_lintegral_le_mul_of_subset (show 2 ≤ 2 ^ 1 by norm_num) (set_lintegral_le_mul_of_subset (show 1000 ≤ 2 ^ 10 by norm_num) differential_generating_system_2))
      (show 2 ≤ 2 ^ 1 by norm_num) (by omega)) (by omega)
  have hR : (2 * (1000 * k ^ 8) + 2) ^ ((4 * 2 + 14) * (210 * n) + 10 * (2 + 2)) ≤ 2 ^ (1668542 *
      (P * n * n)) :=
    lifted_filtration_mono (exists_uniform_power_bound hX _) ((Nat.mul_le_mul_left _ (show _ ≤ 4622 * n by omega)).trans_eq (by ring))
  have hE : residue_level_bound 2 (1000 * k ^ 8) ≤ 2 ^ (7220 * (P * n)) := lifted_filtration_mono (exists_uniform_power_bound hX _) (by omega)
  have hD : prime_power_bound_1 210 n (residue_level_bound 2 (1000 * k ^ 8)) ≤ 2 ^ (2130000 * (P ^ 2 * n ^ 2))
      := by
    have hb := set_lintegral_le_mul_of_subset (show 210 ≤ 2 ^ 8 by norm_num) padic_value_prime_zpow
    have hd : local_log_prime_level_bound (210 * n) ^ 2 ≤ 78 * P :=
      (prime_level_sq_le (set_lintegral_le_mul_of_subset (show 6 ≤ 2 ^ 3 by norm_num) hb)).trans (by omega)
    have hl : Nat.log 2 n + 2 ≤ 6 * P := by
      have := (Nat.log_mono_right (b := 2) padic_value_prime_zpow).trans_eq (Nat.log_pow one_lt_two _)
      omega
    have h₁ : 210 * (Nat.log 2 n + 2) * n ^ 2 * local_log_prime_level_bound (210 * n) ^ 2 ≤ 98280 * (P ^ 2 * n ^ 2)
        :=
      (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hl)) hd).trans_eq (by ring)
    have h₂ := lifted_filtration_mono (b := 28890 * (P * n)) (set_lintegral_le_mul_of_subset (set_lintegral_le_mul_of_subset (set_lintegral_le_mul_of_subset (set_lintegral_le_mul_of_subset (show 128 ≤ 2 ^ 7 by
        norm_num)
      (exists_uniform_power_bound padic_value_prime_zpow 3)) (hd.trans (self_le_prime_power_window _))) (exists_uniform_power_bound hb 4)) (exists_uniform_power_bound hE 4)) (by omega)
    have h₃ : 28890 * (P * n) * (210 * n) = 6066900 * (P * n * n) := by ring
    exact lifted_filtration_mono (set_lintegral_le_mul_of_subset (set_lintegral_le_mul_of_subset (show 4 ≤ 2 ^ 2 by norm_num) (Nat.pow_le_pow_right two_pos h₁))
        (exists_uniform_power_bound h₂ _)) (by omega)
  generalize (2 * (1000 * k ^ 8) + 2) ^ ((4 * 2 + 14) * (210 * n) + 10 * (2 + 2)) = R at hR ⊢
  generalize prime_power_bound_1 210 n (residue_level_bound 2 (1000 * k ^ 8)) = D at hD ⊢
  have w₁ : n ^ 2 ≤ P ^ 2 * n ^ 2 := Nat.le_mul_of_pos_left _ (by positivity)
  generalize P ^ 2 * n ^ 2 = W at *
  have hQ := lifted_filtration_mono (b := 2 ^ 32 * W) (set_lintegral_le_mul_of_subset (exists_uniform_power_bound (set_lintegral_le_mul_of_subset (show 100 ≤ 2 ^ 7 by norm_num)
    (exists_uniform_power_bound (set_lintegral_le_mul_of_subset (succ_le_two_pow_succ hR) (exists_uniform_power_bound hD 2)) 3)) 200) (exists_uniform_power_bound (show 3 ≤ 2 ^ 2 by norm_num) (100
        * n ^ 2))) (by omega)
  have hK : E.PrimeResidueEstimates.residue_index n * 530 ≤ 2 ^ 17 * n := by
    unfold E.PrimeResidueEstimates.residue_index max_with_floor_ten
    omega
  have hL : log_count_bound n ((R + 1) * D ^ 2) ≤ 2 ^ (2 ^ 49 * (W * n)) :=
    lifted_filtration_mono (exists_uniform_power_bound hQ _) ((Nat.mul_le_mul_left _ hK).trans_eq (by ring))
  have w₃ : W ≤ W * n := Nat.le_mul_of_pos_right W (by omega)
  exact lifted_filtration_mono (exists_uniform_power_bound (set_lintegral_le_mul_of_subset (set_lintegral_le_mul_of_subset (show 10 ^ 4 ≤ 2 ^ 14 by norm_num) differential_generating_system_2) (succ_le_two_pow_succ (set_lintegral_le_mul_of_subset
      (succ_le_two_pow_succ hL) hR))) 2)
    (by omega)

theorem dimension_bound_le_exp {n d t P : ℕ} (hP : 3 ≤ P) (hn : 26 ≤ n) (padic_value_prime_zpow : n ≤ 2 ^ (5 * P)) (hd : d ≤ 2 ^ P)
    (hdt : d * (t + 1) ≤ 2 ^ P) : dimension_bound n d (unary_polynomial_degree_bound t) ≤ 2 ^ (45 * (P * n)) := by
  have u : 26 * P ≤ P * n := by nlinarith
  have he : polynomial_degree_bound_three_params n d (unary_polynomial_degree_bound t) ≤ 2 ^ (9 + 5 * P + P + P) :=
    (show polynomial_degree_bound_three_params n d (unary_polynomial_degree_bound t) = 384 * n * d * (d * (t + 1)) by unfold polynomial_degree_bound_three_params unary_polynomial_degree_bound; ring).trans_le
      (set_lintegral_le_mul_of_subset (set_lintegral_le_mul_of_subset (set_lintegral_le_mul_of_subset (show 384 ≤ 2 ^ 9 by norm_num) padic_value_prime_zpow) hd) hdt)
  have eight_mul_sq_le_add_three_cube := set_lintegral_le_mul_of_subset (show 4 ≤ 2 ^ 2 by norm_num) padic_value_prime_zpow
  have hE : size_bound_3 (2 * (n - 1)) (polynomial_degree_bound_three_params n d (unary_polynomial_degree_bound t)) ≤ 2 ^ (44 * (P * n)) :=
    lifted_filtration_mono (exists_uniform_power_bound (lifted_filtration_mono (b := 11 * P) ((show _ ≤ _ + 4 * n by omega).trans (lintegral_le_of_exceptional_set he eight_mul_sq_le_add_three_cube (by
        omega))) (by omega)) _)
      ((Nat.mul_le_mul_left _ (show _ ≤ 4 * n by omega)).trans_eq (by ring))
  have hK : polynomial_complexity_bound_5 n d (unary_polynomial_degree_bound t) ≤ 2 ^ (44 * (P * n)) :=
    lifted_filtration_mono (set_lintegral_le_mul_of_subset (set_lintegral_le_mul_of_subset ((Nat.sub_le d 1).trans hd) ((show n + 2 ≤ 4 * n by omega).trans eight_mul_sq_le_add_three_cube))
        (succ_le_two_pow_succ he)) (by omega)
  have h₁ := lifted_filtration_mono (b := 44 * (P * n)) eight_mul_sq_le_add_three_cube (by omega)
  have h₂ := lifted_filtration_mono (b := 44 * (P * n)) he (by omega)
  have h₃ := lifted_filtration_mono (b := 44 * (P * n)) (set_lintegral_le_mul_of_subset (show 8 ≤ 2 ^ 3 by norm_num) (succ_le_two_pow_succ (succ_le_two_pow_succ hd)))
      (by omega)
  refine lifted_filtration_mono (a := 44 * (P * n) + 5) ?_ (by omega)
  unfold dimension_bound auxiliary_dimension_bound_2
  rw [pow_add]
  omega

theorem binary_bound_explicit_exponent :
    binary_bound_condition fun d t => 2 ^ (2 ^ 64 * (t + 1) ^ 6 * (Nat.log 2 (d * (t + 1)) + 2) ^ 5) := by
  intro d t hd f h₁ h₂ α h₃ x y hy hC
  refine polynomial_elimination_condition_holds_11 _ (admissibility_of_polynomial_bounds (J₀ := prime_residue_bound_of_binary_bound log_count_bound 3 2) (Q :=
      prime_residue_bound_of_binary_bound log_count_bound 3 2)
    (fun n d t hn _ => uniform_cardinality_bound_for_prime_residue_bound (Fin 3) Unit (Fin 2) n 2 3 _ (by simp) (by simp) (by simp) (by
        norm_num)
      (dimension_bound_lower_estimates n d t).2.1 (by omega) (dimension_bound_lower_estimates n d t).1 (by
          have := (dimension_bound_lower_estimates n d t).2.1; omega))
    dimension_bound_imp_polynomial_condition polynomial_model_property polynomial_complexity_condition_holds_1) d t hd f h₁ h₂ α h₃ x y hy
        (le_trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.2 ?_) ?_) hC)
  · have hdt := (Nat.lt_pow_succ_log_self one_lt_two (d * (t + 1))).le
    have d₁ : d ≤ d * (t + 1) := Nat.le_mul_of_pos_right d t.succ_pos
    have t₁ : t + 1 ≤ d * (t + 1) := Nat.le_mul_of_pos_left _ (by omega)
    have l₁ : 1 ≤ Nat.log 2 d := Nat.log_pos one_lt_two hd
    have l₂ : Nat.log 2 d ≤ Nat.log 2 (d * (t + 1)) := Nat.log_mono_right d₁
    have sq : 1 ≤ (t + 1) ^ 2 := Nat.one_le_pow _ _ t.succ_pos
    obtain ⟨P, component_mul_projection_apply⟩ : ∃ P, P = Nat.log 2 (d * (t + 1)) + 2 := ⟨_, rfl⟩
    have hP : 3 ≤ P := by omega
    replace hdt : d * (t + 1) ≤ 2 ^ P := lifted_filtration_mono hdt (by omega)
    have n₁ : 26 ≤ degree_growth_bound_3 d t := by unfold degree_growth_bound_3; nlinarith
    have n₂ : degree_growth_bound_3 d t ≤ 12 * P * (t + 1) ^ 2 := by unfold degree_growth_bound_3; nlinarith
    have padic_value_prime_zpow : degree_growth_bound_3 d t ≤ 2 ^ (5 * P) := lifted_filtration_mono (n₂.trans (set_lintegral_le_mul_of_subset (set_lintegral_le_mul_of_subset (show 12 ≤ 2 ^ 4 by
        norm_num) (self_le_prime_power_window P))
      (exists_uniform_power_bound (t₁.trans hdt) 2))) (by omega)
    have hk := dimension_bound_le_exp hP n₁ padic_value_prime_zpow (d₁.trans hdt) hdt
    have hB := prime_residue_bound_le_exp hP n₁ padic_value_prime_zpow hk
    have top : P ^ 2 * degree_growth_bound_3 d t ^ 2 * degree_growth_bound_3 d t ≤ 1728 * ((t + 1) ^ 6 * P ^ 5) :=
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left n₂ 2)) n₂).trans_eq (by ring)
    have low : P * degree_growth_bound_3 d t ≤ P ^ 2 * degree_growth_bound_3 d t ^ 2 * degree_growth_bound_3 d t :=
      Nat.mul_le_mul_right _ ((Nat.le_self_pow two_ne_zero P).trans (Nat.le_mul_of_pos_right _ (by
          positivity)))
    have u : 26 * P ≤ P * degree_growth_bound_3 d t := by nlinarith
    have h_le_4040 : d + 4 ≤ 2 ^ (P + 1) := lintegral_le_of_exceptional_set (d₁.trans hdt) (show 4 ≤ 2 ^ 2 by norm_num) (by omega)
    have d₂ : d + 2 ≤ 2 ^ (P + 1) := by omega
    change _ ≤ 2 ^ (2 ^ 64 * (t + 1) ^ 6 * (Nat.log 2 (d * (t + 1)) + 2) ^ 5)
    rw [← component_mul_projection_apply, mul_assoc]
    exact lifted_filtration_mono (set_lintegral_le_mul_of_subset h_le_4040 (lintegral_le_of_exceptional_set (set_lintegral_le_mul_of_subset (succ_le_two_pow_succ (set_lintegral_le_mul_of_subset (succ_le_two_pow_succ (lintegral_le_of_exceptional_set hB hB le_rfl)) (exists_uniform_power_bound
        (succ_le_two_pow_succ hk) 2)))
      (exists_uniform_power_bound d₂ 2)) (set_lintegral_le_mul_of_subset (set_lintegral_le_mul_of_subset (show 8 ≤ 2 ^ 3 by norm_num) d₂) (t₁.trans hdt)) (by omega)))
          (by omega)
  · have : coefficientNorm_1 f = ((∑ i ∈ f.support, |f.coeff i| : ℤ) : ℝ) := by simp [coefficientNorm_1]
    rw [this]
    exact add_nonneg zero_le_one (Real.log_intCast_nonneg _)

end ExplicitBounds_1.PolynomialGrowthBounds
