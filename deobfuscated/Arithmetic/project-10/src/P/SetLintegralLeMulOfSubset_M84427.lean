import P.ExistsAdjoinCoeffsOfValuationCover_M09223

namespace w_arith.weighted_order_bound
open E

section valuation_extension_condition_2
variable {x y a b : ℕ}
private theorem set_lintegral_le_mul_of_subset (h : x ≤ 2 ^ a) (h' : y ≤ 2 ^ b) : x * y ≤ 2 ^ (a + b) :=
  (Nat.mul_le_mul h h').trans_eq (pow_add 2 a b).symm
private theorem exists_uniform_power_bound (h : x ≤ 2 ^ a) (k : ℕ) : x ^ k ≤ 2 ^ (a * k) :=
  (Nat.pow_le_pow_left h k).trans_eq (pow_mul 2 a k).symm
private theorem lifted_filtration_mono (h : x ≤ 2 ^ a) (hab : a ≤ b) : x ≤ 2 ^ b := h.trans (Nat.pow_le_pow_right two_pos hab)
private theorem lintegral_le_of_exceptional_set (h : x ≤ 2 ^ a) (h' : y ≤ 2 ^ b) (hab : b ≤ a) : x + y ≤ 2 ^ (a + 1) := by
  have := lifted_filtration_mono h' hab
  rw [pow_succ]
  omega
private theorem succ_le_two_pow_succ (h : x ≤ 2 ^ a) : x + 1 ≤ 2 ^ (a + 1) := lintegral_le_of_exceptional_set h (b := 0) le_rfl (Nat.zero_le a)
end valuation_extension_condition_2

theorem comparison_constant_le_two_pow {b n k B κ ε : ℕ} (hB : b + 3 ≤ B) (hn : 4 ≤ n) (hnb : n ≤ b) (hk : k ≤ 2 ^ κ)
    (hε : 2 * κ + b * b + 3 * b + 60 ≤ ε) : ConstantFamily_1.comparisonConstant_1 b n k ≤ 2 ^ (19 * (n ^ 2 * B * ε * B)) := by
  have blm_100 : 2 * b ≤ 2 ^ b := by
    obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    have : c < 2 ^ c := Nat.lt_two_pow_self
    rw [pow_succ]
    omega
  have h_le_8133 : 2 * b ≤ 2 ^ ε := lifted_filtration_mono blm_100 (by omega)
  have hE : 100 * (b + 1) * k * (10 ^ 4 * b ^ 2 * (2 * b) ^ b * k + 1) ≤ 2 ^ ε :=
    lifted_filtration_mono (set_lintegral_le_mul_of_subset (set_lintegral_le_mul_of_subset (set_lintegral_le_mul_of_subset (show 100 ≤ 2 ^ 7 by norm_num) (show b + 1 ≤ 2 ^ b by omega)) hk)
      (succ_le_two_pow_succ (set_lintegral_le_mul_of_subset (set_lintegral_le_mul_of_subset (set_lintegral_le_mul_of_subset (show 10 ^ 4 ≤ 2 ^ 14 by norm_num) (exists_uniform_power_bound (show b ≤ 2 ^ b by omega) 2))
        (exists_uniform_power_bound blm_100 b)) hk))) (by omega)
  simp only [ConstantFamily_1.comparisonConstant_1]
  generalize 100 * (b + 1) * k * (10 ^ 4 * b ^ 2 * (2 * b) ^ b * k + 1) = E at hE
  have h_le_3543 : n ≤ 2 ^ ε := by omega
  have hA : 4 * n * (5 + (b + 2) * E + 2 * b) ≤ 2 ^ (4 * ε) := by
    have h₁ : (b + 2) * E ≤ 2 ^ (ε + ε) := set_lintegral_le_mul_of_subset (by omega) hE
    have h₂ : 5 + (b + 2) * E ≤ 2 ^ (ε + ε + 1) :=
      (add_comm _ _).trans_le (lintegral_le_of_exceptional_set h₁ (show 5 ≤ 2 ^ 3 by norm_num) (by omega))
    exact lifted_filtration_mono (set_lintegral_le_mul_of_subset (set_lintegral_le_mul_of_subset (show 4 ≤ 2 ^ 2 by norm_num) h_le_3543) (lintegral_le_of_exceptional_set h₂ h_le_8133 (by omega))) (by omega)
  generalize 4 * n * (5 + (b + 2) * E + 2 * b) = A at hA
  have exi_138 : 16 * ε ≤ n ^ 2 * B * ε :=
    Nat.mul_le_mul_right ε ((Nat.pow_le_pow_left hn 2).trans (Nat.le_mul_of_pos_right _ (by omega)))
  have hH : (3 ^ (25 + b) * E ^ (b + 2)) ^ (8 * n ^ 2) ≤ 2 ^ (8 * (n ^ 2 * B * ε)) := by
    refine lifted_filtration_mono (exists_uniform_power_bound (set_lintegral_le_mul_of_subset (exists_uniform_power_bound (show 3 ≤ 2 ^ 2 by norm_num) _) (exists_uniform_power_bound hE _)) _) ?_
    have h₁ : 2 * (25 + b) + ε * (b + 2) ≤ ε * B :=
      le_trans (by rw [show b + 3 = b + 2 + 1 from rfl, mul_add_one]; omega) (Nat.mul_le_mul_left ε hB)
    exact (Nat.mul_le_mul_right _ h₁).trans_eq (by ring)
  generalize (3 ^ (25 + b) * E ^ (b + 2)) ^ (8 * n ^ 2) = H at hH
  generalize n ^ 2 * B * ε = W at exi_138 hH
  have hY : 7 * n * H * b * E ^ 3 * A ^ 2 ≤ 2 ^ (9 * W) :=
    lifted_filtration_mono (set_lintegral_le_mul_of_subset (set_lintegral_le_mul_of_subset (set_lintegral_le_mul_of_subset (set_lintegral_le_mul_of_subset (set_lintegral_le_mul_of_subset (show 7 ≤ 2 ^ 3 by norm_num) h_le_3543) hH) (show b ≤ 2 ^ ε by omega))
      (exists_uniform_power_bound hE 3)) (exists_uniform_power_bound hA 2)) (by omega)
  have h₁ : 9 * W * (2 * b) ≤ 18 * (W * B) := (Nat.mul_le_mul_left _ (show 2 * b ≤ 2 * B by omega)).trans_eq (by ring)
  have h₂ : W ≤ W * B := Nat.le_mul_of_pos_right _ (by omega)
  exact lifted_filtration_mono (lintegral_le_of_exceptional_set (set_lintegral_le_mul_of_subset (set_lintegral_le_mul_of_subset (set_lintegral_le_mul_of_subset (set_lintegral_le_mul_of_subset (set_lintegral_le_mul_of_subset (show 100 ≤ 2 ^ 7 by norm_num)
    (show b ≤ 2 ^ ε by omega)) h_le_3543) (exists_uniform_power_bound hE 3)) hA) (exists_uniform_power_bound hY (2 * b))) (show 100 ≤ 2 ^ 7 by norm_num) (by omega))
    (by omega)

theorem log_residue_bound_le_cubic {n : ℕ} (hn : 65 ≤ n) : 200 * PrimePowerResidues.logarithmic_growth_index_1 n ≤ 2 ^ 24 * (n * n * n) := by
  have q : 65 * n ≤ n * n := Nat.mul_le_mul_right n hn
  have hb : PrimePowerResidues.logarithmic_scale n ≤ 112 * (n * n) := by
    have h₁ : (108 * n + 72) * (n + 1) = 108 * (n * n) + 180 * n + 72 := by ring
    have h₂ : mem_sup_multiples_iff 2000 n ≤ n + 2000 := by unfold mem_sup_multiples_iff; omega
    unfold PrimePowerResidues.logarithmic_scale
    omega
  have hc : PrimePowerResidues.log_growth_index n ≤ 233 * n := by unfold PrimePowerResidues.log_growth_index; omega
  have h₁ : PrimePowerResidues.logarithmic_scale n * PrimePowerResidues.log_growth_index n ≤ 26096 * (n * n * n) := (Nat.mul_le_mul hb hc).trans_eq (by ring)
  have h₂ : n * n ≤ n * n * n := Nat.le_mul_of_pos_right _ (by omega)
  unfold PrimePowerResidues.logarithmic_growth_index_1
  omega

theorem prime_residue_bound_add_two_le {a n k u : ℕ} (hn : 65 ≤ n) (ha : 0 < a) (hu : n ≤ u) (han : a * n ≤ 1803 * u)
    (hk : k ≤ 2 ^ (48 * u)) : prime_residue_bound_of_binary_bound a 2 n k + 2 ≤ 2 ^ (2 ^ 103 * (u ^ 4 * n ^ 5)) := by
  have eva_110 : 65 * u ≤ u * u := Nat.mul_le_mul_right u (hn.trans hu)
  have differential_generating_system_2 := exists_uniform_power_bound hk 8
  simp only [prime_residue_bound_of_binary_bound, recursive_index_bound, prime_level_bound_of_quaternary_bound, prime_power_level_bound, triple_place_condition.logarithmic_partition_size]
  have hR : log_card_bound ((4 * 2 + 2) * a) 2 n (1000 * k ^ 8) ≤ 2 ^ (1160642560 * (u * u)) := by
    have h₁ : 2 * (1000 * k ^ 8) + 2 ≤ 2 ^ (385 * u) :=
      lifted_filtration_mono (lintegral_le_of_exceptional_set (set_lintegral_le_mul_of_subset (show 2 ≤ 2 ^ 1 by norm_num) (set_lintegral_le_mul_of_subset (show 1000 ≤ 2 ^ 10 by norm_num) differential_generating_system_2))
        (show 2 ≤ 2 ^ 1 by norm_num) (by omega)) (by omega)
    have h₂ : (4 * 2 + 14) * ((2 * 2 + 3) * ((4 * 2 + 2) * a) * n) + 10 * (2 + 2) ≤ 3014656 * u := by
      have : (2 * 2 + 3) * ((4 * 2 + 2) * a) * n = 70 * (a * n) := by ring
      omega
    exact lifted_filtration_mono (exists_uniform_power_bound h₁ _) ((Nat.mul_le_mul_left _ h₂).trans_eq (by ring))
  generalize log_card_bound ((4 * 2 + 2) * a) 2 n (1000 * k ^ 8) = R at hR
  obtain ⟨b, hb, b₁, b₂⟩ : ∃ b, (2 * 2 + 3) * ((4 * 2 + 2) * a) * n = b ∧ n ≤ b ∧ b + 3 ≤ 2 ^ 17 * u := by
    have : n ≤ a * n := Nat.le_mul_of_pos_left n ha
    exact ⟨70 * (a * n), by ring, by omega, by omega⟩
  rw [hb]
  have map_polynomial_family_comp : b * b ≤ 2 ^ 34 * (u * u) :=
    (Nat.mul_le_mul (show b ≤ 2 ^ 17 * u by omega) (show b ≤ 2 ^ 17 * u by omega)).trans_eq (by ring)
  have hF := comparison_constant_le_two_pow (κ := 2 ^ 33 * (u * u)) (ε := 2 ^ 36 * (u * u)) (k := 20 * R ^ 4) b₂ (by omega) b₁
    (lifted_filtration_mono (set_lintegral_le_mul_of_subset (show 20 ≤ 2 ^ 5 by norm_num) (exists_uniform_power_bound hR 4)) (by omega)) (by omega)
  generalize ConstantFamily_1.comparisonConstant_1 b n (20 * R ^ 4) = F at hF
  rw [show n ^ 2 * (2 ^ 17 * u) * (2 ^ 36 * (u * u)) * (2 ^ 17 * u) = 2 ^ 70 * (u * u * (u * u * n ^ 2)) by ring] at hF
  have w₁ : u * u ≤ u * u * (u * u * n ^ 2) := Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by positivity))
  have w₂ : u * u * (u * u * n ^ 2) * (n * n * n) = u ^ 4 * n ^ 5 := by ring
  generalize u * u * (u * u * n ^ 2) = W at hF w₁ w₂
  have hQ : 100 * (2 * R * F) ^ 3 ≤ 2 ^ (2 ^ 76 * W) :=
    lifted_filtration_mono (set_lintegral_le_mul_of_subset (show 100 ≤ 2 ^ 7 by norm_num) (exists_uniform_power_bound (set_lintegral_le_mul_of_subset (set_lintegral_le_mul_of_subset (show 2 ≤ 2 ^ 1 by norm_num) hR) hF) 3))
      (by omega)
  have w₃ : W ≤ u ^ 4 * n ^ 5 := w₂ ▸ Nat.le_mul_of_pos_right _ (by positivity)
  have hL : (100 * (2 * R * F) ^ 3) ^ (200 * PrimePowerResidues.logarithmic_growth_index_1 n) ≤ 2 ^ (2 ^ 100 * (u ^ 4 * n ^ 5)) :=
    lifted_filtration_mono (exists_uniform_power_bound hQ _) ((Nat.mul_le_mul_left _ (log_residue_bound_le_cubic hn)).trans_eq (by rw [← w₂]; ring))
  generalize u ^ 4 * n ^ 5 = V at w₃ hL
  exact lifted_filtration_mono (lintegral_le_of_exceptional_set (exists_uniform_power_bound (set_lintegral_le_mul_of_subset (set_lintegral_le_mul_of_subset (show 10 ^ 4 ≤ 2 ^ 14 by norm_num) differential_generating_system_2)
    (succ_le_two_pow_succ (set_lintegral_le_mul_of_subset (succ_le_two_pow_succ hL) hR))) 2) (show 2 ≤ 2 ^ 1 by norm_num) (by omega)) (by omega)

theorem log_exp_polynomial_bound : finite_log_bound_of_estimate := by
  intro hS j hj
  have hk := hS j hj
  have h_le_6384 : 64 ≤ depth j := (show 64 = 2 ^ 6 from rfl).trans_le
    (Nat.pow_le_pow_right two_pos (show 6 ≤ log_index j by unfold log_index; omega))
  have algebra_identity_eq_1 : depth j ^ 9 ≤ 2 ^ (log_index j * 9) := exists_uniform_power_bound le_rfl 9
  have h_le_1824 : (depth j + 1) ^ 9 ≤ 2 ^ (1 + log_index j * 9) := by
    have h := Nat.pow_le_pow_left (show 64 * (depth j + 1) ≤ 65 * depth j by omega) 9
    rw [mul_pow, mul_pow] at h
    refine le_trans ?_ (set_lintegral_le_mul_of_subset (show 2 ≤ 2 ^ 1 by norm_num) algebra_identity_eq_1)
    omega
  have coordinate_ratio_bound : j ^ 4 ≤ 2 ^ (14 + j / 11 * 4) := by
    have h₁ : j / 11 < 2 ^ (j / 11) := Nat.lt_two_pow_self
    refine (Nat.pow_le_pow_left (show j ≤ 11 * 2 ^ (j / 11) by omega) 4).trans ?_
    rw [mul_pow]
    exact set_lintegral_le_mul_of_subset (by norm_num) (exists_uniform_power_bound le_rfl 4)
  have main := prime_residue_bound_add_two_le (a := 3 * fiber_count_rigidity j + 5) (n := depth j + 1) (u := j * (depth j + 1)) (k := size j)
    (by omega) (by omega) (Nat.le_mul_of_pos_left _ (by omega))
    ((Nat.mul_le_mul_right _ (show 3 * fiber_count_rigidity j + 5 ≤ 1803 * j by unfold fiber_count_rigidity; omega)).trans_eq (mul_assoc _ _ _))
    (hk.trans_eq (by rw [mul_assoc]))
  refine lifted_filtration_mono main ?_
  rw [show (j * (depth j + 1)) ^ 4 * (depth j + 1) ^ 5 = j ^ 4 * (depth j + 1) ^ 9 by ring]
  exact lifted_filtration_mono (b := 36 * j + 107) (set_lintegral_le_mul_of_subset (le_refl (2 ^ 103)) (set_lintegral_le_mul_of_subset coordinate_ratio_bound h_le_1824)) (by unfold log_index; omega)

end w_arith.weighted_order_bound
