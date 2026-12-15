import P.PairingAndFueterPolyaErrorBounds_M09089

open scoped BigOperators
noncomputable section
namespace w_arith.E.ConstantFamily_1
namespace ComputableFunction

theorem one_le_real_pow (a : ℝ) (ha : 1 ≤ a) : ∀ n : ℕ, 1 ≤ a ^ n
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ]
    have := one_le_real_pow a ha n
    nlinarith

theorem two_le_double_pow (b : ℕ) (hb : 1 ≤ b) : (2 : ℝ) ≤ (2 * (b : ℝ)) ^ b := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  rw [pow_succ]
  have hc : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
  have h1 : (2 : ℝ) ≤ 2 * ((c + 1 : ℕ) : ℝ) := by push_cast; linarith
  have h2 : (1 : ℝ) ≤ (2 * ((c + 1 : ℕ) : ℝ)) ^ c := one_le_real_pow _ (by linarith) c
  nlinarith

theorem pairing_bound_nonneg (b : ℕ) : 0 ≤ pairing_bound_1 b := by
  have h : 0 ≤ fueter_polya_bound_1 b (annihilate_creation_prod_of_vanish b) := by unfold fueter_polya_bound_1 isa_101 is_adic_complete_span_singleton; positivity
  unfold pairing_bound_1
  have := le_max_right (max (max (pairing_growth_constant b (annihilate_creation_prod_of_vanish b)) (real_growth_factor b (annihilate_creation_prod_of_vanish b))) (real_growth_constant b (annihilate_creation_prod_of_vanish b))) (fueter_polya_bound_1 b (annihilate_creation_prod_of_vanish b))
  linarith

theorem pairing_bound_le (b : ℕ) (hb : 1 ≤ b) : pairing_bound_1 b ≤ 10 ^ 4 * (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by
  have hB : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hX := two_le_double_pow b hb
  have hc0 : |annihilate_creation_prod_of_vanish b| = 65 * (b : ℝ) + 5 := by
    unfold annihilate_creation_prod_of_vanish
    rw [abs_of_nonneg (by positivity)]
    ring
  have submodule_independence : (b : ℝ) ≤ (b : ℝ) ^ 2 := by nlinarith
  have f1 : (b : ℝ) * (2 * (b : ℝ)) ^ b ≤ (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b :=
    mul_le_mul_of_nonneg_right submodule_independence (by linarith)
  have pair_eq_code_of_equality : (b : ℝ) ^ 2 * 2 ≤ (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b :=
    mul_le_mul_of_nonneg_left hX (by positivity)
  have f2 : 2 * (b : ℝ) ≤ (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by linarith
  have map_ring_bifiltration_exp_mul_exp : (2 : ℝ) ≤ (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by linarith
  have hT : fueter_polya_bound_1 b (annihilate_creation_prod_of_vanish b) ≤ 1600 * (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by
    simp only [fueter_polya_bound_1, isa_101, is_adic_complete_span_singleton, hc0]; nlinarith
  have h_loc_17455 : real_growth_constant b (annihilate_creation_prod_of_vanish b) ≤ 1600 * (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by
    simp only [real_growth_constant, fueter_polya_bound_1, growth_constant, isa_101, fueter_polya_constant, is_adic_complete_span_singleton, hc0]; nlinarith
  have h_ne_zero_522 : pairing_growth_constant b (annihilate_creation_prod_of_vanish b) ≤ 1600 * (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by
    simp only [pairing_growth_constant, real_growth_constant, fueter_polya_bound_1, growth_constant, fueter_polya_threshold, fueter_polya_bound, isa_101, fueter_polya_constant, is_adic_complete_span_singleton, hc0]; nlinarith
  have h_loc_6968 : real_growth_factor b (annihilate_creation_prod_of_vanish b) ≤ 1600 * (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by
    simp only [real_growth_factor, real_growth_constant, fueter_polya_bound_1, growth_constant, fueter_polya_threshold, fueter_polya_bound, isa_101, fueter_polya_constant, is_adic_complete_span_singleton, hc0]; nlinarith
  have hmax := max_le (max_le (max_le h_ne_zero_522 h_loc_6968) h_loc_17455) hT
  unfold pairing_bound_1
  nlinarith

theorem packing_coefficient_bounds (b k : ℕ) (hk : 1 ≤ k) : 0 < packing_coefficient_bound_1 b k ∧ packing_coefficient_bound_1 b k ≤ 1 ∧
    100 * ((b : ℝ) + 1) * packing_coefficient_bound_1 b k ≤ 1 ∧ pairing_bound_1 b * k * packing_coefficient_bound_1 b k ≤ 1 / k := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hc := pairing_bound_nonneg b
  have h_loc_24255 : 0 ≤ pairing_bound_1 b * k := mul_nonneg hc (by linarith)
  have hc1 : 0 < pairing_bound_1 b * k + 1 := by linarith
  have hp : (0 : ℝ) < 100 * ((b : ℝ) + 1) := by positivity
  have h1 : 0 < 1 / (100 * ((b : ℝ) + 1)) := by positivity
  have h2 : 0 < (1 / (k : ℝ)) / (pairing_bound_1 b * k + 1) := div_pos (by positivity) hc1
  have e0 : 0 < packing_coefficient_bound_1 b k := by unfold packing_coefficient_bound_1; exact lt_min one_pos (lt_min h1 h2)
  have e1 : packing_coefficient_bound_1 b k ≤ 1 := by unfold packing_coefficient_bound_1; exact min_le_left _ _
  have e2 : packing_coefficient_bound_1 b k ≤ 1 / (100 * ((b : ℝ) + 1)) := by
    unfold packing_coefficient_bound_1; exact (min_le_right _ _).trans (min_le_left _ _)
  have spe_100 : packing_coefficient_bound_1 b k ≤ (1 / (k : ℝ)) / (pairing_bound_1 b * k + 1) := by
    unfold packing_coefficient_bound_1; exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨e0, e1, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left e2 hp.le
    rwa [mul_one_div_cancel hp.ne'] at this
  · have h3 := mul_le_mul_of_nonneg_left spe_100 h_loc_24255
    have h4 : pairing_bound_1 b * k * ((1 / (k : ℝ)) / (pairing_bound_1 b * k + 1)) ≤ 1 / k := by
      rw [← mul_div_assoc, div_le_iff₀ hc1]
      have : (0 : ℝ) ≤ 1 / k := by positivity
      nlinarith
    linarith

def lie_adjoint_matrix (b k : ℕ) : ℕ := 100 * (b + 1) * k * (10 ^ 4 * b ^ 2 * (2 * b) ^ b * k + 1)
def theta_conjugation_inverse_matrix (b n k : ℕ) : ℕ := 4 * n * (5 + (b + 2) * lie_adjoint_matrix b k + 2 * b)
def cross_ratio_height (b n k : ℕ) : ℕ := (3 ^ (25 + b) * lie_adjoint_matrix b k ^ (b + 2)) ^ (8 * n ^ 2)
def computable_growth_bound (b n k : ℕ) : ℕ := 7 * n * cross_ratio_height b n k * b * lie_adjoint_matrix b k ^ 3 * theta_conjugation_inverse_matrix b n k ^ 2

theorem computable_growth_estimate (b n k : ℕ) :
    comparisonConstant_1 b n k = 100 * b * n * lie_adjoint_matrix b k ^ 3 * theta_conjugation_inverse_matrix b n k * computable_growth_bound b n k ^ (2 * b) + 100 := rfl

theorem pm {a a' m m' : ℕ} (ha : 1 ≤ a) (h : a ≤ a') (hm : m ≤ m') : a ^ m ≤ a' ^ m' :=
  le_trans (Nat.pow_le_pow_left h m) (Nat.pow_le_pow_right (by omega) hm)

section mono
variable {b b' n n' k k' : ℕ} (hb : 1 ≤ b) (hn : 1 ≤ n) (hk : 1 ≤ k) (h_ne_zero_1195 : b ≤ b') (hnn : n ≤ n') (h_le_515 : k ≤ k')
include hb hk in
theorem lie_adjoint_matrix_pos : 0 < lie_adjoint_matrix b k := by
  unfold lie_adjoint_matrix
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.succ_pos b)) (by omega)) (Nat.succ_pos _)
include hb h_ne_zero_1195 h_le_515 in
theorem lie_adjoint_matrix_mono : lie_adjoint_matrix b k ≤ lie_adjoint_matrix b' k' := by
  unfold lie_adjoint_matrix
  have hx : (2 * b) ^ b ≤ (2 * b') ^ b' := pm (by omega) (by omega) h_ne_zero_1195
  gcongr
include hb hk h_ne_zero_1195 hnn h_le_515 in
theorem theta_inverse_bound_mono : theta_conjugation_inverse_matrix b n k ≤ theta_conjugation_inverse_matrix b' n' k' := by
  unfold theta_conjugation_inverse_matrix
  have := lie_adjoint_matrix_mono hb h_ne_zero_1195 h_le_515
  gcongr
include hb hn hk in
theorem theta_conjugation_inverse_matrix_pos : 0 < theta_conjugation_inverse_matrix b n k := by
  unfold theta_conjugation_inverse_matrix
  exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by positivity)
include hb hk in
theorem cross_ratio_height_pos : 0 < cross_ratio_height b n k := by
  unfold cross_ratio_height
  exact pow_pos (Nat.mul_pos (pow_pos (by norm_num) _) (pow_pos (lie_adjoint_matrix_pos hb hk) _)) _
include hb hk h_ne_zero_1195 hnn h_le_515 in
theorem cross_ratio_height_mono : cross_ratio_height b n k ≤ cross_ratio_height b' n' k' := by
  unfold cross_ratio_height
  have h1 : 3 ^ (25 + b) ≤ 3 ^ (25 + b') := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : lie_adjoint_matrix b k ^ (b + 2) ≤ lie_adjoint_matrix b' k' ^ (b' + 2) := pm (lie_adjoint_matrix_pos hb hk) (lie_adjoint_matrix_mono hb h_ne_zero_1195 h_le_515) (by omega)
  have h3 : 3 ^ (25 + b) * lie_adjoint_matrix b k ^ (b + 2) ≤ 3 ^ (25 + b') * lie_adjoint_matrix b' k' ^ (b' + 2) := Nat.mul_le_mul h1 h2
  have h4 : 8 * n ^ 2 ≤ 8 * n' ^ 2 := by gcongr
  exact pm (Nat.mul_pos (pow_pos (by norm_num) _) (pow_pos (lie_adjoint_matrix_pos hb hk) _)) h3 h4
include hb hn hk in
theorem computable_growth_bound_pos : 0 < computable_growth_bound b n k := by
  unfold computable_growth_bound
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega))
    (cross_ratio_height_pos hb hk)) (by omega)) (pow_pos (lie_adjoint_matrix_pos hb hk) _)) (pow_pos (theta_conjugation_inverse_matrix_pos hb hn hk) _)
include hb hn hk h_ne_zero_1195 hnn h_le_515 in
theorem computable_growth_bound_mono : computable_growth_bound b n k ≤ computable_growth_bound b' n' k' := by
  unfold computable_growth_bound
  have h1 := cross_ratio_height_mono (n := n) (n' := n') hb hk h_ne_zero_1195 hnn h_le_515
  have h2 := lie_adjoint_matrix_mono hb h_ne_zero_1195 h_le_515
  have h3 := theta_inverse_bound_mono hb hk h_ne_zero_1195 hnn h_le_515
  gcongr
include hb hn hk h_ne_zero_1195 hnn h_le_515 in
theorem comparison_constant_mono : comparisonConstant_1 b n k ≤ comparisonConstant_1 b' n' k' := by
  rw [computable_growth_estimate, computable_growth_estimate]
  have h2 := lie_adjoint_matrix_mono hb h_ne_zero_1195 h_le_515
  have h3 := theta_inverse_bound_mono hb hk h_ne_zero_1195 hnn h_le_515
  have h4 : computable_growth_bound b n k ^ (2 * b) ≤ computable_growth_bound b' n' k' ^ (2 * b') :=
    pm (computable_growth_bound_pos hb hn hk) (computable_growth_bound_mono hb hn hk h_ne_zero_1195 hnn h_le_515) (by omega)
  gcongr
end mono

theorem comparison_constant_eq_hundred_of_prod_eq_zero (b n k : ℕ) (h : b * n * k = 0) : comparisonConstant_1 b n k = 100 := by
  rw [computable_growth_estimate]
  rcases Nat.mul_eq_zero.1 h with h | h
  · rcases Nat.mul_eq_zero.1 h with h | h <;> simp [h]
  · simp [h, lie_adjoint_matrix]

theorem add_residue_representatives {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) : Computable fun x => f x + g x :=
  Primrec.nat_add.to_comp.comp hf hg
theorem coeff_mul_sub_extremes_mem {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) : Computable fun x => f x * g x :=
  Primrec.nat_mul.to_comp.comp hf hg
theorem cartier_operator_pow_sub_pow {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) : Computable fun x => f x ^ g x :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg
theorem computable_const_nat (c : ℕ) : Computable fun _ : ℕ => c := Computable.const c

end ComputableFunction

open ComputableFunction in
theorem extension_size_bound : prime_measure_condition_2 :=
  ⟨fun b hb => ⟨pairing_bound_nonneg b, pairing_bound_le b hb⟩, fun b k hk => packing_coefficient_bounds b k hk⟩

open ComputableFunction in
theorem prime_measure_criterion : prime_measure_convergence := by
  intro b b' n n' k k' h_ne_zero_1195 hnn h_le_515
  by_cases h : b * n * k = 0
  · rw [comparison_constant_eq_hundred_of_prod_eq_zero b n k h, computable_growth_estimate]
    exact Nat.le_add_left _ _
  · have hb : 1 ≤ b := Nat.pos_of_ne_zero (fun h0 => h (by simp [h0]))
    have hn : 1 ≤ n := Nat.pos_of_ne_zero (fun h0 => h (by simp [h0]))
    have hk : 1 ≤ k := Nat.pos_of_ne_zero (fun h0 => h (by simp [h0]))
    exact comparison_constant_mono hb hn hk h_ne_zero_1195 hnn h_le_515

open ComputableFunction in
theorem component_count_le : computable_comparison_constant_diagonal := by
  have local_valuation_transfer_of_variable_family : Computable fun k : ℕ => k := Computable.id
  have hb : Computable fun k : ℕ => k ^ 2 := cartier_operator_pow_sub_pow local_valuation_transfer_of_variable_family (computable_const_nat 2)
  have hE : Computable fun k : ℕ => lie_adjoint_matrix (k ^ 2) k := by
    have h := coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat 100) (add_residue_representatives hb (computable_const_nat 1))) local_valuation_transfer_of_variable_family)
      (add_residue_representatives (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat (10 ^ 4)) (cartier_operator_pow_sub_pow hb (computable_const_nat 2))) (cartier_operator_pow_sub_pow (coeff_mul_sub_extremes_mem (computable_const_nat 2) hb) hb)) local_valuation_transfer_of_variable_family) (computable_const_nat 1))
    exact h
  have hA : Computable fun k : ℕ => theta_conjugation_inverse_matrix (k ^ 2) k k := by
    have h := coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat 4) local_valuation_transfer_of_variable_family) (add_residue_representatives (add_residue_representatives (computable_const_nat 5) (coeff_mul_sub_extremes_mem (add_residue_representatives hb (computable_const_nat 2)) hE)) (coeff_mul_sub_extremes_mem (computable_const_nat 2) hb))
    exact h
  have hH : Computable fun k : ℕ => cross_ratio_height (k ^ 2) k k := by
    have h := cartier_operator_pow_sub_pow (coeff_mul_sub_extremes_mem (cartier_operator_pow_sub_pow (computable_const_nat 3) (add_residue_representatives (computable_const_nat 25) hb)) (cartier_operator_pow_sub_pow hE (add_residue_representatives hb (computable_const_nat 2))))
      (coeff_mul_sub_extremes_mem (computable_const_nat 8) (cartier_operator_pow_sub_pow local_valuation_transfer_of_variable_family (computable_const_nat 2)))
    exact h
  have hY : Computable fun k : ℕ => computable_growth_bound (k ^ 2) k k := by
    have h := coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat 7) local_valuation_transfer_of_variable_family) hH) hb) (cartier_operator_pow_sub_pow hE (computable_const_nat 3))) (cartier_operator_pow_sub_pow hA (computable_const_nat 2))
    exact h
  have h := add_residue_representatives (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat 100) hb) local_valuation_transfer_of_variable_family) (cartier_operator_pow_sub_pow hE (computable_const_nat 3))) hA)
    (computable_const_nat 100)
  have h' : Computable fun k : ℕ =>
      100 * k ^ 2 * k * lie_adjoint_matrix (k ^ 2) k ^ 3 * theta_conjugation_inverse_matrix (k ^ 2) k k * computable_growth_bound (k ^ 2) k k ^ (2 * k ^ 2) + 100 := by
    have h2 := add_residue_representatives (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat 100) hb) local_valuation_transfer_of_variable_family) (cartier_operator_pow_sub_pow hE (computable_const_nat 3))) hA)
      (cartier_operator_pow_sub_pow hY (coeff_mul_sub_extremes_mem (computable_const_nat 2) hb))) (computable_const_nat 100)
    exact h2
  have heq : comparisonConstantDiagonal_1 = fun k : ℕ =>
      100 * k ^ 2 * k * lie_adjoint_matrix (k ^ 2) k ^ 3 * theta_conjugation_inverse_matrix (k ^ 2) k k * computable_growth_bound (k ^ 2) k k ^ (2 * k ^ 2) + 100 := by
    funext k; exact computable_growth_estimate (k ^ 2) k k
  unfold computable_comparison_constant_diagonal
  rw [heq]
  exact h'

end w_arith.E.ConstantFamily_1
