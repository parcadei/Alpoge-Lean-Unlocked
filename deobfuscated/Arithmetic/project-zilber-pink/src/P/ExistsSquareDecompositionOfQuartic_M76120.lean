import Mathlib

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.multivariate_polynomial_condition_29.PolynomialMatrix
open Real
variable {r b b' : ℕ} {𝒯 : Finset (Finset (Fin r))} {u : Fin r → ℂ} {t t' c p x y B : ℝ} {i : Fin r}

variable (𝒯 u) in
def paired_compatibility_data : ℝ := ∑ T ∈ 𝒯, ∏ i ∈ T, ‖u i‖ / ‖u‖
abbrev Gen_100 (𝒯 : Finset (Finset (Fin r))) (t : ℝ) (u : Fin r → ℂ) : Prop := ∃ i, {i} ∈ 𝒯 ∧ ‖u‖ ≤ t * ‖u i‖
theorem finrank_le_sum_local_contributions (h : {i} ∈ 𝒯) : ‖u i‖ / ‖u‖ ≤ paired_compatibility_data 𝒯 u := by
  simpa only [paired_compatibility_data, Finset.prod_singleton] using Finset.single_le_sum (f := fun T => ∏ i ∈ T, ‖u i‖ / ‖u‖) (fun _ _ => by positivity) h
theorem generated_in_degree_smul_iff {s : ℂ} (z : s ≠ 0) : Gen_100 𝒯 t (s • u) ↔ Gen_100 𝒯 t u := exists_congr fun i => and_congr_right' (by
  rw [norm_smul, Pi.smul_apply, norm_smul, mul_left_comm, mul_le_mul_iff_right₀ (norm_pos_iff.2 z)])
theorem generated_in_degree_mono (l : t ≤ t') (h : Gen_100 𝒯 t u) : Gen_100 𝒯 t' u := h.imp fun _ h => ⟨h.1, h.2.trans (by gcongr)⟩
theorem degree_pos_and_product_ge_one (z : u ≠ 0) (h : Gen_100 𝒯 t u) : 0 < t ∧ 1 ≤ t * paired_compatibility_data 𝒯 u := by
  obtain ⟨i, m, h⟩ := h
  have n := norm_pos_iff.2 z
  have o : 0 < t := pos_of_mul_pos_left (n.trans_le h) (norm_nonneg _)
  exact ⟨o, le_trans (by rwa [← mul_div_assoc, one_le_div n]) (mul_le_mul_of_nonneg_left (finrank_le_sum_local_contributions m) o.le)⟩
theorem ex_le_exp_mul (o : 0 < t) (h : 1 ≤ t * x) : exp (-t) ≤ x := by
  rw [exp_neg]; exact (inv_anti₀ o (by linarith [add_one_le_exp t])).trans ((inv_le_iff_one_le_mul₀' o).2 h)
theorem exists_quartic_decomposition (h : exp (-c) ≤ x) (k : (x / b) ^ b ≤ y) (l : 1 ≤ b) : exp (-(b * (c + b))) ≤ y := by
  have o : (0 : ℝ) < b := Nat.cast_pos.2 l
  rw [← mul_neg, exp_nat_mul, neg_add, exp_add]
  exact (pow_le_pow_left₀ (by positivity) (mul_le_mul h (ex_le_exp_mul o (mul_inv_cancel₀ o.ne').ge) (exp_pos _).le ((exp_pos _).le.trans h)) b).trans k
theorem exists_square_decomposition_of_quartic (m : {i} ∈ 𝒯) (h : exp (-c) ≤ ‖u i‖) (k : ‖u‖ ≤ exp p) : exp (-(c + p)) ≤ paired_compatibility_data 𝒯 u := by
  rw [neg_add', exp_sub]
  exact (div_le_div₀ (norm_nonneg _) h (((exp_pos _).trans_le h).trans_le (norm_le_pi_norm u i)) k).trans (finrank_le_sum_local_contributions m)
theorem valuation_bound_polynomial_eval (o : 0 ≤ x) (l : (b : ℝ) ≤ B) (h : x ≤ y) : (b * x) ^ b ≤ exp (B * (B * y)) := by
  have := b.cast_nonneg (α := ℝ)
  have := this.trans l
  refine (pow_le_pow_left₀ (by positivity) (show _ ≤ exp (b * x) by linarith [add_one_le_exp (b * x)]) b).trans ?_
  rw [← exp_nat_mul]; gcongr
theorem fin (o : 0 < x) (l : x ≤ b) (k : 2 * (b * b) ≤ b') : (b * (1 + b / x)) ^ b ≤ (b' / x) ^ b' := by
  have k' : (2 : ℝ) * (b * b) ≤ b' := by exact_mod_cast k
  have g : b ≤ b' := by nlinarith [Nat.le_mul_self b]
  refine (pow_le_pow_left₀ (by positivity) ?_ b).trans (pow_le_pow_right₀ ((one_le_div o).2 (l.trans (Nat.cast_le.2 g))) g)
  rw [le_div_iff₀ o, mul_assoc, add_mul, div_mul_cancel₀ _ o.ne']; nlinarith
theorem exists_double_option_extension (h : exp (-c) ≤ x) (l : c ≤ b) (k : 3 ^ b ≤ b') : 1 ≤ b' * x := by
  have : exp c ≤ b' := (exp_le_exp.2 l).trans ((exp_one_pow b).ge.trans
    ((pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le b).trans (by exact_mod_cast k)))
  exact le_trans (by rw [← exp_add, add_neg_cancel, exp_zero]) (mul_le_mul this h (exp_pos _).le b'.cast_nonneg)
theorem pow_le_pow_of_exponent_bound (h : 65536 ≤ B) (e : p = B * (B * (B + 2))) : B * (B + B + p + p + 1 + p + B) + B + p ≤ B ^ 5 := by
  have a : p ≤ 2 * B ^ 3 := by rw [e]; nlinarith [mul_nonneg (sq_nonneg B) (show 0 ≤ B - 2 by linarith)]
  have g : ∀ k : ℕ, 65536 * B ^ k ≤ B * B ^ k := fun k => by gcongr
  have := mul_le_mul_of_nonneg_left a (show 0 ≤ B by linarith)
  linarith [g 1, g 2, g 3, g 4]
theorem power_growth_estimate_of_le_pow (h : 65536 ≤ B) (o' : 0 ≤ y) (l : x ≤ B * (1 + y)) :
    B * (B * (1 + x) + B * (B * (1 + B * (B * x))) + B) ≤ B ^ 7 * (1 + y) := by
  have g : ∀ k : ℕ, 65536 * B ^ k ≤ B * B ^ k := fun k => by gcongr
  have exi_122 : 0 ≤ B := by linarith
  have a : B * (B * (1 + x) + B * (B * (1 + B * (B * x))) + B) ≤ B * (B * (1 + B * (1 + y)) + B * (B * (1 + B * (B * (B * (1 + y))))) + B) := by gcongr
  have a' : (B ^ 3 + B ^ 6) * y ≤ B ^ 7 * y := mul_le_mul_of_nonneg_right (by linarith [g 3, g 4, g 5, g 6, pow_nonneg exi_122 3]) o'
  linarith [g 2, g 3, g 4, g 5, g 6, pow_nonneg exi_122 2]
variable (one : ∀ T ∈ 𝒯, T.card = 1)
include one
theorem homogeneous_relation_matrix (o : 0 < paired_compatibility_data 𝒯 u) : ∃ i, {i} ∈ 𝒯 ∧ paired_compatibility_data 𝒯 u ≤ r * (‖u i‖ / ‖u‖) := by
  obtain ⟨T, m, h⟩ := 𝒯.exists_max_image (fun T => ∏ i ∈ T, ‖u i‖ / ‖u‖) (Finset.nonempty_of_sum_ne_zero o.ne')
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 (one T m)
  have c : 𝒯.card ≤ r := (Finset.card_le_card (t := Finset.univ.powersetCard 1) fun T m => by simp [one T m]).trans (by simp)
  refine ⟨i, m, (Finset.sum_le_card_nsmul _ _ _ h).trans ?_⟩
  rw [nsmul_eq_mul, Finset.prod_singleton]; gcongr
theorem le (o : 0 < paired_compatibility_data 𝒯 u) : paired_compatibility_data 𝒯 u ≤ r := let ⟨i, _, h⟩ := homogeneous_relation_matrix one o
  h.trans (mul_le_of_le_one_right r.cast_nonneg (div_le_one_of_le₀ (norm_le_pi_norm u i) (norm_nonneg _)))
theorem generated_in_degree_of_le (o : 0 < paired_compatibility_data 𝒯 u) (h : r ≤ t * paired_compatibility_data 𝒯 u) : Gen_100 𝒯 t u := (homogeneous_relation_matrix one o).imp fun i k => ⟨k.1, by
  have tendsto_inv_pow_at_top_zero : (0 : ℝ) < r := Nat.cast_pos.2 i.pos
  have a := h.trans (mul_le_mul_of_nonneg_left k.2 (pos_of_mul_pos_left (tendsto_inv_pow_at_top_zero.trans_le h) o.le).le)
  rw [mul_left_comm, le_mul_iff_one_le_right tendsto_inv_pow_at_top_zero, ← mul_div_assoc] at a
  exact (norm_nonneg u).eq_or_lt.elim (fun z => by rw [← z, div_zero] at a; linarith) fun z => (one_le_div z).1 a⟩
theorem exi_119 (h : exp (-c) ≤ paired_compatibility_data 𝒯 u) (k : 1 ≤ exp p * ‖u‖) (l : r ≤ B) : ∃ i, {i} ∈ 𝒯 ∧ exp (-(c + B + p)) ≤ ‖u i‖ := by
  refine (generated_in_degree_of_le one (t := exp (c + B)) ((exp_pos _).trans_le h) (le_trans ?_ (mul_le_mul_of_nonneg_left h (exp_pos _).le))).imp fun i a => ⟨a.1, ?_⟩
  · rw [← exp_add, add_neg_cancel_comm]; linarith [add_one_le_exp B]
  · rw [exp_neg, inv_le_iff_one_le_mul₀' (exp_pos _), exp_add, mul_comm _ (exp p), mul_assoc]
    exact k.trans (mul_le_mul_of_nonneg_left a.2 (exp_pos _).le)

end PolynomialMethods.multivariate_polynomial_condition_29.PolynomialMatrix
