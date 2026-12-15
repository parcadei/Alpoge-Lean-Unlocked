module
public import Q.TangentMinorCrossIdentity_M56457

@[expose] public section

noncomputable section
namespace MultivariatePolynomial_2
open MvPolynomial
open scoped Polynomial ENNReal

namespace Count_1

lemma weighted_integral_mono {n m : ℕ} (x : ℝ≥0∞) (w : V n → ℕ) {A B : Mat_100 n m → Prop}
    (h : ∀ a, A a → B a) : paired_integrals_eq_diagonal x w A ≤ paired_integrals_eq_diagonal x w B := by
  classical
  unfold paired_integrals_eq_diagonal
  refine ENNReal.tsum_le_tsum fun a => ?_
  by_cases ha : A a
  · simp [ha, h a ha]
  · simp [ha]

lemma presentation_support_restriction {a b : ℝ≥0∞} (k : ℕ) (h : 2 ^ k * a ≤ 2 ^ k * b) : a ≤ b :=
  (ENNReal.mul_le_mul_iff_right (pow_ne_zero _ two_ne_zero)
    (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)).1 h

lemma paired_integral_identity_1 {n m p : ℕ} (hp : 0 < p) {x : ℝ≥0∞} (hx : x < 1) :
    paired_integrals_eq_diagonal (n := n) (m := m) x (vector_weight p) (fun _ => True) ≠ 0 ∧
    paired_integrals_eq_diagonal (n := n) (m := m) x (vector_weight p) (fun _ => True) ≠ ⊤ := by
  rw [paired_integral_identity]
  refine ⟨Finset.prod_ne_zero_iff.2 fun v _ =>
    ENNReal.inv_ne_zero.2 (ENNReal.sub_ne_top ENNReal.one_ne_top),
    ENNReal.prod_ne_top fun v _ => ENNReal.inv_ne_top.2 ?_⟩
  have hw : vector_weight p (v.1, v.2.val) ≠ 0 := by
    simp only [vector_weight]; exact mul_ne_zero (by omega) (pow_ne_zero _ hp.ne')
  exact (tsub_pos_of_lt (pow_lt_one₀ (by positivity) hx hw)).ne'

lemma tsum_half_pow_degree (n : ℕ) : ∑' e : Fin n → ℕ, (2⁻¹ : ℝ≥0∞) ^ (∑ i, e i) = 2 ^ n := by
  simp_rw [← Finset.prod_pow_eq_pow_sum]
  have := tsum_prod_pow_eq_prod_inv (ι := Fin n) (fun _ => (2⁻¹ : ℝ≥0∞))
  rw [this]
  simp [ENNReal.one_sub_inv_two]

end Count_1

open MultivariatePolynomial_2.Count_1 in
theorem count_1 (n q : ℕ) : ∃ c : ℕ, ∀ l : ℕ, ∃ m : ℕ, ∀ p : ℕ, 0 < p → ∀ T : ℕ,
    (m + 1) * (m + 2) * p ^ m ≤ T → ∃ x : ℝ≥0∞, 0 < x ∧ x < 1 ∧
      (q : ℝ≥0∞) * (∑ i : Fin n, paired_integrals_eq_diagonal (m := m) x (vector_weight p) (fun a => a.wt (coordinate_order p i) < l * T)
        + ∑ i : Fin n, paired_integrals_eq_diagonal (m := m) x (vector_weight p) (fun a => (l + c) * T < a.wt (coordinate_order p i))
        + ∑' e : Fin n → ℕ, ∑ i0 : Fin n, paired_integrals_eq_diagonal (m := m) x (prime_order p)
            (fun a => (∀ i, l * T ≤ a (i, 0)) ∧ (l + c) * T + 2 * T * ∑ i, e i < a.wt (coordinate_exponent_2 p i0)))
      < paired_integrals_eq_diagonal (n := n) (m := m) x (vector_weight p) (fun _ => True) := by
  classical
  obtain ⟨b, hb⟩ : ∃ b : ℕ, 8 * q * n ≤ 2 ^ b :=
    ⟨8 * q * n, (Nat.lt_two_pow_self).le⟩
  obtain ⟨c', hc'⟩ : ∃ c' : ℕ, 8 * q * n * 2 ^ n * 2 ^ ((b + 1) * n) ≤ 2 ^ c' :=
    ⟨_, (Nat.lt_two_pow_self).le⟩
  refine ⟨b + 1 + 2 * c', fun l => ?_⟩
  obtain ⟨h, h1, h2⟩ : ∃ h : ℕ, l + b ≤ 2 * h ∧ 2 * h ≤ l + b + 1 :=
    ⟨(l + b + 1) / 2, by omega, by omega⟩
  refine ⟨4 ^ h - 1, fun p hp T hT => ?_⟩
  set m := 4 ^ h - 1 with hm
  have h4 : m + 1 = 4 ^ h := by have := Nat.one_le_pow h 4 (by norm_num); omega
  have h_loc_2751 : (4 : ℕ) ^ h = 2 ^ (2 * h) := by rw [pow_mul]; norm_num
  have adj_101 : 0 < T := lt_of_lt_of_le
    (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (pow_pos hp _)) hT
  set z : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ ((1 : ℝ) / ((2 * T : ℕ) : ℝ)) with h_arg_1171
  have hz : z ^ (2 * T) = 2⁻¹ := by
    rw [h_arg_1171, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    have : (1 : ℝ) / ((2 * T : ℕ) : ℝ) * ((2 * T : ℕ) : ℝ) = 1 := by
      rw [div_mul_cancel₀]; exact_mod_cast (by omega : 2 * T ≠ 0)
    rw [this, ENNReal.rpow_one]
  have h_loc_8439 : 0 < z := ENNReal.rpow_pos (by simp) (by simp)
  have coordinate_height_bound_one : z < 1 := ENNReal.rpow_lt_one (ENNReal.inv_lt_one.2 (by norm_num))
    (div_pos one_pos (by exact_mod_cast (by omega : 0 < 2 * T)))
  have hx0 : 0 < z ^ 2 := pos_iff_ne_zero.2 (pow_ne_zero 2 h_loc_8439.ne')
  have hx1 : z ^ 2 < 1 := pow_lt_one₀ (by positivity) coordinate_height_bound_one two_ne_zero
  have h_loc_6446 : (z ^ 2) ^ T = 2⁻¹ := by rw [← pow_mul]; exact hz
  obtain ⟨hF0, h_loc_6618⟩ := paired_integral_identity_1 (n := n) (m := m) hp hx1
  set F := paired_integrals_eq_diagonal (n := n) (m := m) (z ^ 2) (vector_weight p) (fun _ => True) with h_loc_13165
  refine ⟨z ^ 2, hx0, hx1, ?_⟩
  have t1 : ∀ i : Fin n, 2 ^ b * paired_integrals_eq_diagonal (m := m) (z ^ 2) (vector_weight p)
      (fun a => a.wt (coordinate_order p i) < l * T) ≤ 2 * F := by
    intro i
    have hl := paired_integral_coordinate_bound (l := l) hp h_loc_6446 hT i
    apply presentation_support_restriction l
    have hc : (2 : ℝ≥0∞) ^ (l + b) ≤ ((m + 2 : ℕ) : ℝ≥0∞) := by
      have : 2 ^ (l + b) ≤ m + 2 := by
        calc 2 ^ (l + b) ≤ 2 ^ (2 * h) := Nat.pow_le_pow_right (by norm_num) h1
          _ = m + 1 := by rw [h4, h_loc_2751]
          _ ≤ m + 2 := by omega
      exact_mod_cast this
    calc 2 ^ l * (2 ^ b * paired_integrals_eq_diagonal (m := m) (z ^ 2) (vector_weight p) (fun a => a.wt (coordinate_order p i) < l * T))
        = 2 ^ (l + b) * paired_integrals_eq_diagonal (m := m) (z ^ 2) (vector_weight p) (fun a => a.wt (coordinate_order p i) < l * T) := by
          rw [pow_add, mul_assoc]
      _ ≤ ((m + 2 : ℕ) : ℝ≥0∞) * paired_integrals_eq_diagonal (m := m) (z ^ 2) (vector_weight p)
          (fun a => a.wt (coordinate_order p i) < l * T) := by gcongr
      _ ≤ 2 * 2 ^ l * F := hl
      _ = 2 ^ l * (2 * F) := by ring
  have t2 : ∀ i : Fin n, 2 ^ c' * paired_integrals_eq_diagonal (m := m) (z ^ 2) (vector_weight p)
      (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (coordinate_order p i)) ≤ 2 * F := by
    intro i
    have hu := bilinear_form_residue_invariant (u := h + c') hp hz h4.le i
    apply presentation_support_restriction h
    have hmono := weighted_integral_mono (m := m) (z ^ 2) (vector_weight p)
      (A := fun a => (l + (b + 1 + 2 * c')) * T < a.wt (coordinate_order p i))
      (B := fun a => 2 * (h + c') * T < a.wt (coordinate_order p i)) (fun a ha => lt_of_le_of_lt (by
        calc 2 * (h + c') * T = 2 * h * T + 2 * c' * T := by ring
          _ ≤ (l + b + 1) * T + 2 * c' * T := by gcongr
          _ = (l + (b + 1 + 2 * c')) * T := by ring) ha)
    calc 2 ^ h * (2 ^ c' * paired_integrals_eq_diagonal (m := m) (z ^ 2) (vector_weight p)
          (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (coordinate_order p i)))
        = 2 ^ (h + c') * paired_integrals_eq_diagonal (m := m) (z ^ 2) (vector_weight p)
          (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (coordinate_order p i)) := by rw [pow_add, mul_assoc]
      _ ≤ 2 ^ (h + c') * paired_integrals_eq_diagonal (m := m) (z ^ 2) (vector_weight p)
          (fun a => 2 * (h + c') * T < a.wt (coordinate_order p i)) := by gcongr
      _ ≤ 2 * 2 ^ h * F := hu
      _ = 2 ^ h * (2 * F) := by ring
  have hcast : ((m + 1 : ℕ) : ℝ≥0∞) ^ n ≤ 2 ^ (l * n) * 2 ^ ((b + 1) * n) := by
    have : (m + 1) ^ n ≤ 2 ^ (l * n) * 2 ^ ((b + 1) * n) := by
      rw [h4, h_loc_2751, ← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right (by norm_num)
        (le_of_le_of_eq (Nat.mul_le_mul_right n h2) (by ring))
    exact_mod_cast this
  have matrix_submodule_bound_combined : ∀ (e : Fin n → ℕ) (i0 : Fin n), 2 ^ c' * paired_integrals_eq_diagonal (m := m) (z ^ 2) (prime_order p)
      (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
        (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < a.wt (coordinate_exponent_2 p i0))
      ≤ (2⁻¹) ^ (∑ i, e i) * (2 * 2 ^ ((b + 1) * n) * F) := by
    intro e i0
    set E := ∑ i, e i with hE
    have hu := scaled_paired_integral_bound (u := h + c' + E) (l := l) hp hz h4.le i0
    have hmono := weighted_integral_mono (m := m) (z ^ 2) (prime_order p)
      (A := fun a => (∀ i, l * T ≤ a (i, 0)) ∧
        (l + (b + 1 + 2 * c')) * T + 2 * T * E < a.wt (coordinate_exponent_2 p i0))
      (B := fun a => (∀ i, l * T ≤ a (i, 0)) ∧ 2 * (h + c' + E) * T < a.wt (coordinate_exponent_2 p i0))
      (fun a ha => ⟨ha.1, lt_of_le_of_lt (by
        calc 2 * (h + c' + E) * T = 2 * h * T + (2 * c' * T + 2 * T * E) := by ring
          _ ≤ (l + b + 1) * T + (2 * c' * T + 2 * T * E) := by gcongr
          _ = (l + (b + 1 + 2 * c')) * T + 2 * T * E := by ring) ha.2⟩)
    set S := paired_integrals_eq_diagonal (m := m) (z ^ 2) (prime_order p)
      (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
        (l + (b + 1 + 2 * c')) * T + 2 * T * E < a.wt (coordinate_exponent_2 p i0)) with hS
    have double_block_equiv_1 : 2 ^ E * (2 ^ c' * S) ≤ 2 * 2 ^ ((b + 1) * n) * F := by
      apply presentation_support_restriction (h + l * n)
      calc 2 ^ (h + l * n) * (2 ^ E * (2 ^ c' * S)) = 2 ^ (h + c' + E) * 2 ^ (l * n) * S := by ring
        _ ≤ 2 ^ (h + c' + E) * 2 ^ (l * n) * paired_integrals_eq_diagonal (m := m) (z ^ 2) (prime_order p)
            (fun a => (∀ i, l * T ≤ a (i, 0)) ∧ 2 * (h + c' + E) * T < a.wt (coordinate_exponent_2 p i0)) := by
          gcongr
        _ ≤ 2 * 2 ^ h * ((m + 1 : ℕ) : ℝ≥0∞) ^ n * F := hu
        _ ≤ 2 * 2 ^ h * (2 ^ (l * n) * 2 ^ ((b + 1) * n)) * F := by gcongr
        _ = 2 ^ (h + l * n) * (2 * 2 ^ ((b + 1) * n) * F) := by ring
    calc 2 ^ c' * S = (2⁻¹) ^ E * (2 ^ E * (2 ^ c' * S)) := by
          rw [← mul_assoc, ← mul_pow, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
            one_pow, one_mul]
      _ ≤ _ := by gcongr
  have s1 : 4 * ((q : ℝ≥0∞) * ∑ i : Fin n, paired_integrals_eq_diagonal (m := m) (z ^ 2) (vector_weight p)
      (fun a => a.wt (coordinate_order p i) < l * T)) ≤ F := by
    apply presentation_support_restriction b
    calc 2 ^ b * (4 * ((q : ℝ≥0∞) * ∑ i : Fin n, paired_integrals_eq_diagonal (m := m) (z ^ 2) (vector_weight p)
          (fun a => a.wt (coordinate_order p i) < l * T)))
        = 4 * q * ∑ i : Fin n, 2 ^ b * paired_integrals_eq_diagonal (m := m) (z ^ 2) (vector_weight p)
          (fun a => a.wt (coordinate_order p i) < l * T) := by rw [← Finset.mul_sum]; ring
      _ ≤ 4 * q * ∑ i : Fin n, 2 * F := by
          gcongr 4 * q * ?_; exact Finset.sum_le_sum fun i _ => t1 i
      _ = ((8 * q * n : ℕ) : ℝ≥0∞) * F := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
      _ ≤ 2 ^ b * F := by gcongr; exact_mod_cast hb
  have s2 : 4 * ((q : ℝ≥0∞) * ∑ i : Fin n, paired_integrals_eq_diagonal (m := m) (z ^ 2) (vector_weight p)
      (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (coordinate_order p i))) ≤ F := by
    apply presentation_support_restriction c'
    calc 2 ^ c' * (4 * ((q : ℝ≥0∞) * ∑ i : Fin n, paired_integrals_eq_diagonal (m := m) (z ^ 2) (vector_weight p)
          (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (coordinate_order p i))))
        = 4 * q * ∑ i : Fin n, 2 ^ c' * paired_integrals_eq_diagonal (m := m) (z ^ 2) (vector_weight p)
          (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (coordinate_order p i)) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ 4 * q * ∑ i : Fin n, 2 * F := by
          gcongr 4 * q * ?_; exact Finset.sum_le_sum fun i _ => t2 i
      _ = ((8 * q * n : ℕ) : ℝ≥0∞) * F := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
      _ ≤ 2 ^ c' * F := by
          gcongr
          exact_mod_cast le_trans (le_trans (Nat.le_mul_of_pos_right _ (by positivity))
            (Nat.le_mul_of_pos_right _ (by positivity))) hc'
  have mul_vec_eq_zero_of_det_ne_zero : 4 * ((q : ℝ≥0∞) * ∑' e : Fin n → ℕ, ∑ i0 : Fin n, paired_integrals_eq_diagonal (m := m) (z ^ 2) (prime_order p)
      (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
        (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < a.wt (coordinate_exponent_2 p i0))) ≤ F := by
    apply presentation_support_restriction c'
    calc 2 ^ c' * (4 * ((q : ℝ≥0∞) * ∑' e : Fin n → ℕ, ∑ i0 : Fin n, paired_integrals_eq_diagonal (m := m) (z ^ 2)
          (prime_order p) (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
            (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < a.wt (coordinate_exponent_2 p i0))))
        = 4 * q * ∑' e : Fin n → ℕ, ∑ i0 : Fin n, 2 ^ c' * paired_integrals_eq_diagonal (m := m) (z ^ 2)
          (prime_order p) (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
            (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < a.wt (coordinate_exponent_2 p i0)) := by
          simp_rw [← Finset.mul_sum]; rw [ENNReal.tsum_mul_left]; ring
      _ ≤ 4 * q * ∑' e : Fin n → ℕ, ∑ i0 : Fin n,
          (2⁻¹) ^ (∑ i, e i) * (2 * 2 ^ ((b + 1) * n) * F) := by
          gcongr 4 * q * ?_
          exact ENNReal.tsum_le_tsum fun e => Finset.sum_le_sum fun i0 _ => matrix_submodule_bound_combined e i0
      _ = 4 * q * (n * (2 * 2 ^ ((b + 1) * n) * F) *
          ∑' e : Fin n → ℕ, (2⁻¹ : ℝ≥0∞) ^ (∑ i, e i)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          congr 1
          rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun e => by ring
      _ = ((8 * q * n * 2 ^ n * 2 ^ ((b + 1) * n) : ℕ) : ℝ≥0∞) * F := by
          rw [tsum_half_pow_degree]; push_cast; ring
      _ ≤ 2 ^ c' * F := by gcongr; exact_mod_cast hc'
  have key := add_le_add (add_le_add s1 s2) mul_vec_eq_zero_of_det_ne_zero
  have neg_three_quarters_lt_im : 3 * F < 4 * F := by
    rw [mul_comm 3, mul_comm 4]; exact ENNReal.mul_lt_mul_right hF0 h_loc_6618 (by norm_num)
  by_contra eva_108
  push Not at eva_108
  have : 4 * F ≤ 3 * F := by
    calc 4 * F ≤ 4 * ((q : ℝ≥0∞) * (∑ i : Fin n, paired_integrals_eq_diagonal (m := m) (z ^ 2) (vector_weight p)
          (fun a => a.wt (coordinate_order p i) < l * T)
        + ∑ i : Fin n, paired_integrals_eq_diagonal (m := m) (z ^ 2) (vector_weight p)
          (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (coordinate_order p i))
        + ∑' e : Fin n → ℕ, ∑ i0 : Fin n, paired_integrals_eq_diagonal (m := m) (z ^ 2) (prime_order p)
            (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
              (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < a.wt (coordinate_exponent_2 p i0)))) := by
          gcongr
      _ = _ := by ring
      _ ≤ F + F + F := key
      _ = 3 * F := by ring
  exact absurd neg_three_quarters_lt_im (not_lt.2 this)

end MultivariatePolynomial_2
