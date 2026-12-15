module

public import P.RestrictionEstimateOfLocalBounds_M01098

@[expose] public section

noncomputable section
namespace w_arith.PolynomialMeasure_10.subspace_bound_condition
open MvPolynomial w_arith.V.EffectiveForm_1 Corollaries_1.DifferentialMatrixModel w_arith.PolynomialMeasure_10.Fra_100

namespace local_log_lower_bound


def extend_masked_coordinates (i : Fin 3) : Fin 2 ⊕ Fin 10 := .inr (![4, 5, 6] i)

def left_triple_index (i : Fin 3) : Fin 2 ⊕ Fin 10 := .inr (![1, 2, 3] i)

def right_triple_index (i : Fin 3) : Fin 2 ⊕ Fin 10 := .inr (![7, 8, 9] i)

def row_100 (d : Fin 2 → Fin 3 → ℚ) (i j : Fin 3) : ℚ := d 0 i * d 1 j - d 0 j * d 1 i

theorem projective_variable_index (c : Fin 3) (t : Fin 2) : projective_coordinate_variables c (index_of_mem_image c t) = .inl t := by
  fin_cases c <;> fin_cases t <;> rfl

theorem relation_coord_variable (c i : Fin 3) (x x₀ : Fin 3 → ℤ) : triple_relation_coordinates c x x₀ (projective_coordinate_variables c i) = x i := by
  fin_cases c <;> fin_cases i <;> simp [triple_relation_coordinates, projective_coordinate_variables, index_of_mem_image]

theorem triple_relation_extended_coord (c i : Fin 3) (x x₀ : Fin 3 → ℤ) : triple_relation_coordinates c x x₀ (extend_masked_coordinates i) = x i + 1 := by
  fin_cases i <;> simp [triple_relation_coordinates, extend_masked_coordinates]

theorem relation_coord_difference (c i : Fin 3) (x x₀ : Fin 3 → ℤ) : triple_relation_coordinates c x x₀ (left_triple_index i) = x i - x₀ i := by
  fin_cases i <;> simp [triple_relation_coordinates, left_triple_index]

theorem relation_coord_succ_difference (c i : Fin 3) (x x₀ : Fin 3 → ℤ) :
    triple_relation_coordinates c x x₀ (right_triple_index i) = x i - x₀ i + 1 := by
  fin_cases i <;> simp [triple_relation_coordinates, right_triple_index]

section Tangent
variable {c : Fin 3} {z : Fin 4 → ℚ} {X : Fin 2 ⊕ Fin 10 → ℚ} {v : Fin 2 → Fin 2 ⊕ Fin 10 → ℚ}

theorem projective_column_eq (h : polynomial_direction_condition_2 (chart_polynomials c) z X v) (s : Fin 2) (i : Fin 3) :
    v s (extend_masked_coordinates i) = v s (projective_coordinate_variables c i) ∧ v s (left_triple_index i) = v s (projective_coordinate_variables c i) ∧
      v s (right_triple_index i) = v s (projective_coordinate_variables c i) := by
  have e1 := h.2.2.2 s 1; have e2 := h.2.2.2 s 2; have spe_100 := h.2.2.2 s 3
  have finite_prime_condition_of_max_valuation_diff := h.2.2.2 s 4; have integral_polynomial_hypothesis_of_aux_conditions := h.2.2.2 s 5; have eval_zero_combination_eq_sq := h.2.2.2 s 6
  have h_loc_14860 := h.2.2.2 s 7; have differential_control_of_integrality := h.2.2.2 s 8; have field_condition_of_matrix_valuation := h.2.2.2 s 9
  simp [chart_polynomials, pderiv_X, Pi.single_apply, mul_sub, Finset.sum_sub_distrib] at e1 e2 spe_100 finite_prime_condition_of_max_valuation_diff integral_polynomial_hypothesis_of_aux_conditions eval_zero_combination_eq_sq h_loc_14860 differential_control_of_integrality field_condition_of_matrix_valuation
  fin_cases i <;> simp [extend_masked_coordinates, left_triple_index, right_triple_index] <;> refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem tangent_combination_annihilates_jacobian (h : polynomial_direction_condition_2 (chart_polynomials c) z X v) (s : Fin 2) :
    ∑ i, X (projective_coordinate_variables c i) * v s (projective_coordinate_variables c i) = 0 := by
  have := h.2.2.2 s 0
  fin_cases c <;> simp [chart_polynomials, projective_coordinate_variables, pderiv_X, Pi.single_apply, Fintype.sum_sum_type,
    Fin.sum_univ_succ] at this ⊢ <;> linarith

end Tangent

theorem minor_mul_eq_up_to_sign (c : Fin 3) (y : Fin 3 → ℚ) (d : Fin 2 → Fin 3 → ℚ)
    (hme_109 : ∀ s t, d s (index_of_mem_image c t) = if s = t then 1 else 0) (hsum : ∀ s, ∑ i, y i * d s i = 0) (k : Fin 3) :
    row_100 d (index_of_mem_image k 0) (index_of_mem_image k 1) * y c = y k ∨ row_100 d (index_of_mem_image k 0) (index_of_mem_image k 1) * y c = -y k := by
  have h0 := hsum 0
  have h1 := hsum 1
  have joint_filtration_holds := hme_109 0 0
  have eq_zero_or_one_2 := hme_109 0 1
  have joint_observable_some_none := hme_109 1 0
  have h_loc_14114 := hme_109 1 1
  simp only [Fin.sum_univ_three] at h0 h1
  fin_cases c <;> fin_cases k <;> simp [index_of_mem_image] at joint_filtration_holds eq_zero_or_one_2 joint_observable_some_none h_loc_14114 ⊢ <;>
    simp only [row_100, joint_filtration_holds, eq_zero_or_one_2, joint_observable_some_none, h_loc_14114] at h0 h1 ⊢ <;>
    first
    | (left; linear_combination h0) | (left; linear_combination -h0) | (left; linear_combination h1)
    | (left; linear_combination -h1) | (right; linear_combination h0) | (right; linear_combination -h0)
    | (right; linear_combination h1) | (right; linear_combination -h1) | (left; ring)

theorem coordinate_minor_eq_det_div (X : Fin 2 ⊕ Fin 10 → ℚ) (v : Fin 2 → Fin 2 ⊕ Fin 10 → ℚ) (p q : Fin 2 ⊕ Fin 10)
    (d : Fin 2 → Fin 3 → ℚ) (i j : Fin 3) (hp : ∀ s, v s p = d s i) (hq : ∀ s, v s q = d s j) :
    coordinate_minor X v ![p, q] = row_100 d i j / (X p * X q) := by
  simp [coordinate_minor, Matrix.det_fin_two, hp, hq, row_100]
  ring



theorem neg_log_padic_norm_eq_factorization {n : ℤ} (hn : n ≠ 0) (q : Nat.Primes) :
    -Real.log ((padicNorm q (n : ℚ) : ℚ) : ℝ) = (n.natAbs.factorization q : ℝ) * Real.log q := by
  have : Fact (q : ℕ).Prime := ⟨q.2⟩
  rw [padicNorm.eq_zpow_of_nonzero (by exact_mod_cast hn), Rat.cast_zpow, Rat.cast_natCast, Real.log_zpow,
    padicValRat.of_int, padicValInt, Nat.factorization_def _ q.2]
  push_cast
  simp only [padicValRat.of_nat, Int.cast_natCast]
  ring

theorem sum_neg_log_padic_norm {n : ℤ} (hn : n ≠ 0) :
    ∑ᶠ q : Nat.Primes, -Real.log ((padicNorm q (n : ℚ) : ℚ) : ℝ) = Real.log |(n : ℝ)| := by
  rw [finsum_congr (neg_log_padic_norm_eq_factorization hn)]
  set F : ℕ → ℝ := fun p => (n.natAbs.factorization p : ℝ) * Real.log p with hF
  have hprimes : ∑ᶠ q : Nat.Primes, F q = ∑ᶠ p : ℕ, F p := by
    rw [show (∑ᶠ q : Nat.Primes, F q) = ∑ᶠ q : {p : ℕ | p.Prime}, F q from rfl, finsum_subtype_eq_finsum_cond]
    refine finsum_congr fun p => ?_
    by_cases hp : p.Prime
    · simp [hp]
    · simp [hp, hF, Nat.factorization_eq_zero_of_not_prime _ hp]
  have exh_100 : Real.log (n.natAbs : ℝ) = ∑ᶠ p : ℕ, F p := by
    rw [Real.log_nat_eq_sum_factorization, Finsupp.sum,
      finsum_eq_sum_of_support_subset _ (s := n.natAbs.factorization.support)]
    intro p hp
    simp only [Function.mem_support, ne_eq, hF] at hp
    simp only [Finset.mem_coe, Finsupp.mem_support_iff]
    intro h
    exact hp (by simp [h])
  rw [hprimes, ← exh_100, Nat.cast_natAbs, Int.cast_abs]

theorem log_max_coord_lower_bound (x : Fin 3 → ℤ) (c : Fin 3) (m : ℕ) (hm : 0 < m) (hnorm : complex_family_size x = m)
    (hmax : ∀ i, |x i| ≤ |x c|) (hc : x c ≠ 0) : Real.log m / 2 - 1 ≤ Real.log |(x c : ℝ)| := by
  have hsq : (m : ℤ) ≤ 3 * x c ^ 2 := by
    have h0 := sq_le_sq.mpr (hmax 0)
    have h1 := sq_le_sq.mpr (hmax 1)
    have h2 := sq_le_sq.mpr (hmax 2)
    simp only [complex_family_size, dotProduct, Fin.sum_univ_three] at hnorm
    nlinarith
  have h_loc_16301 : (m : ℝ) ≤ 3 * |(x c : ℝ)| ^ 2 := by
    rw [sq_abs]
    exact_mod_cast hsq
  have habs : 0 < |(x c : ℝ)| := abs_pos.mpr (by exact_mod_cast hc)
  have exh_100 := Real.log_le_log (by exact_mod_cast hm) h_loc_16301
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at exh_100
  have h3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    linarith
  push_cast at exh_100
  linarith


theorem repeated_column_relation {c : Fin 3} {x x₀ : Fin 3 → ℤ} {ρ : ℝ} (hρ : 1 ≤ ρ)
    (h_loc_8553 : ∀ i, |((x i - x₀ i : ℤ) : ℝ)| ≤ ρ) {v : Fin 2 → Fin 2 ⊕ Fin 10 → ℚ} {d : Fin 2 → Fin 3 → ℚ}
    (hcols : ∀ s i, v s (left_triple_index i) = d s i ∧ v s (right_triple_index i) = d s i) {i j : Fin 3}
    (hD : row_100 d i j = 1 ∨ row_100 d i j = -1) :
    ∃ I, coordinate_minor (fun l => (triple_relation_coordinates c x x₀ l : ℚ)) v I ≠ 0 ∧
      -(2 * Real.log ρ) ≤ Real.log |((coordinate_minor (fun l => (triple_relation_coordinates c x x₀ l : ℚ)) v I : ℚ) : ℝ)| := by
  have entry : ∀ i, ∃ p : Fin 2 ⊕ Fin 10, (∀ s, v s p = d s i) ∧ (triple_relation_coordinates c x x₀ p : ℚ) ≠ 0 ∧
      |((triple_relation_coordinates c x x₀ p : ℚ) : ℝ)| ≤ ρ := by
    intro i
    by_cases h : x i - x₀ i = 0
    · refine ⟨right_triple_index i, fun s => (hcols s i).2, ?_, ?_⟩
      · rw [relation_coord_succ_difference, h]; norm_num
      · rw [relation_coord_succ_difference, h]; norm_num; exact hρ
    · refine ⟨left_triple_index i, fun s => (hcols s i).1, ?_, ?_⟩
      · rw [relation_coord_difference]; exact_mod_cast h
      · rw [relation_coord_difference, Rat.cast_intCast]; exact h_loc_8553 i
  obtain ⟨p, hp, hp0, h_arg_5633⟩ := entry i
  obtain ⟨p', hp', h_le_5329, h_arg_7939⟩ := entry j
  refine ⟨![p, p'], ?_, ?_⟩
  · rw [coordinate_minor_eq_det_div _ _ p p' d i j hp hp']
    refine div_ne_zero ?_ (mul_ne_zero hp0 h_le_5329)
    rcases hD with h | h <;> rw [h] <;> norm_num
  · rw [coordinate_minor_eq_det_div _ _ p p' d i j hp hp', Rat.cast_div, Rat.cast_mul, abs_div, abs_mul]
    have hm : |((row_100 d i j : ℚ) : ℝ)| = 1 := by rcases hD with h | h <;> rw [h] <;> norm_num
    have ha : 0 < |((triple_relation_coordinates c x x₀ p : ℚ) : ℝ)| := abs_pos.mpr (by exact_mod_cast hp0)
    have hb : 0 < |((triple_relation_coordinates c x x₀ p' : ℚ) : ℝ)| := abs_pos.mpr (by exact_mod_cast h_le_5329)
    rw [hm, one_div, Real.log_inv, neg_le_neg_iff]
    calc Real.log (|((triple_relation_coordinates c x x₀ p : ℚ) : ℝ)| * |((triple_relation_coordinates c x x₀ p' : ℚ) : ℝ)|)
        ≤ Real.log (ρ * ρ) := Real.log_le_log (mul_pos ha hb) (mul_le_mul h_arg_5633 h_arg_7939 hb.le (by linarith))
      _ = 2 * Real.log ρ := by rw [Real.log_mul (by positivity) (by positivity)]; ring

theorem projective_column_padic_relation {c : Fin 3} {x x₀ : Fin 3 → ℤ} {v : Fin 2 → Fin 2 ⊕ Fin 10 → ℚ} {d : Fin 2 → Fin 3 → ℚ}
    (q : Nat.Primes) (hcols : ∀ s i, v s (projective_coordinate_variables c i) = d s i ∧ v s (extend_masked_coordinates i) = d s i) {i j k : Fin 3}
    (hk : ¬ (q : ℤ) ∣ x k) (hD : row_100 d i j * x c = x k ∨ row_100 d i j * x c = -x k) :
    ∃ J, coordinate_minor (fun l => (triple_relation_coordinates c x x₀ l : ℚ)) v J ≠ 0 ∧
      (∀ s, padicNorm q (triple_relation_coordinates c x x₀ (J s) : ℚ) = 1) ∧
      padicNorm q (coordinate_minor (fun l => (triple_relation_coordinates c x x₀ l : ℚ)) v J) * padicNorm q (x c : ℚ) = 1 := by
  have : Fact (q : ℕ).Prime := ⟨q.2⟩
  have entry : ∀ i, ∃ p : Fin 2 ⊕ Fin 10, (∀ s, v s p = d s i) ∧ padicNorm q (triple_relation_coordinates c x x₀ p : ℚ) = 1 := by
    intro i
    by_cases h : (q : ℤ) ∣ x i
    · refine ⟨extend_masked_coordinates i, fun s => (hcols s i).2, ?_⟩
      rw [triple_relation_extended_coord, padicNorm.int_eq_one_iff]
      intro h1
      have h2 : (q : ℤ) = 1 := Int.eq_one_of_dvd_one (by positivity) ((Int.dvd_add_right h).mp h1)
      exact q.2.one_lt.ne' (by exact_mod_cast h2)
    · exact ⟨projective_coordinate_variables c i, fun s => (hcols s i).1, by rw [relation_coord_variable, padicNorm.int_eq_one_iff]; exact h⟩
  have eva_108 : ∀ r : ℚ, padicNorm q r = 1 → r ≠ 0 := fun r hr h0 => by simp [h0] at hr
  have val_151 : padicNorm q (x k : ℚ) = 1 := (padicNorm.int_eq_one_iff _).mpr hk
  have h_loc_8800 : padicNorm q (row_100 d i j) * padicNorm q (x c : ℚ) = 1 := by
    rw [← padicNorm.mul]
    rcases hD with h | h <;> rw [h]
    · exact val_151
    · rw [padicNorm.neg]; exact val_151
  have hm0 : row_100 d i j ≠ 0 := fun h0 => by simp [h0] at h_loc_8800
  obtain ⟨p, hp, hp1⟩ := entry i
  obtain ⟨p', hp', h_loc_15960⟩ := entry j
  refine ⟨![p, p'], ?_, ?_, ?_⟩
  · rw [coordinate_minor_eq_det_div _ _ p p' d i j hp hp']
    exact div_ne_zero hm0 (mul_ne_zero (eva_108 _ hp1) (eva_108 _ h_loc_15960))
  · intro s
    fin_cases s
    · exact hp1
    · exact h_loc_15960
  · rw [coordinate_minor_eq_det_div _ _ p p' d i j hp hp', padicNorm.div, padicNorm.mul, hp1, h_loc_15960, mul_one, div_one]
    exact h_loc_8800

theorem log_padic_norm_eq_neg_of_mul_one (q : Nat.Primes) {a b : ℚ} (hb : b ≠ 0) (h : padicNorm q a * padicNorm q b = 1) :
    Real.log ((padicNorm q a : ℚ) : ℝ) = -Real.log ((padicNorm q b : ℚ) : ℝ) := by
  have : Fact (q : ℕ).Prime := ⟨q.2⟩
  have ha : ((padicNorm q a : ℚ) : ℝ) ≠ 0 := by
    intro h0
    have : padicNorm q a = 0 := by exact_mod_cast h0
    simp [this] at h
  have hb' : ((padicNorm q b : ℚ) : ℝ) ≠ 0 := by
    have : padicNorm q b ≠ 0 := fun h0 => hb (padicNorm.zero_of_padicNorm_eq_zero h0)
    exact_mod_cast this
  rw [eq_neg_iff_add_eq_zero, ← Real.log_mul ha hb', ← Rat.cast_mul, h, Rat.cast_one, Real.log_one]

end local_log_lower_bound

open local_log_lower_bound in
theorem local_log_estimate : local_log_lower_bound := by
  intro c m x x₀ ρ hm hρ hnorm hcont hmax h_loc_8553 v wed_100
  set d : Fin 2 → Fin 3 → ℚ := fun s i => v s (projective_coordinate_variables c i) with hd
  have hme_109 : ∀ s t, d s (index_of_mem_image c t) = if s = t then 1 else 0 := fun s t => by
    simp only [hd, projective_variable_index]
    exact wed_100.2.2.1 s t
  have hsum : ∀ s, ∑ i, (x i : ℚ) * d s i = 0 := fun s => by
    simpa [hd, relation_coord_variable] using tangent_combination_annihilates_jacobian wed_100 s
  have hc : x c ≠ 0 := by
    intro h0
    have hz : ∀ i, x i = 0 := fun i => abs_nonpos_iff.mp (by simpa [h0] using hmax i)
    simp [complex_family_size, dotProduct, hz] at hnorm
    omega
  have hcols : ∀ s i, v s (projective_coordinate_variables c i) = d s i ∧ v s (extend_masked_coordinates i) = d s i ∧ v s (left_triple_index i) = d s i ∧
      v s (right_triple_index i) = d s i := fun s i => by
    obtain ⟨h1, h2, h3⟩ := projective_column_eq wed_100 s i
    exact ⟨rfl, h1, h2, h3⟩
  have h_loc_1476 := minor_mul_eq_up_to_sign c (fun i => (x i : ℚ)) d hme_109 hsum c
  have hc' : (x c : ℚ) ≠ 0 := by exact_mod_cast hc
  have hD1 : row_100 d (index_of_mem_image c 0) (index_of_mem_image c 1) = 1 ∨ row_100 d (index_of_mem_image c 0) (index_of_mem_image c 1) = -1 := by
    rcases h_loc_1476 with h | h
    · exact Or.inl ((mul_eq_right₀ hc').mp h)
    · exact Or.inr (mul_right_cancel₀ hc' (by rw [h]; ring))
  obtain ⟨I, hI0, hI⟩ := repeated_column_relation hρ h_loc_8553 (fun s i => ⟨(hcols s i).2.2.1, (hcols s i).2.2.2⟩) hD1
  have hprime : ∀ q : Nat.Primes, ∃ J, coordinate_minor (fun l => (triple_relation_coordinates c x x₀ l : ℚ)) v J ≠ 0 ∧
      (∀ s, padicNorm q (triple_relation_coordinates c x x₀ (J s) : ℚ) = 1) ∧
      padicNorm q (coordinate_minor (fun l => (triple_relation_coordinates c x x₀ l : ℚ)) v J) * padicNorm q (x c : ℚ) = 1 := by
    intro q
    obtain ⟨k, hk⟩ : ∃ k, ¬ (q : ℤ) ∣ x k := by
      by_contra szp_100
      push Not at szp_100
      have h1 : (q : ℤ) ∣ integer_vector_weight_1 x := Finset.dvd_gcd fun k _ => szp_100 k
      rw [hcont] at h1
      have h2 : (q : ℤ) = 1 := Int.eq_one_of_dvd_one (by positivity) h1
      exact q.2.one_lt.ne' (by exact_mod_cast h2)
    have hD := minor_mul_eq_up_to_sign c (fun i => (x i : ℚ)) d hme_109 hsum k
    exact projective_column_padic_relation q (fun s i => ⟨(hcols s i).1, (hcols s i).2.1⟩) hk hD
  choose b analytic_polynomial_condition_of_special_linear h_arg_3862 h_loc_23888 using hprime
  refine ⟨I, b, hI0, analytic_polynomial_condition_of_special_linear, ?_⟩
  have hnot : ∀ q : Nat.Primes, ¬ ∃ s, padicNorm q (triple_relation_coordinates c x x₀ (b q s) : ℚ) ≠ 1 :=
    fun q ⟨s, hs⟩ => hs (h_arg_3862 q s)
  have h_loc_5629 : ∀ q : Nat.Primes, Real.log ((padicNorm q (coordinate_minor (fun l => (triple_relation_coordinates c x x₀ l : ℚ)) v (b q))
      : ℚ) : ℝ) = -Real.log ((padicNorm q (x c : ℚ) : ℚ) : ℝ) := fun q => log_padic_norm_eq_neg_of_mul_one q hc' (h_loc_23888 q)
  simp only [local_coordinate_weight, hnot, and_false, ite_false, sub_zero, h_loc_5629]
  rw [sum_neg_log_padic_norm hc]
  have := log_max_coord_lower_bound x c m hm hnorm hmax hc
  linarith

end w_arith.PolynomialMeasure_10.subspace_bound_condition
