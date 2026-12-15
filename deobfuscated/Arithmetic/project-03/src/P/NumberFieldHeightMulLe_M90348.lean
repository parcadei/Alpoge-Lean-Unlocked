import Mathlib.LinearAlgebra.Lagrange
import P.FinitePlaceIntCastLeOne_M07896
import P.IdealLogarithmBound_M12819
import P.PeriodMatrixBoundPrincipleHolds_M52950
import P.IdealArithmeticBound_M99087

noncomputable section

namespace w_arith.Roth_1.Positivity_1

open w_arith.Roth_1.Subspace_1 Polynomial

private theorem log_two_le_one_2 : Real.log 2 ≤ 1 :=
  Real.log_two_lt_d9.le.trans (by norm_num)

private theorem number_field_height_int_cast_le_1 {K : Type} [Field K] [NumberField K] (z : ℤ) :
    number_field_height (z : K) ≤ |(z : ℝ)| := by
  have h1 := (num_103 K).2.2.2.1 z
  have h2 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < |(z : ℝ)| + 1)
  linarith

private theorem height_nat_cast_le_1 {K : Type} [Field K] [NumberField K] (m : ℕ) :
    number_field_height (m : K) ≤ m := by
  have h := number_field_height_int_cast_le_1 (K := K) (m : ℤ)
  simpa using h

private theorem height_neg_nat_cast_le {K : Type} [Field K] [NumberField K] (m : ℕ) :
    number_field_height (-(m : K)) ≤ m := by
  have h := number_field_height_int_cast_le_1 (K := K) (-(m : ℤ))
  simpa using h

private theorem number_field_height_mul_le_1 {K : Type} [Field K] [NumberField K] (a b : K) :
    number_field_height (a * b) ≤ number_field_height a + number_field_height b :=
  (ideal_logarithm_bound period_matrix_bound_principle_holds K a b).1

private theorem height_add_le_2 {K : Type} [Field K] [NumberField K] (a b : K) :
    number_field_height (a + b) ≤ number_field_height a + number_field_height b + Real.log 2 :=
  (ideal_logarithm_bound period_matrix_bound_principle_holds K a b).2

private theorem height_pow_1 {K : Type} [Field K] [NumberField K] (a : K) (l : ℕ) :
    number_field_height (a ^ l) = l * number_field_height a := by
  have h := ideal_arithmetic_bound period_matrix_bound_principle_holds K a (l : ℤ)
  simpa using h

private theorem height_inv {K : Type} [Field K] [NumberField K] (a : K) :
    number_field_height a⁻¹ = number_field_height a := by
  simpa using ideal_arithmetic_bound period_matrix_bound_principle_holds K a (-1)

def affine_height_degree_product_bound (E h n : ℕ) : ℕ := (E + 1) * (h + E * n + 1)

theorem height_eval_nat_le {K : Type} [Field K] [NumberField K] {p : K[X]} {E h n j : ℕ}
    (exists_weighted_homogeneous_monic_relation : p.natDegree ≤ E) (hh : ∀ l, number_field_height (p.coeff l) ≤ h) (hj : j ≤ n) :
    number_field_height (p.eval (j : K)) ≤ affine_height_degree_product_bound E h n := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le exists_weighted_homogeneous_monic_relation)]
  have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
  have h_loc_5629 : ∀ l ∈ Finset.range (E + 1),
      number_field_height (p.coeff l * (j : K) ^ l) ≤ (h : ℝ) + E * n := by
    intro l hl
    have hl' : (l : ℝ) ≤ E := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have h1 := number_field_height_mul_le_1 (p.coeff l) ((j : K) ^ l)
    rw [height_pow_1] at h1
    have h2 := height_nat_cast_le_1 (K := K) j
    have h3 : (l : ℝ) * number_field_height (j : K) ≤ E * n :=
      mul_le_mul hl' (h2.trans hj') ((num_103 K).2.2.1 _) (Nat.cast_nonneg E)
    linarith [hh l]
  have hsum := (num_103 K).1 ℕ (Finset.range (E + 1))
    (fun l => p.coeff l * (j : K) ^ l)
  have hle := Finset.sum_le_sum h_loc_5629
  beta_reduce at hsum hle
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle hsum
  have exh_100 : ((E : ℝ) + 1) * Real.log 2 ≤ (E : ℝ) + 1 :=
    mul_le_of_le_one_right (by positivity) log_two_le_one_2
  unfold affine_height_degree_product_bound
  push_cast at hle hsum ⊢
  linarith

private theorem height_coeff_prod_linear_le_1 {K : Type} [Field K] [NumberField K]
    (n : ℕ) (S : Finset ℕ) :
    (∀ l ∈ S, l ≤ n) → ∀ t, number_field_height ((∏ l ∈ S, (X - C (l : K))).coeff t) ≤
      3 ^ S.card * ((n : ℝ) + 1) := by
  have h0 : number_field_height (0 : K) ≤ 0 := by
    simpa using (num_103 K).1 Unit ∅ fun _ => (0 : K)
  induction S using Finset.induction_on with
  | empty =>
    intro _ t
    have h1 : number_field_height (1 : K) ≤ 0 := by
      simpa using (num_103 K).2.1 Unit ∅ fun _ => (0 : K)
    have hn : (0 : ℝ) ≤ 3 ^ (∅ : Finset ℕ).card * ((n : ℝ) + 1) := by positivity
    rw [Finset.prod_empty, coeff_one]
    split_ifs
    · linarith
    · linarith
  | insert a S ha ih =>
    intro hS t
    have hS' : ∀ l ∈ S, l ≤ n := fun l hl => hS l (Finset.mem_insert_of_mem hl)
    have han : (a : ℝ) ≤ n := by exact_mod_cast hS a (Finset.mem_insert_self a S)
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ]
    have hF : 0 ≤ (3 : ℝ) ^ S.card * ((n : ℝ) + 1) := by positivity
    have dimension_eq : (n : ℝ) + 1 ≤ 3 ^ S.card * ((n : ℝ) + 1) :=
      le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
    have h_le_8345 : number_field_height ((X * ∏ l ∈ S, (X - C (l : K))).coeff t) ≤
        3 ^ S.card * ((n : ℝ) + 1) := by
      cases t with
      | zero => rw [coeff_X_mul_zero]; exact h0.trans hF
      | succ t => rw [coeff_X_mul]; exact ih hS' t
    have co_mul_vec_eq_map_of_real_mul_vec : ((X - C (a : K)) * ∏ l ∈ S, (X - C (l : K))).coeff t =
        (X * ∏ l ∈ S, (X - C (l : K))).coeff t +
          (-(a : K)) * (∏ l ∈ S, (X - C (l : K))).coeff t := by
      rw [sub_mul, coeff_sub, coeff_C_mul]
      ring
    rw [co_mul_vec_eq_map_of_real_mul_vec]
    have h1 := height_add_le_2 ((X * ∏ l ∈ S, (X - C (l : K))).coeff t)
      ((-(a : K)) * (∏ l ∈ S, (X - C (l : K))).coeff t)
    have h2 := number_field_height_mul_le_1 (-(a : K)) ((∏ l ∈ S, (X - C (l : K))).coeff t)
    have h3 := height_neg_nat_cast_le (K := K) a
    have h4 := ih hS' t
    have exh_100 := log_two_le_one_2
    linarith

def polynomial_height_cutoff_1 (n H : ℕ) : ℕ :=
  (n + 1) * (H + (n + 1) * n + 3 ^ (n + 1) * (n + 1) + 1)

theorem height_coeff_le_of_eval {K : Type} [Field K] [NumberField K] {q : K[X]} {n H : ℕ}
    (exists_weighted_homogeneous_monic_relation : q.natDegree ≤ n) (com_102 : ∀ j ≤ n, number_field_height (q.eval (j : K)) ≤ H) (t : ℕ) :
    number_field_height (q.coeff t) ≤ polynomial_height_cutoff_1 n H := by
  classical
  have hinj : Set.InjOn (fun j : ℕ => (j : K)) (Finset.range (n + 1) : Set ℕ) :=
    fun a _ b _ hab => Nat.cast_injective hab
  have h_le_2070 : q.degree < (Finset.range (n + 1)).card := by
    rw [Finset.card_range, degree_lt_iff_coeff_zero]
    intro m hm
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hq := Lagrange.eq_interpolate hinj h_le_2070
  have hbasis : ∀ j, Lagrange.basis (Finset.range (n + 1)) (fun j : ℕ => (j : K)) j =
      C (∏ l ∈ (Finset.range (n + 1)).erase j, ((j : K) - l)⁻¹) *
        ∏ l ∈ (Finset.range (n + 1)).erase j, (X - C (l : K)) := by
    intro j
    simp only [Lagrange.basis, Lagrange.basisDivisor, Finset.prod_mul_distrib, map_prod]
  have hcoeff : q.coeff t = ∑ j ∈ Finset.range (n + 1), q.eval (j : K) *
      ((∏ l ∈ (Finset.range (n + 1)).erase j, ((j : K) - l)⁻¹) *
        (∏ l ∈ (Finset.range (n + 1)).erase j, (X - C (l : K))).coeff t) := by
    conv_lhs => rw [hq]
    rw [Lagrange.interpolate_apply, finsetSum_coeff]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hbasis j, coeff_C_mul, coeff_C_mul]
  rw [hcoeff]
  have h_loc_5629 : ∀ j ∈ Finset.range (n + 1), number_field_height (q.eval (j : K) *
      ((∏ l ∈ (Finset.range (n + 1)).erase j, ((j : K) - l)⁻¹) *
        (∏ l ∈ (Finset.range (n + 1)).erase j, (X - C (l : K))).coeff t)) ≤
      (H : ℝ) + (n + 1) * n + 3 ^ (n + 1) * (n + 1) := by
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hj' : (j : ℝ) ≤ n := by exact_mod_cast hjn
    have hmem : ∀ l ∈ (Finset.range (n + 1)).erase j, l ≤ n := fun l hl =>
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_of_mem_erase hl))
    have hcard : ((Finset.range (n + 1)).erase j).card ≤ n + 1 :=
      Finset.card_erase_le.trans (Finset.card_range _).le
    have h_loc_11165 : (((Finset.range (n + 1)).erase j).card : ℝ) ≤ n + 1 := by exact_mod_cast hcard
    have hc : number_field_height (∏ l ∈ (Finset.range (n + 1)).erase j, ((j : K) - l)⁻¹) ≤
        (n + 1) * n := by
      have hp := (num_103 K).2.1 ℕ ((Finset.range (n + 1)).erase j)
        (fun l => ((j : K) - l)⁻¹)
      have hl : ∀ l ∈ (Finset.range (n + 1)).erase j, number_field_height (((j : K) - l)⁻¹) ≤ n := by
        intro l hl
        rw [height_inv]
        have h1 := number_field_height_int_cast_le_1 (K := K) ((j : ℤ) - l)
        push_cast at h1
        have hl' : (l : ℝ) ≤ n := by exact_mod_cast hmem l hl
        have hab : |(j : ℝ) - l| ≤ n :=
          abs_sub_le_iff.mpr ⟨by linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)],
            by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]⟩
        linarith
      have det_eq_weight_two_minor := Finset.sum_le_sum hl
      beta_reduce at hp det_eq_weight_two_minor
      rw [Finset.sum_const, nsmul_eq_mul] at det_eq_weight_two_minor
      have h3 : (((Finset.range (n + 1)).erase j).card : ℝ) * n ≤ (n + 1) * n :=
        mul_le_mul_of_nonneg_right h_loc_11165 (Nat.cast_nonneg n)
      linarith
    have hP := height_coeff_prod_linear_le_1 (K := K) n ((Finset.range (n + 1)).erase j)
      hmem t
    have ten_101 : (3 : ℝ) ^ ((Finset.range (n + 1)).erase j).card ≤ 3 ^ (n + 1) :=
      pow_le_pow_right₀ (by norm_num) hcard
    have hP' : number_field_height ((∏ l ∈ (Finset.range (n + 1)).erase j, (X - C (l : K))).coeff t) ≤
        3 ^ (n + 1) * ((n : ℝ) + 1) :=
      hP.trans (mul_le_mul_of_nonneg_right ten_101 (by positivity))
    have h1 := number_field_height_mul_le_1 (q.eval (j : K))
      ((∏ l ∈ (Finset.range (n + 1)).erase j, ((j : K) - l)⁻¹) *
        (∏ l ∈ (Finset.range (n + 1)).erase j, (X - C (l : K))).coeff t)
    have h2 := number_field_height_mul_le_1 (∏ l ∈ (Finset.range (n + 1)).erase j, ((j : K) - l)⁻¹)
      ((∏ l ∈ (Finset.range (n + 1)).erase j, (X - C (l : K))).coeff t)
    have h3 := com_102 j hjn
    linarith
  have hsum := (num_103 K).1 ℕ (Finset.range (n + 1)) (fun j => q.eval (j : K) *
      ((∏ l ∈ (Finset.range (n + 1)).erase j, ((j : K) - l)⁻¹) *
        (∏ l ∈ (Finset.range (n + 1)).erase j, (X - C (l : K))).coeff t))
  have hle := Finset.sum_le_sum h_loc_5629
  beta_reduce at hsum hle
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle hsum
  have exh_100 : ((n : ℝ) + 1) * Real.log 2 ≤ (n : ℝ) + 1 :=
    mul_le_of_le_one_right (by positivity) log_two_le_one_2
  unfold polynomial_height_cutoff_1
  push_cast at hle hsum ⊢
  linarith

end w_arith.Roth_1.Positivity_1
