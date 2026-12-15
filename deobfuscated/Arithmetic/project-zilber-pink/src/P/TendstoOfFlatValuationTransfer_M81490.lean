module
public import Mathlib

@[expose] public section

noncomputable section
namespace Ari_102.Pri_101.PolynomialElimination_2.PolynomialIdeals
open Polynomial

variable {T T' : Type*} [CommRing T] [CommRing T'] {N : ℕ} {F G L L' : T[X]}

def polynomial_pair_condition_1 (N : ℕ) (F L : T[X]) : Prop := X ^ N ∣ X * derivative F - F * L

theorem polynomial_pair_condition_1.congr (h : polynomial_pair_condition_1 N F L) (hL : X ^ N ∣ L - L') : polynomial_pair_condition_1 N F L' := by
  unfold polynomial_pair_condition_1 at *; convert dvd_add h (dvd_mul_of_dvd_right hL F) using 1; ring

theorem polynomial_pair_condition_1.tendsto_of_flat_valuation_transfer : polynomial_pair_condition_1 N (1 : T[X]) 0 := ⟨0, by simp⟩

theorem polynomial_pair_condition_1.mul (h : polynomial_pair_condition_1 N F L) (h' : polynomial_pair_condition_1 N G L') : polynomial_pair_condition_1 N (F * G) (L + L') := by
  unfold polynomial_pair_condition_1 at *; rw [derivative_mul]
  convert dvd_add (dvd_mul_of_dvd_right h G) (dvd_mul_of_dvd_right h' F) using 1; ring

theorem polynomial_pair_condition_1.witt_filtration_finset_prod {ι : Type*} (s : Finset ι) {F L : ι → T[X]}
    (h : ∀ i ∈ s, polynomial_pair_condition_1 N (F i) (L i)) :
    polynomial_pair_condition_1 N (∏ i ∈ s, F i) (∑ i ∈ s, L i) := by
  induction s using Finset.cons_induction with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact polynomial_pair_condition_1.tendsto_of_flat_valuation_transfer
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.sum_cons]
    exact (h a (Finset.mem_cons_self a s)).mul (ih fun i hi => h i (Finset.mem_cons_of_mem hi))

theorem polynomial_pair_condition_1.pow (h : polynomial_pair_condition_1 N F L) (m : ℕ) : polynomial_pair_condition_1 N (F ^ m) (m * L) := by
  induction m with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul]; exact polynomial_pair_condition_1.tendsto_of_flat_valuation_transfer
  | succ m ih => simpa [pow_succ, add_mul] using ih.mul h

private theorem map_log_derivative_expression (f : T →+* T') :
    X * derivative (F.map f) - F.map f * L.map f = (X * derivative F - F * L).map f := by
  simp [derivative_map]

theorem polynomial_pair_condition_1.map (h : polynomial_pair_condition_1 N F L) (f : T →+* T') : polynomial_pair_condition_1 N (F.map f) (L.map f) := by
  rw [polynomial_pair_condition_1, map_log_derivative_expression]
  simpa using Polynomial.map_dvd f h

theorem polynomial_pair_condition_1.matrix_bound_of_split_map (f : T →+* T') (hf : Function.Injective f)
    (h : polynomial_pair_condition_1 N (F.map f) (L.map f)) : polynomial_pair_condition_1 N F L := by
  rw [polynomial_pair_condition_1, map_log_derivative_expression] at h
  refine X_pow_dvd_iff.2 fun m hm => hf ?_
  rw [map_zero, ← coeff_map]; exact X_pow_dvd_iff.1 h m hm

theorem polynomial_pair_condition_1.comp (h : polynomial_pair_condition_1 N F L) (c : T) {q : ℕ} (hq : q ≠ 0) :
    polynomial_pair_condition_1 N (F.comp (C c * X ^ q)) (q * L.comp (C c * X ^ q)) := by
  obtain ⟨D, hD⟩ := h
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hq
  set S : T[X] := C c * X ^ (r + 1) with hS
  have h_loc_9068 : X * derivative S = ((r + 1 : ℕ) : T[X]) * S := by
    rw [hS, derivative_C_mul, derivative_X_pow, Nat.add_sub_cancel, C_eq_natCast]
    ring
  have e : X * derivative (F.comp S) - F.comp S * (((r + 1 : ℕ) : T[X]) * L.comp S) =
      ((r + 1 : ℕ) : T[X]) * (X * derivative F - F * L).comp S := by
    simp only [derivative_comp, sub_comp, mul_comp, X_comp]
    linear_combination (derivative F).comp S * h_loc_9068
  rw [polynomial_pair_condition_1, e, hD, mul_comp, pow_comp, X_comp]
  have hX : X ∣ S := dvd_mul_of_dvd_right (dvd_pow_self X hq) _
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hX N) _) _

theorem coeff_x_mul_derivative (F : T[X]) (m : ℕ) : (X * derivative F).coeff m = m * F.coeff m := by
  rcases m with _ | m
  · simp
  · rw [coeff_X_mul, coeff_derivative, Nat.cast_succ]; exact mul_comm _ _

theorem polynomial_pair_condition_1.plane_interpolation_bound [NoZeroDivisors T] [CharZero T] (h : polynomial_pair_condition_1 N F L) (h' : polynomial_pair_condition_1 N G L)
    (h0 : F.coeff 0 = G.coeff 0) (hL : L.coeff 0 = 0) : X ^ N ∣ F - G := by
  have hE : polynomial_pair_condition_1 N (F - G) L := by
    unfold polynomial_pair_condition_1 at *; rw [derivative_sub]; convert dvd_sub h h' using 1; ring
  refine X_pow_dvd_iff.2 fun m => ?_
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro hm
  have hs : ((F - G) * L).coeff m = 0 := by
    rw [coeff_mul]; refine Finset.sum_eq_zero fun weighted_polynomial_degree hij => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    rcases Nat.eq_zero_or_pos weighted_polynomial_degree.2 with h2 | h2
    · rw [h2, hL, mul_zero]
    · rw [ih weighted_polynomial_degree.1 (by omega) (by omega), zero_mul]
  have hc := X_pow_dvd_iff.1 hE m hm
  rw [coeff_sub, coeff_x_mul_derivative, hs, sub_zero] at hc
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · rw [coeff_sub, h0, sub_self]
  · exact (mul_eq_zero.1 hc).resolve_left (Nat.cast_ne_zero.2 hpos.ne')

def mat_100 (a : ℕ → T) (N : ℕ) : T[X] := ∑ i ∈ Finset.range N, C (a i) * X ^ i

theorem coeff_truncation (a : ℕ → T) {m : ℕ} (hm : m < N) : (mat_100 a N).coeff m = a m := by
  rw [mat_100, finsetSum_coeff]; simp_rw [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]; simp [hm]

theorem map_series_truncation (a : ℕ → T) (f : T →+* T') : (mat_100 a N).map f = mat_100 (fun i => f (a i)) N := by
  simp only [mat_100, Polynomial.map_sum, Polynomial.map_mul, map_C, Polynomial.map_pow, map_X]

theorem partial_sum_succ_1 (a : ℕ → T) : mat_100 a (N + 1) = mat_100 a N + C (a N) * X ^ N := by
  simp only [mat_100, Finset.sum_range_succ]

theorem polynomial_pair_of_mean_square {a : ℕ → T}
    (h : ∀ m < N, m * a m = ∑ weighted_polynomial_degree ∈ Finset.HasAntidiagonal.antidiagonal m, a weighted_polynomial_degree.1 * L.coeff weighted_polynomial_degree.2) :
    polynomial_pair_condition_1 N (mat_100 a N) L := by
  refine X_pow_dvd_iff.2 fun m hm => ?_
  rw [coeff_sub, coeff_x_mul_derivative, coeff_truncation a hm, h m hm, coeff_mul, sub_eq_zero]
  refine Finset.sum_congr rfl fun weighted_polynomial_degree hij => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij; rw [coeff_truncation a (by omega)]

variable {p : ℕ}

variable (p) in
def truncated_polynomial (w : ℕ → T) (J : ℕ) : T[X] := ∑ j ∈ Finset.range J, C (w j) * X ^ p ^ j

theorem map_truncated_polynomial (w : ℕ → T) (J : ℕ) (f : T →+* T') :
    (truncated_polynomial p w J).map f = truncated_polynomial p (fun j => f (w j)) J := by
  simp only [truncated_polynomial, Polynomial.map_sum, Polynomial.map_mul, map_C, Polynomial.map_pow, map_X]

theorem truncated_polynomial_constant_coeff_zero (hp : p ≠ 0) (w : ℕ → T) (J : ℕ) : (truncated_polynomial p w J).coeff 0 = 0 := by
  rw [truncated_polynomial, finsetSum_coeff]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [coeff_C_mul_X_pow]; simp [hp, (pow_ne_zero j hp).symm]

theorem pow_dvd_trunc_sub (hp : p ≠ 0) (w : ℕ → T) {J J' : ℕ} (blo_104 : N ≤ p ^ J) (hJ' : N ≤ p ^ J') :
    X ^ N ∣ truncated_polynomial p w J - truncated_polynomial p w J' := by
  have key : ∀ {A B : ℕ}, N ≤ p ^ A → A ≤ B → X ^ N ∣ truncated_polynomial p w B - truncated_polynomial p w A := by
    intro A B hA hAB
    rw [truncated_polynomial, truncated_polynomial, ← Finset.sum_range_add_sum_Ico _ hAB, add_sub_cancel_left]
    refine Finset.dvd_sum fun j hj => dvd_mul_of_dvd_right (pow_dvd_pow X ?_) _
    exact hA.trans (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hp) (Finset.mem_Ico.1 hj).1)
  rcases le_total J J' with hle | hle
  · rw [← neg_sub, dvd_neg]; exact key blo_104 hle
  · exact key hJ' hle

end Ari_102.Pri_101.PolynomialElimination_2.PolynomialIdeals
