module
public import Mathlib

@[expose] public section

noncomputable section
namespace Ari_102.Pri_101.PolynomialElimination_2.PolynomialIdeals
open Polynomial

variable {T T' : Type*} [CommRing T] [CommRing T'] {N : ℕ} {F G L L' : T[X]}

def polynomial_pair_condition_1 (N : ℕ) (F L : T[X]) : Prop := X ^ N ∣ X * derivative F - F * L

theorem polynomial_pair_condition_1.congr (h : polynomial_pair_condition_1 N F L) (hL : X ^ N ∣ L - L') : polynomial_pair_condition_1 N F L' := by
  have e : X * derivative F - F * L' = (X * derivative F - F * L) + F * (L - L') := by ring
  rw [polynomial_pair_condition_1, e]
  exact dvd_add h (hL.mul_left F)

theorem polynomial_pair_condition_1.tendsto_of_flat_valuation_transfer : polynomial_pair_condition_1 N (1 : T[X]) 0 := by simp [polynomial_pair_condition_1]

theorem polynomial_pair_condition_1.mul (h : polynomial_pair_condition_1 N F L) (h' : polynomial_pair_condition_1 N G L') : polynomial_pair_condition_1 N (F * G) (L + L') := by
  have e : X * derivative (F * G) - F * G * (L + L') =
      G * (X * derivative F - F * L) + F * (X * derivative G - G * L') := by
    rw [derivative_mul]; ring
  rw [polynomial_pair_condition_1, e]
  exact dvd_add (Dvd.dvd.mul_left h G) (Dvd.dvd.mul_left h' F)

theorem polynomial_pair_condition_1.witt_filtration_finset_prod {ι : Type*} (s : Finset ι) {F L : ι → T[X]} (h : ∀ i ∈ s, polynomial_pair_condition_1 N (F i) (L i)) :
    polynomial_pair_condition_1 N (∏ i ∈ s, F i) (∑ i ∈ s, L i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using polynomial_pair_condition_1.tendsto_of_flat_valuation_transfer
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem polynomial_pair_condition_1.pow (h : polynomial_pair_condition_1 N F L) (m : ℕ) : polynomial_pair_condition_1 N (F ^ m) (m * L) := by
  simpa using polynomial_pair_condition_1.witt_filtration_finset_prod (Finset.range m) (F := fun _ => F) (L := fun _ => L) fun _ _ => h

theorem polynomial_pair_condition_1.map (h : polynomial_pair_condition_1 N F L) (f : T →+* T') : polynomial_pair_condition_1 N (F.map f) (L.map f) := by
  simpa [polynomial_pair_condition_1, derivative_map] using Polynomial.map_dvd f h

theorem polynomial_pair_condition_1.matrix_bound_of_split_map (f : T →+* T') (hf : Function.Injective f) (h : polynomial_pair_condition_1 N (F.map f) (L.map f)) :
    polynomial_pair_condition_1 N F L := by
  refine X_pow_dvd_iff.2 fun m hm => hf ?_
  rw [← coeff_map, map_zero]
  simpa [derivative_map] using X_pow_dvd_iff.1 h m hm

theorem polynomial_pair_condition_1.comp (h : polynomial_pair_condition_1 N F L) (c : T) {q : ℕ} (hq : q ≠ 0) :
    polynomial_pair_condition_1 N (F.comp (C c * X ^ q)) (q * L.comp (C c * X ^ q)) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq
  obtain ⟨D, hD⟩ := h
  have h1 := congrArg (fun P : T[X] => P.comp (C c * X ^ (r + 1))) hD
  simp only [sub_comp, mul_comp, pow_comp, X_comp] at h1
  refine ⟨((r : T[X]) + 1) * (C c * X ^ r) ^ N * D.comp (C c * X ^ (r + 1)), ?_⟩
  have h2 : (C c * X ^ (r + 1) : T[X]) ^ N = X ^ N * (C c * X ^ r) ^ N := by ring
  rw [h2] at h1
  rw [derivative_comp, derivative_C_mul, derivative_X_pow_succ, map_add, map_natCast, map_one]
  push_cast
  linear_combination ((r : T[X]) + 1) * h1

theorem coeff_x_mul_derivative (F : T[X]) (m : ℕ) : (X * derivative F).coeff m = m * F.coeff m := by
  cases m with
  | zero => simp
  | succ m => rw [coeff_X_mul, coeff_derivative]; push_cast; ring

theorem polynomial_pair_condition_1.plane_interpolation_bound [NoZeroDivisors T] [CharZero T] (h : polynomial_pair_condition_1 N F L) (h' : polynomial_pair_condition_1 N G L)
    (h0 : F.coeff 0 = G.coeff 0) (hL : L.coeff 0 = 0) : X ^ N ∣ F - G := by
  have hD : X ^ N ∣ X * derivative (F - G) - (F - G) * L := by
    have e : X * derivative (F - G) - (F - G) * L =
        (X * derivative F - F * L) - (X * derivative G - G * L) := by rw [derivative_sub]; ring
    rw [e]
    exact dvd_sub h h'
  suffices H : ∀ m ≤ N, X ^ m ∣ F - G from H N le_rfl
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    have ih := ih (by omega)
    have h1 : X ^ (m + 1) ∣ (F - G) * L := by
      rw [pow_succ]
      exact mul_dvd_mul ih (X_dvd_iff.2 hL)
    have h2 : X ^ (m + 1) ∣ X * derivative (F - G) := by
      simpa using dvd_add ((pow_dvd_pow X hm).trans hD) h1
    have h3 : (m : T) * (F - G).coeff m = 0 := by
      rw [← coeff_x_mul_derivative]
      exact X_pow_dvd_iff.1 h2 m (Nat.lt_succ_self m)
    have h4 : (F - G).coeff m = 0 := by
      rcases mul_eq_zero.1 h3 with h5 | h5
      · obtain rfl : m = 0 := by exact_mod_cast h5
        rw [coeff_sub, h0, sub_self]
      · exact h5
    refine X_pow_dvd_iff.2 fun d hd => ?_
    rcases Nat.lt_succ_iff_lt_or_eq.1 hd with hd | rfl
    · exact X_pow_dvd_iff.1 ih d hd
    · exact h4

def mat_100 (a : ℕ → T) (N : ℕ) : T[X] := ∑ i ∈ Finset.range N, C (a i) * X ^ i

theorem coeff_truncation (a : ℕ → T) {m : ℕ} (hm : m < N) : (mat_100 a N).coeff m = a m := by
  simp [mat_100, coeff_X_pow, hm]

theorem map_series_truncation (a : ℕ → T) (f : T →+* T') : (mat_100 a N).map f = mat_100 (fun i => f (a i)) N := by
  simp [mat_100, Polynomial.map_sum]

theorem partial_sum_succ_1 (a : ℕ → T) : mat_100 a (N + 1) = mat_100 a N + C (a N) * X ^ N := Finset.sum_range_succ _ _

theorem polynomial_pair_of_mean_square {a : ℕ → T}
    (h : ∀ m < N, m * a m = ∑ weighted_polynomial_degree ∈ Finset.HasAntidiagonal.antidiagonal m, a weighted_polynomial_degree.1 * L.coeff weighted_polynomial_degree.2) :
    polynomial_pair_condition_1 N (mat_100 a N) L := by
  refine X_pow_dvd_iff.2 fun m hm => ?_
  rw [coeff_sub, coeff_x_mul_derivative, coeff_truncation a hm, h m hm, coeff_mul, sub_eq_zero]
  refine Finset.sum_congr rfl fun weighted_polynomial_degree hij => ?_
  rw [coeff_truncation a (by have := Finset.HasAntidiagonal.mem_antidiagonal.1 hij; omega)]

variable {p : ℕ}

variable (p) in
def truncated_polynomial (w : ℕ → T) (J : ℕ) : T[X] := ∑ j ∈ Finset.range J, C (w j) * X ^ p ^ j

theorem map_truncated_polynomial (w : ℕ → T) (J : ℕ) (f : T →+* T') :
    (truncated_polynomial p w J).map f = truncated_polynomial p (fun j => f (w j)) J := by
  simp [truncated_polynomial, Polynomial.map_sum]

theorem truncated_polynomial_constant_coeff_zero (hp : p ≠ 0) (w : ℕ → T) (J : ℕ) : (truncated_polynomial p w J).coeff 0 = 0 := by
  have (j : ℕ) : 0 ≠ p ^ j := (pow_ne_zero j hp).symm
  simp [truncated_polynomial, coeff_X_pow, this]

theorem pow_dvd_trunc_sub (hp : p ≠ 0) (w : ℕ → T) {J J' : ℕ} (blo_104 : N ≤ p ^ J) (hJ' : N ≤ p ^ J') :
    X ^ N ∣ truncated_polynomial p w J - truncated_polynomial p w J' := by
  wlog hle : J' ≤ J generalizing J J'
  · rw [← dvd_neg, neg_sub]
    exact this hJ' blo_104 (by omega)
  rw [truncated_polynomial, truncated_polynomial, Finset.sum_range_sub_sum_range hle]
  refine Finset.dvd_sum fun j hj => Dvd.dvd.mul_left (pow_dvd_pow X (hJ'.trans ?_)) _
  exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero hp) (Finset.mem_filter.1 hj).2

end Ari_102.Pri_101.PolynomialElimination_2.PolynomialIdeals
