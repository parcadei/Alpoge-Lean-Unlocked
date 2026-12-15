module
public import P.ExistsMonicAnnihilatorOfCommute_M05734

@[expose] public section

noncomputable section
namespace Ari_102.Pri_101.PolynomialElimination_2.PolynomialIdeals
open Polynomial

variable {p : ℕ} [hp : Fact p.Prime]

def witt_coordinate_expression {S : Type*} [CommRing S] (b : ℕ → S) (n : ℕ) (ξ : WittVector p S) (ν : S) : S :=
  ∏ k ∈ Finset.range n, ∑ i ∈ Finset.range (p ^ n), b i * (ξ.coeff k * ν ^ p ^ k) ^ i

theorem map_witt_coordinate_expression {S S' : Type*} [CommRing S] [CommRing S'] (f : S →+* S') (b : ℕ → S) (n : ℕ)
    (ξ : WittVector p S) (ν : S) :
    f (witt_coordinate_expression b n ξ ν) = witt_coordinate_expression (fun i => f (b i)) n (WittVector.map f ξ) (f ν) := by
  simp [witt_coordinate_expression, WittVector.map_coeff]

variable {T : Type*} [CommRing T]

theorem witt_coeff_comp_expansion (b : ℕ → T) (n : ℕ) (ξ : WittVector p T) :
    witt_coordinate_expression (fun i => C (b i)) n (WittVector.map C ξ) X =
      ∏ k ∈ Finset.range n, (mat_100 b (p ^ n)).comp (C (ξ.coeff k) * X ^ p ^ k) := by
  simp [witt_coordinate_expression, mat_100, WittVector.map_coeff, sum_comp]

theorem witt_single_term_remainder (n k : ℕ) (x : T) :
    X ^ p ^ n ∣ ((p ^ k : ℕ) : T[X]) * (truncated_polynomial p (fun _ => (1 : T)) n).comp (C x * X ^ p ^ k) -
      ∑ j ∈ Finset.range (n - k), C ((p : T) ^ k * x ^ p ^ j) * X ^ p ^ (k + j) := by
  have e : ((p ^ k : ℕ) : T[X]) * (truncated_polynomial p (fun _ => (1 : T)) n).comp (C x * X ^ p ^ k) =
      ∑ j ∈ Finset.range n, C ((p : T) ^ k * x ^ p ^ j) * X ^ p ^ (k + j) := by
    simp only [truncated_polynomial, sum_comp, map_one, one_mul, pow_comp, X_comp, Finset.mul_sum, mul_pow, ← pow_mul, ← pow_add,
      map_mul, map_pow, map_natCast, Nat.cast_pow, mul_assoc]
  rw [e, Finset.sum_range_sub_sum_range (Nat.sub_le n k)]
  refine Finset.dvd_sum fun j hj => Dvd.dvd.mul_left (pow_dvd_pow X ?_) _
  exact Nat.pow_le_pow_right hp.out.pos (by have := (Finset.mem_filter.1 hj).2; omega)

theorem witt_coefficient_remainder (n : ℕ) (ξ : WittVector p T) :
    truncated_polynomial p (fun j => WittVector.ghostComponent j ξ) n = ∑ k ∈ Finset.range n,
      ∑ j ∈ Finset.range (n - k), C ((p : T) ^ k * ξ.coeff k ^ p ^ j) * X ^ p ^ (k + j) := by
  rw [← Finset.sum_range_diag_flip n (fun k j => C ((p : T) ^ k * ξ.coeff k ^ p ^ j) * X ^ p ^ (k + j))]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [WittVector.ghostComponent_apply, aeval_wittPolynomial, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))]

theorem witt_ghost_truncation_identity {b : ℕ → T} {n : ℕ} (hb : polynomial_pair_condition_1 (p ^ n) (mat_100 b (p ^ n)) (truncated_polynomial p (fun _ => 1) n))
    (ξ : WittVector p T) : polynomial_pair_condition_1 (p ^ n) (witt_coordinate_expression (fun i => C (b i)) n (WittVector.map C ξ) X)
      (truncated_polynomial p (fun j => WittVector.ghostComponent j ξ) n) := by
  rw [witt_coeff_comp_expansion, witt_coefficient_remainder]
  exact polynomial_pair_condition_1.witt_filtration_finset_prod _ fun k _ =>
    (hb.comp (ξ.coeff k) (pow_ne_zero k hp.out.ne_zero)).congr (witt_single_term_remainder n k _)

theorem witt_expression_constant_coeff {b : ℕ → T} (hb : b 0 = 1) (n : ℕ) (ξ : WittVector p T) :
    (witt_coordinate_expression (fun i => C (b i)) n (WittVector.map C ξ) X).coeff 0 = 1 := by
  rw [witt_coeff_comp_expansion, coeff_zero_prod]
  refine Finset.prod_eq_one fun k _ => ?_
  rw [coeff_zero_eq_eval_zero, eval_comp, eval_mul, eval_pow, eval_X, zero_pow (pow_ne_zero k hp.out.ne_zero),
    mul_zero, ← coeff_zero_eq_eval_zero, coeff_truncation b (pow_pos hp.out.pos n), hb]

theorem variable_power_dvd_witt_expression [NoZeroDivisors T] [CharZero T] {b : ℕ → T} {n : ℕ} (analytic_polynomial_condition_of_special_linear : b 0 = 1)
    (hb : polynomial_pair_condition_1 (p ^ n) (mat_100 b (p ^ n)) (truncated_polynomial p (fun _ => 1) n)) (ξ η : WittVector p T) :
    X ^ p ^ n ∣ witt_coordinate_expression (fun i => C (b i)) n (WittVector.map C (ξ + η)) X -
      witt_coordinate_expression (fun i => C (b i)) n (WittVector.map C ξ) X * witt_coordinate_expression (fun i => C (b i)) n (WittVector.map C η) X := by
  have h := (witt_ghost_truncation_identity hb ξ).mul (witt_ghost_truncation_identity hb η)
  have e : truncated_polynomial p (fun j => WittVector.ghostComponent j ξ) n + truncated_polynomial p (fun j => WittVector.ghostComponent j η) n =
      truncated_polynomial p (fun j => WittVector.ghostComponent j (ξ + η)) n := by
    simp only [truncated_polynomial, map_add, add_mul, Finset.sum_add_distrib]
  rw [e] at h
  refine (witt_ghost_truncation_identity hb (ξ + η)).plane_interpolation_bound h ?_ (truncated_polynomial_constant_coeff_zero hp.out.ne_zero _ _)
  simp only [mul_coeff_zero, witt_expression_constant_coeff analytic_polynomial_condition_of_special_linear, mul_one]

theorem witt_expression_addition_law {b : ℕ → ℤ_[p]} {n : ℕ} (analytic_polynomial_condition_of_special_linear : b 0 = 1)
    (hb : polynomial_pair_condition_1 (p ^ n) (mat_100 b (p ^ n)) (truncated_polynomial p (fun _ => 1) n)) {S : Type*} [CommRing S] (f : ℤ_[p] →+* S)
    {ν : S} (hν : ν ^ p ^ n = 0) (ξ η : WittVector p S) :
    witt_coordinate_expression (fun i => f (b i)) n (ξ + η) ν = witt_coordinate_expression (fun i => f (b i)) n ξ ν * witt_coordinate_expression (fun i => f (b i)) n η ν := by
  let x : WittVector p (MvPolynomial (ℕ ⊕ ℕ) ℤ_[p]) := WittVector.mk p fun k => MvPolynomial.X (.inl k)
  let y : WittVector p (MvPolynomial (ℕ ⊕ ℕ) ℤ_[p]) := WittVector.mk p fun k => MvPolynomial.X (.inr k)
  let g : MvPolynomial (ℕ ⊕ ℕ) ℤ_[p] →+* S := MvPolynomial.eval₂Hom f (Sum.elim ξ.coeff η.coeff)
  let G : (MvPolynomial (ℕ ⊕ ℕ) ℤ_[p])[X] →+* S := eval₂RingHom g ν
  have hC (z : WittVector p (MvPolynomial (ℕ ⊕ ℕ) ℤ_[p])) :
      WittVector.map G (WittVector.map C z) = WittVector.map g z := by
    ext k
    simp [G, WittVector.map_coeff]
  have hx : WittVector.map g x = ξ := by
    ext k
    simp [g, x, WittVector.map_coeff]
  have hy : WittVector.map g y = η := by
    ext k
    simp [g, y, WittVector.map_coeff]
  have hb' := hb.map (MvPolynomial.C (σ := ℕ ⊕ ℕ))
  simp only [map_series_truncation, map_truncated_polynomial, map_one] at hb'
  have h := map_dvd G (variable_power_dvd_witt_expression (by simp [analytic_polynomial_condition_of_special_linear]) hb' x y)
  have hX : G X = ν := by simp [G]
  have hf (i : ℕ) : G (C (MvPolynomial.C (b i))) = f (b i) := by simp [G, g]
  simpa only [map_pow, map_sub, map_mul, map_witt_coordinate_expression, hC, map_add, hx, hy, hX, hf, hν, zero_dvd_iff,
    sub_eq_zero] using h

end Ari_102.Pri_101.PolynomialElimination_2.PolynomialIdeals
