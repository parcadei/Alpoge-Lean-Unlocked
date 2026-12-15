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
  simp [witt_coordinate_expression, map_prod, map_sum]
variable {T : Type*} [CommRing T]

theorem witt_coeff_comp_expansion (b : ℕ → T) (n : ℕ) (ξ : WittVector p T) :
    witt_coordinate_expression (fun i => C (b i)) n (WittVector.map C ξ) X =
      ∏ k ∈ Finset.range n, (mat_100 b (p ^ n)).comp (C (ξ.coeff k) * X ^ p ^ k) := by
  simp [witt_coordinate_expression, mat_100]
theorem witt_single_term_remainder (n k : ℕ) (x : T) :
    X ^ p ^ n ∣ ((p ^ k : ℕ) : T[X]) * (truncated_polynomial p (fun _ => (1 : T)) n).comp (C x * X ^ p ^ k) -
      ∑ j ∈ Finset.range (n - k), C ((p : T) ^ k * x ^ p ^ j) * X ^ p ^ (k + j) := by
  have e : ((p ^ k : ℕ) : T[X]) * (truncated_polynomial p (fun _ => (1 : T)) n).comp (C x * X ^ p ^ k) =
      ∑ j ∈ Finset.range n, C ((p : T) ^ k * x ^ p ^ j) * X ^ p ^ (k + j) := by
    simp only [truncated_polynomial, sum_comp, Finset.mul_sum, mul_comp, C_comp, pow_comp, X_comp, map_one,
      one_mul, pow_add, pow_mul, map_mul, map_pow, map_natCast, Nat.cast_pow]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e, Finset.sum_range_sub_sum_range (Nat.sub_le n k)]
  refine Finset.dvd_sum fun j hj => (pow_dvd_pow X ?_).mul_left _
  exact Nat.pow_le_pow_right hp.out.pos (by have := (Finset.mem_filter.1 hj).2; omega)
theorem witt_coefficient_remainder (n : ℕ) (ξ : WittVector p T) :
    truncated_polynomial p (fun j => WittVector.ghostComponent j ξ) n = ∑ k ∈ Finset.range n,
      ∑ j ∈ Finset.range (n - k), C ((p : T) ^ k * ξ.coeff k ^ p ^ j) * X ^ p ^ (k + j) := by
  simp only [truncated_polynomial, WittVector.ghostComponent_apply, aeval_wittPolynomial, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm' (t' := Finset.range n) (s' := fun i => Finset.Ico i n) fun _ _ => by
    simp only [Finset.mem_range, Finset.mem_Ico]; omega]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_Ico_eq_sum_range]
  simp
theorem witt_ghost_truncation_identity {b : ℕ → T} {n : ℕ}
    (hb : polynomial_pair_condition_1 (p ^ n) (mat_100 b (p ^ n)) (truncated_polynomial p (fun _ => 1) n))
    (ξ : WittVector p T) : polynomial_pair_condition_1 (p ^ n) (witt_coordinate_expression (fun i => C (b i)) n (WittVector.map C ξ) X)
      (truncated_polynomial p (fun j => WittVector.ghostComponent j ξ) n) := by
  rw [witt_coeff_comp_expansion]
  refine (polynomial_pair_condition_1.witt_filtration_finset_prod _ fun k _ => hb.comp _ (pow_ne_zero k hp.out.ne_zero)).congr ?_
  rw [witt_coefficient_remainder, ← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun k _ => witt_single_term_remainder n k _
theorem witt_expression_constant_coeff {b : ℕ → T} (hb : b 0 = 1) (n : ℕ) (ξ : WittVector p T) :
    (witt_coordinate_expression (fun i => C (b i)) n (WittVector.map C ξ) X).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, witt_coordinate_expression, eval_prod]
  refine Finset.prod_eq_one fun k _ => ?_
  rw [eval_finset_sum, Finset.sum_eq_single 0]
  · simp [hb]
  · intro i _ hi
    simp [zero_pow hi, zero_pow (pow_ne_zero k hp.out.ne_zero)]
  · exact fun h => absurd (Finset.mem_range.2 (pow_pos hp.out.pos n)) h
theorem variable_power_dvd_witt_expression [NoZeroDivisors T] [CharZero T] {b : ℕ → T} {n : ℕ} (analytic_polynomial_condition_of_special_linear : b 0 = 1)
    (hb : polynomial_pair_condition_1 (p ^ n) (mat_100 b (p ^ n)) (truncated_polynomial p (fun _ => 1) n)) (ξ η : WittVector p T) :
    X ^ p ^ n ∣ witt_coordinate_expression (fun i => C (b i)) n (WittVector.map C (ξ + η)) X -
      witt_coordinate_expression (fun i => C (b i)) n (WittVector.map C ξ) X *
        witt_coordinate_expression (fun i => C (b i)) n (WittVector.map C η) X := by
  refine (witt_ghost_truncation_identity hb (ξ + η)).plane_interpolation_bound (((witt_ghost_truncation_identity hb ξ).mul
    (witt_ghost_truncation_identity hb η)).congr ?_) ?_ (truncated_polynomial_constant_coeff_zero hp.out.ne_zero _ _)
  · simp only [truncated_polynomial, map_add, add_mul, Finset.sum_add_distrib, sub_self, dvd_zero]
  · rw [mul_coeff_zero, witt_expression_constant_coeff analytic_polynomial_condition_of_special_linear, witt_expression_constant_coeff analytic_polynomial_condition_of_special_linear, witt_expression_constant_coeff analytic_polynomial_condition_of_special_linear,
      mul_one]
theorem witt_expression_addition_law {b : ℕ → ℤ_[p]} {n : ℕ} (analytic_polynomial_condition_of_special_linear : b 0 = 1)
    (hb : polynomial_pair_condition_1 (p ^ n) (mat_100 b (p ^ n)) (truncated_polynomial p (fun _ => 1) n)) {S : Type*} [CommRing S]
    (f : ℤ_[p] →+* S)
    {ν : S} (hν : ν ^ p ^ n = 0) (ξ η : WittVector p S) :
    witt_coordinate_expression (fun i => f (b i)) n (ξ + η) ν =
      witt_coordinate_expression (fun i => f (b i)) n ξ ν * witt_coordinate_expression (fun i => f (b i)) n η ν := by
  let φ : MvPolynomial (Bool × ℕ) ℤ_[p] →+* S :=
    MvPolynomial.eval₂Hom f fun i => if i.1 then η.coeff i.2 else ξ.coeff i.2
  let W (c : Bool) : WittVector p (MvPolynomial (Bool × ℕ) ℤ_[p]) :=
    WittVector.mk p fun k => MvPolynomial.X (c, k)
  have hW : WittVector.map φ (W false) = ξ ∧ WittVector.map φ (W true) = η :=
    ⟨WittVector.ext fun k => by simp [φ, W], WittVector.ext fun k => by simp [φ, W]⟩
  have key (V : WittVector p _) : eval₂RingHom φ ν (witt_coordinate_expression (fun i => C (MvPolynomial.C (b i))) n
      (WittVector.map C V) X) = witt_coordinate_expression (fun i => f (b i)) n (WittVector.map φ V) ν := by
    rw [map_witt_coordinate_expression]
    rw [show WittVector.map (eval₂RingHom φ ν) (WittVector.map C V) = WittVector.map φ V from
      WittVector.ext fun k => by simp]
    simp [φ]
  have hb' := hb.map (MvPolynomial.C (σ := Bool × ℕ))
  rw [map_series_truncation, map_truncated_polynomial] at hb'
  simp only [map_one] at hb'
  obtain ⟨D, hD⟩ := variable_power_dvd_witt_expression (by simp [analytic_polynomial_condition_of_special_linear]) hb' (W false) (W true)
  have h := congrArg (eval₂RingHom φ ν) hD
  rw [map_sub, map_mul, key, key, key, map_mul, map_pow, coe_eval₂RingHom, eval₂_X, hν,
    zero_mul, map_add, hW.1, hW.2, sub_eq_zero] at h
  exact h
end Ari_102.Pri_101.PolynomialElimination_2.PolynomialIdeals
