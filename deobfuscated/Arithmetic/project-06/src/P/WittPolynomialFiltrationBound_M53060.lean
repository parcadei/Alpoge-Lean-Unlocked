import P.PolynomialWittLift_M40554
import P.HermitianPairingEqTwiceNormSq_M04901

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.DifferentialHypotheses.MultivariateElimination
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

namespace SubspaceDegree
open Ari_102.Pri_101.PolynomialElimination_2.number_field_polynomial_property

variable {p : ℕ} [Fact p.Prime] {S k : Type} [CommRing S] [CommRing k] {Φ : MultivariatePolynomial_2.Mri_100 S} {m : ℕ} {σ : Type}

theorem witt_polynomial_filtration_bound (hm : Monotone Φ.F) {f : k →+* S} (hf : ∀ c, f c ∈ Φ.F 0) {u : σ → WittVector p S} {γ : ℤ}
    (hγ : 0 ≤ γ) (hu : ∀ i, MultivariatePolynomial_2.witt_coefficient_condition Φ γ m (u i)) {P : MvPolynomial σ (WittVector p k)} {e₀ : ℕ}
    (hP : P.totalDegree ≤ e₀) : MultivariatePolynomial_2.witt_coefficient_condition Φ (e₀ * γ) m (eval₂ (WittVector.map f) u P) := by
  rw [eval₂_eq]
  refine MultivariatePolynomial_2.witt_coefficient_condition.pol_100 fun a ha => ?_
  have height_bound_prod : ∀ s : Finset σ, MultivariatePolynomial_2.witt_coefficient_condition Φ (((∑ i ∈ s, a i : ℕ) : ℤ) * γ) m (∏ i ∈ s, u i ^ a i) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using MultivariatePolynomial_2.witt_coefficient_condition.tendsto_of_flat_valuation_transfer
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      exact (((hu i).pow (a i)).mul ih).ideal_morphism_transport (by push_cast; ring)
  have hc : MultivariatePolynomial_2.witt_coefficient_condition Φ 0 m (WittVector.map f (P.coeff a)) := fun j _ => by
    rw [WittVector.map_coeff, zero_mul]
    exact hf _
  refine (hc.mul (height_bound_prod a.support)).mono hm ?_
  rw [zero_add]
  have h : ∑ i ∈ a.support, a i ≤ e₀ := (le_totalDegree ha).trans hP
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hγ

omit [Fact p.Prime] in
theorem weight_cast_int {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (n : ℕ) (T : Finset ι) (a : Mat_100 dep) :
    Finsupp.weight (fun v => (weighted_monomial_index p n T v : ℤ)) a = (Finsupp.weight (weighted_monomial_index p n T) a : ℕ) := by
  simp [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]

end SubspaceDegree

open SubspaceDegree number_field_polynomial_property in
theorem witt_polynomial_relation_condition : witt_lift_polynomial_relation_condition := by
  intro p _ K _ _ ι _ _ dep d n e₀ Ξ N R hn h_loc_23822 hR
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hm : Monotone (witt_coefficient_filtration p (fun _ : Fin d => n) K n Finset.univ).F := MultivariatePolynomial_2.monotone_weight_filtration _
  have h : ev K dep (polynomial_witt_lift p n K dep Ξ) R ∈
      (witt_coefficient_filtration p (fun _ : Fin d => n) K n Finset.univ).F ⌊e₀ * N * (p : ℝ) ^ n / p⌋ := by
    refine witt_eval_mem_filtration _ hm (fun c => MultivariatePolynomial_2.constant_mem_weight_zero_2 _ c) (g := fun l => e₀ * 1 * (p : ℤ) ^ (n - dep l))
      (fun l j _ => ?_) fun a ha => ?_
    · refine frobenius_coeff_mem_filtration (fun l => n - dep l)
        (fun l => eval₂ (WittVector.map C) (exists_universal_support_polynomial p (fun _ : Fin d => n) K) (Ξ l)) l
        (witt_polynomial_filtration_bound hm (fun c => MultivariatePolynomial_2.constant_mem_weight_zero_2 _ c) zero_le_one (fun i => ?_) (h_loc_23822 l)) (le_refl j)
      simpa using witt_coeff_universal_support (p := p) (K := K) (dep := fun _ : Fin d => n) (n := n) Finset.univ i j
    · rw [Int.le_floor, le_div_iff₀ hp]
      simp only [mul_one, mul_assoc]
      rw [← Finset.mul_sum, Int.cast_mul, mul_assoc, sum_coordinate_weights_eq_weight hn, Int.cast_natCast]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mem_iff_support_weight_le.1 hR a ha) (by positivity))
        (Nat.cast_nonneg _)
  refine mem_iff_support_weight_le.2 fun a ha => ?_
  have h1 := MultivariatePolynomial_2.mem_weight_filtration_iff_1.1 h a ha
  rw [weight_cast_int, Int.le_floor, le_div_iff₀ hp, Int.cast_natCast, scaled_exponent_weight_eq] at h1
  exact le_of_mul_le_mul_right h1 (by positivity)

end w_arith.AllDegreesForm_1.DifferentialHypotheses.MultivariateElimination
