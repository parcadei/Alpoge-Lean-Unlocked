import P.MemWeightFiltrationMono_M23824
import P.ExistsUniformTraceBound_M44118
import P.TruncateEqIffCoeffEq_M14500
import Q.ArithmeticAction_M54411

open scoped BigOperators
noncomputable section

namespace ExplicitBounds_1.PolynomialDegreeBounds_1

open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

section Grading

variable (p : ℕ) (K : Type) [Field K]

private def relation_term_int_weight {ι : Type} (dep : ι → ℕ) (v : RelationTerm dep) : ℤ := (p : ℤ) ^ v.1.2

private def depth_filtration {ι : Type} (dep : ι → ℕ) : MultivariatePolynomial_2.Mri_100 (Pol_101 K dep) where
  F γ := (weightedHomogeneousSubmodule K (relation_term_int_weight p dep) γ).toAddSubgroup
  one := isWeightedHomogeneous_one K _
  mul ha hb := IsWeightedHomogeneous.mul ha hb

private theorem finsupp_weight_eq_multiindex_weight {ι : Type} {dep : ι → ℕ} (a : Mat_100 dep) :
    Finsupp.weight (relation_term_int_weight p dep) a = (relation_term_weight_2 p a : ℤ) := by
  simp [relation_term_weight_2, Finsupp.weight_apply, Finsupp.sum, relation_term_int_weight]

private theorem witt_condition_of_prime_power_weights {ι : Type} (dep : ι → ℕ) (l : ι) (m : ℕ) :
    MultivariatePolynomial_2.witt_coefficient_condition (depth_filtration p K dep) 1 m (exists_universal_support_polynomial p dep K l) := fun j _ => by
  by_cases h : j < dep l
  · rw [MultivariatePolynomialTheory.coeff_universal_polynomial_of_lt h, one_mul]
    exact isWeightedHomogeneous_X K _ _
  · have h0 : (exists_universal_support_polynomial p dep K l).coeff j = 0 := by simp [exists_universal_support_polynomial, WittVector.coeff_mk, h]
    rw [h0]; exact zero_mem _

end Grading

section local_section_analytic_derivative_condition

variable {S : Type} [CommRing S]

private theorem pow_mem_filtration (Φ : MultivariatePolynomial_2.Mri_100 S) {x : S} {γ : ℤ} (hx : x ∈ Φ.F γ) (e : ℕ) :
    x ^ e ∈ Φ.F (e * γ) := by
  induction e with
  | zero => simpa using Φ.one
  | succ e ih => simpa [pow_succ, add_mul] using Φ.mul ih hx

private theorem prod_pow_mem_filtration_1 (Φ : MultivariatePolynomial_2.Mri_100 S) {σ : Type*} (s : Finset σ) (f : σ → S)
    (e : σ → ℕ) (γ : σ → ℤ) (h : ∀ i ∈ s, f i ∈ Φ.F (γ i)) :
    ∏ i ∈ s, f i ^ e i ∈ Φ.F (∑ i ∈ s, (e i : ℤ) * γ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact Φ.mul (pow_mem_filtration Φ (h i (Finset.mem_insert_self _ _)) _)
      (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

end local_section_analytic_derivative_condition

section filtration_extension_condition

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K]

omit [Fact p.Prime] in
private theorem eval_monomial_mem_weight_filtration {κ : Type} {dep : κ → ℕ} {S : Type} [CommRing S] [Algebra K S]
    (Φ : MultivariatePolynomial_2.Mri_100 S) {γ : ℤ} (z : WittCoordinateLift p κ S) (hz : ∀ l j, (z l).coeff j ∈ Φ.F (γ * (p : ℤ) ^ j))
    (a : Mat_100 dep) : ev K dep z (monomial a 1) ∈ Φ.F (γ * relation_term_weight_2 p a) := by
  have e : γ * (relation_term_weight_2 p a : ℤ) = ∑ v ∈ a.support, (a v : ℤ) * (γ * (p : ℤ) ^ v.1.2) := by
    simp only [relation_term_weight_2, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.mul_sum,
      smul_eq_mul, Nat.cast_mul, Nat.cast_pow]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e]
  change aeval (fun v : RelationTerm dep => (z v.1.1).coeff v.1.2) (monomial a 1) ∈ _
  rw [aeval_monomial, map_one, one_mul]
  exact prod_pow_mem_filtration_1 Φ a.support _ a _ fun v _ => hz _ _

private theorem eval_teichmuller_smul_monomial {ι : Type} {dep : ι → ℕ} {S : Type} [CommRing S]
    [Algebra K S] (c : S) (y : WittCoordinateLift p ι S) (a : Mat_100 dep) :
    ev K dep (fun l => WittVector.teichmuller p c * y l) (monomial a 1) =
      c ^ relation_term_weight_2 p a * ev K dep y (monomial a 1) := by
  simp only [ev, aeval_monomial, map_one, one_mul, MultivariatePolynomial_2.teichmuller_mul_coeff_2, mul_pow, Finsupp.prod,
    Finset.prod_mul_distrib]
  congr 1
  rw [relation_term_weight_2, Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun v _ => by rw [← pow_mul, smul_eq_mul, mul_comm]

variable {n : ℕ}

private theorem mem_scaled_weighted_subspace {ι : Type} {P : IntegralPolynomialModel.polynomial_coordinate_index K n ι} {W : ℕ}
    (hP : P ∈ (depth_filtration p K fun _ : ι => n).F (W : ℤ)) :
    P ∈ weighted_polynomial_subspace p _ K 1 ((W : ℝ) * ((p : ℝ) / (p : ℝ) ^ n)) := by
  change P ∈ restrictSupport K _
  rw [mem_restrictSupport_iff]
  intro a ha
  have hw : Finsupp.weight (relation_term_int_weight p _) a = (W : ℤ) := hP (mem_support_iff.1 ha)
  rw [finsupp_weight_eq_multiindex_weight] at hw
  change finrank_adjoin_le_card_of_galois_labels p 1 a = _
  rw [weight_at_one, show relation_term_weight_2 p a = W by exact_mod_cast hw]

end filtration_extension_condition

section Clear

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)

omit [CharP K p] in
private theorem mem_depth_filtration {ζ : Type} (k : ℕ) (R : IntegralPolynomialModel.polynomial_coordinate_index K n
    ζ) (hn : 0 < n)
    (hR : R ∈ weight_filtration_1 p _ K 1 k) : extend_polynomial_index p K n k R ∈
      (depth_filtration p K fun _ : Option ζ => n).F ((n * (p ^ (n - 1) * k) : ℕ) : ℤ) := by
  have hR' : ∀ a ∈ R.support, finrank_adjoin_le_card_of_galois_labels p 1 a ≤ k := fun a ha =>
    (mem_restrictSupport_iff K).1 (show R ∈ restrictSupport K {a | finrank_adjoin_le_card_of_galois_labels p 1 a ≤ (k : ℝ)} from hR) ha
  set Φ := depth_filtration p K fun _ : Option ζ => n
  set u := exists_universal_support_polynomial p (fun _ : Option ζ => n) K
  have hz : ∀ (w : ζ) (j : ℕ), (u (some w) * witt_component_operator n (u none)).coeff j ∈
      Φ.F ((n : ℤ) * (p : ℤ) ^ j) := fun w j => by
    simpa using ((witt_condition_of_prime_power_weights p K _ (some w) j).mul (witt_condition_scaled_sum n (witt_condition_of_prime_power_weights p K _ none j))) j
      le_rfl
  have h0 : (u none).coeff 0 ∈ Φ.F 1 := by simpa using witt_condition_of_prime_power_weights p K _ none 0 0 le_rfl
  refine AddSubgroup.sum_mem _ fun a ha => Submodule.smul_mem (weightedHomogeneousSubmodule K _ _)
    _ ?_
  have hL := multi_index_weight_le_1 hn (hR' a ha)
  have h := Φ.mul (pow_mem_filtration Φ h0 (n * (p ^ (n - 1) * k - relation_term_weight_2 p a)))
    (eval_monomial_mem_weight_filtration p K Φ (fun w => u (some w) * witt_component_operator n (u none)) hz a)
  have e : ((n * (p ^ (n - 1) * k - relation_term_weight_2 p a) : ℕ) : ℤ) * 1 + n * (relation_term_weight_2 p a : ℤ) =
      ((n * (p ^ (n - 1) * k) : ℕ) : ℤ) := by
    rw [mul_one, ← Nat.cast_mul, ← Nat.cast_add, ← Nat.mul_add, Nat.sub_add_cancel hL]
  rwa [e] at h

omit [CharP K p] in
private theorem witt_evaluation_congruence {ζ : Type} (k : ℕ) (R : IntegralPolynomialModel.polynomial_coordinate_index K n ζ) (hn : 0 <
    n)
    (hR : R ∈ weight_filtration_1 p _ K 1 k) (S : Type) [CommRing S] [CharP S p] [Algebra K S]
    (x : WittCoordinateLift p (Option ζ) S) (y : WittCoordinateLift p ζ S) (hxy : ∀ w, x (some w) = x none * y w) :
    ev K _ x (extend_polynomial_index p K n k R) =
      ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R := by
  have hR' : ∀ a ∈ R.support, finrank_adjoin_le_card_of_galois_labels p 1 a ≤ k := fun a ha =>
    (mem_restrictSupport_iff K).1 (show R ∈ restrictSupport K {a | finrank_adjoin_le_card_of_galois_labels p 1 a ≤ (k : ℝ)} from hR) ha
  let φ : IntegralPolynomialModel.polynomial_coordinate_index K n (Option ζ) →+* S := ev K (fun _ : Option ζ => n) x
  have hu : ∀ l, WittVector.truncate n (WittVector.map φ (exists_universal_support_polynomial p (fun _ : Option ζ => n) K l)) =
      WittVector.truncate n (x l) :=
    fun l => truncate_eval_universal_witt (K := K) (dep := fun _ : Option ζ => n) x l
  have has_matrix_derivative_at_ratio : ev K _ x ((exists_universal_support_polynomial p (fun _ : Option ζ => n) K none).coeff 0) = (x none).coeff 0 := by
    simpa [φ] using MultivariatePolynomialTheory.truncate_eq_iff_coeff_eq.1 (hu none) 0 hn
  have hz : ∀ w, WittVector.truncate n (WittCoordinateLift.map φ
      (fun w => exists_universal_support_polynomial p (fun _ : Option ζ => n) K (some w) *
        witt_component_operator n (exists_universal_support_polynomial p (fun _ : Option ζ => n) K none)) w) =
        WittVector.truncate n (WittVector.teichmuller p ((x none).coeff 0 ^ n) * y w) := by
    intro w
    change WittVector.truncate n (WittVector.map _ (_ * _)) = _
    rw [map_mul, witt_map_commutes_with_transform, map_mul, hu, truncate_eq_of_data_agree hn n (hu none),
      ← map_mul, hxy, show x none * y w * witt_component_operator n (x none) =
        y w * (x none * witt_component_operator n (x none)) by ring, map_mul,
      truncate_mul_eq_teichmuller_pow, ← map_mul, ← map_pow, mul_comm]
  rw [extend_polynomial_index, map_sum]
  conv_rhs => rw [R.as_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have e : n * (p ^ (n - 1) * k - relation_term_weight_2 p a) + n * relation_term_weight_2 p a =
      p ^ (n - 1) * (n * k) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (multi_index_weight_le_1 hn (hR' a ha))]; ring
  rw [map_smul, map_mul, map_pow, has_matrix_derivative_at_ratio, map_coordinate_eval, ev_eq_of_truncate_eq hz, eval_teichmuller_smul_monomial, ← pow_mul,
    ← mul_assoc, ← pow_add, e, pow_mul, show monomial a (R.coeff a) =
      R.coeff a • monomial a (1 : K) by rw [smul_monomial, smul_eq_mul, mul_one], map_smul,
    mul_smul_comm]

private theorem weighted_polynomial_lift_ne_zero {ζ : Type} (k : ℕ) (R : IntegralPolynomialModel.polynomial_coordinate_index K n ζ) (hn :
    0 < n)
    (hR : R ∈ weight_filtration_1 p _ K 1 k) (h0 : R ≠ 0) : extend_polynomial_index p K n k R ≠ 0 := by
  intro hc
  set F := FractionRing (IntegralPolynomialModel.polynomial_coordinate_index K n ζ)
  let : Algebra K F := ((algebraMap (IntegralPolynomialModel.polynomial_coordinate_index K n ζ) F).comp (algebraMap K
      (IntegralPolynomialModel.polynomial_coordinate_index K n ζ))).toAlgebra
  have : CharP F p := charP_of_injective_algebraMap (algebraMap K F).injective p
  let φ : IntegralPolynomialModel.polynomial_coordinate_index K n ζ →ₐ[K] F := { algebraMap (IntegralPolynomialModel.polynomial_coordinate_index K n ζ) F with
      commutes' := fun _ => rfl }
  have h := witt_evaluation_congruence p K n k R hn hR F
    (fun o => o.elim 1 (WittCoordinateLift.map (φ : IntegralPolynomialModel.polynomial_coordinate_index K n ζ →+* F) (exists_universal_support_polynomial p _ K)))
    (WittCoordinateLift.map (φ : IntegralPolynomialModel.polynomial_coordinate_index K n ζ →+* F) (exists_universal_support_polynomial p _ K)) fun w => (one_mul _).symm
  rw [hc, map_zero, ← map_coordinate_eval, eval_elimination_coordinate] at h
  simp only [Option.elim, WittVector.one_coeff_zero, one_pow, one_mul] at h
  exact h0 (IsFractionRing.injective (IntegralPolynomialModel.polynomial_coordinate_index K n ζ) F
      (by rw [map_zero]; exact h.symm))

end Clear

theorem clear (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) :
    IntegralPolynomialModel.pow_mul_specialization_lift p K n := by
  intro ζ _ k R hn hR
  refine ⟨extend_polynomial_index p K n k R, ?_, weighted_polynomial_lift_ne_zero p K n k R hn hR, ?_⟩
  · have h := mem_scaled_weighted_subspace p K (mem_depth_filtration p K n k R hn hR)
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    convert h using 2
    push_cast
    field_simp
    ring
  · intro S _ _ x y _ hxy
    have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
    exact witt_evaluation_congruence p K n k R hn hR S x y hxy

end ExplicitBounds_1.PolynomialDegreeBounds_1
