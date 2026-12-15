module
public import P.PullbackLinearOperator_M34589
public import P.ExistsUniformTraceBound_M44118
public import P.TruncateEqIffCoeffEq_M14500
public import Q.ArithmeticAction_M54411

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.exists_symplectic_action_with_shift.cartier_image_condition

section Inverse
variable {p : ℕ} [Fact p.Prime]

theorem mul_alternating_sum_eq_sub_pow {A : Type*} [CommRing A] (t y : A) (n : ℕ) :
    (t + y) * ∑ i ∈ Finset.range n, (-1) ^ i * t ^ (n - 1 - i) * y ^ i = t ^ n - (-y) ^ n := by
  have h := geom_sum₂_mul (-y) t n
  have e : ∑ i ∈ Finset.range n, (-1) ^ i * t ^ (n - 1 - i) * y ^ i =
      ∑ i ∈ Finset.range n, (-y) ^ i * t ^ (n - 1 - i) :=
    Finset.sum_congr rfl fun i _ => by rw [neg_pow]; ring
  rw [e]
  linear_combination (-1 : A) * h

theorem witt_shift_eq_sub_pow {S : Type} [CommRing S] (n : ℕ) (D : WittVector p S) :
    D * witt_vector_shift n D = WittVector.teichmuller p (D.coeff 0) ^ n -
      (-(D - WittVector.teichmuller p (D.coeff 0))) ^ n := by
  have h := mul_alternating_sum_eq_sub_pow (WittVector.teichmuller p (D.coeff 0))
    (D - WittVector.teichmuller p (D.coeff 0)) n
  have e : WittVector.teichmuller p (D.coeff 0) + (D - WittVector.teichmuller p (D.coeff 0)) = D := by abel
  rw [e] at h
  exact h

theorem witt_remainder_pow_coeff_zero {S : Type} [CommRing S] [CharP S p] (n : ℕ) (D : WittVector p S) {j : ℕ}
    (hj : j < n) : ((-(D - WittVector.teichmuller p (D.coeff 0))) ^ n).coeff j = 0 := by
  have h1 : MultivariatePolynomial_2.MultivariateRelations_1.Z 1 (-(D - WittVector.teichmuller p (D.coeff 0))) := by
    intro i hi
    obtain rfl : i = 0 := by omega
    show WittVector.constantCoeff (-(D - WittVector.teichmuller p (D.coeff 0))) = 0
    rw [map_neg, map_sub]
    show -(D.coeff 0 - (WittVector.teichmuller p (D.coeff 0)).coeff 0) = 0
    rw [WittVector.teichmuller_coeff_zero, sub_self, neg_zero]
  have ten_101 : ∀ m : ℕ, MultivariatePolynomial_2.MultivariateRelations_1.Z m ((-(D - WittVector.teichmuller p (D.coeff 0))) ^ m) := by
    intro m
    induction m with
    | zero => intro i hi; omega
    | succ m ih => rw [pow_succ]; exact MultivariatePolynomial_2.MultivariateRelations_1.Z.mul ih h1
  exact ten_101 n j hj

theorem truncate_witt_shift_eq_teichmuller_pow {S : Type} [CommRing S] [CharP S p] (n : ℕ) (D : WittVector p S) :
    WittVector.truncate n (D * witt_vector_shift n D) =
      WittVector.truncate n (WittVector.teichmuller p (D.coeff 0) ^ n) := by
  have hz : WittVector.truncate n ((-(D - WittVector.teichmuller p (D.coeff 0))) ^ n) =
      WittVector.truncate n (0 : WittVector p S) :=
    MultivariatePolynomialTheory.truncate_eq_iff_coeff_eq.2 fun j hj => by
      rw [WittVector.zero_coeff]; exact witt_remainder_pow_coeff_zero n D hj
  rw [witt_shift_eq_sub_pow, map_sub, hz, map_zero, sub_zero]

theorem map_witt_shift {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (n : ℕ) (D : WittVector p S) :
    WittVector.map f (witt_vector_shift n D) = witt_vector_shift n (WittVector.map f D) := by
  simp only [witt_vector_shift, map_sum, map_mul, map_pow, map_sub, map_neg, map_one, WittVector.map_teichmuller,
    WittVector.map_coeff]

theorem truncate_witt_shift_eq {S : Type} [CommRing S] {m : ℕ} (hm : 0 < m) (n : ℕ) {D D' : WittVector p S}
    (h : WittVector.truncate m D = WittVector.truncate m D') :
    WittVector.truncate m (witt_vector_shift n D) = WittVector.truncate m (witt_vector_shift n D') := by
  have h0 : D.coeff 0 = D'.coeff 0 := MultivariatePolynomialTheory.truncate_eq_iff_coeff_eq.1 h 0 hm
  simp only [witt_vector_shift, map_sum, map_mul, map_pow, map_sub, map_neg, map_one, h, h0]

theorem witt_coeff_condition_shift {S : Type} [CommRing S] {Φ : MultivariatePolynomial_2.Mri_100 S} {m : ℕ} (n : ℕ) {D : WittVector p S}
    (hD : MultivariatePolynomial_2.witt_coefficient_condition Φ 1 m D) : MultivariatePolynomial_2.witt_coefficient_condition Φ ((n : ℤ) - 1) m (witt_vector_shift n D) := by
  have h0 : D.coeff 0 ∈ Φ.F 1 := by simpa using hD 0 (Nat.zero_le _)
  have ht : MultivariatePolynomial_2.witt_coefficient_condition Φ 1 m (WittVector.teichmuller p (D.coeff 0)) := MultivariatePolynomial_2.witt_coefficient_condition.witt_weight_bound_teichmuller h0
  have hs : MultivariatePolynomial_2.witt_coefficient_condition Φ 1 m (D - WittVector.teichmuller p (D.coeff 0)) := by
    rw [sub_eq_add_neg]; exact hD.add ht.exi_106
  have hneg : MultivariatePolynomial_2.witt_coefficient_condition Φ 0 m (-1 : WittVector p S) := (MultivariatePolynomial_2.witt_coefficient_condition.tendsto_of_flat_valuation_transfer (Φ := Φ) (m := m)).exi_106
  refine MultivariatePolynomial_2.witt_coefficient_condition.pol_100 fun i hi => ?_
  have hi' : i < n := Finset.mem_range.1 hi
  exact (((hneg.pow i).mul (ht.pow (n - 1 - i))).mul (hs.pow i)).ideal_morphism_transport (by omega)

end Inverse

section Grading
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K]

def multiplicity_weight {ι : Type} (dep : ι → ℕ) (v : RelationTerm dep) : ℤ := (p : ℤ) ^ v.1.2

def depth_filtration {ι : Type} (dep : ι → ℕ) : MultivariatePolynomial_2.Mri_100 (Pol_101 K dep) where
  F γ := (weightedHomogeneousSubmodule K (multiplicity_weight p dep) γ).toAddSubgroup
  one := show IsWeightedHomogeneous (multiplicity_weight p dep) (1 : Pol_101 K dep) 0 from isWeightedHomogeneous_one K _
  mul := fun {_ _ _ _} ha hb => show IsWeightedHomogeneous _ _ _ from IsWeightedHomogeneous.mul ha hb

theorem mem_depth_iff_weighted_homogeneous {ι : Type} (dep : ι → ℕ) {P : Pol_101 K dep} {γ : ℤ} :
    P ∈ (depth_filtration p K dep).F γ ↔ IsWeightedHomogeneous (multiplicity_weight p dep) P γ := Iff.rfl

theorem depth_filtration_smul_mem {ι : Type} (dep : ι → ℕ) {γ : ℤ} (c : K) {P : Pol_101 K dep}
    (h : P ∈ (depth_filtration p K dep).F γ) : c • P ∈ (depth_filtration p K dep).F γ :=
  Submodule.smul_mem (weightedHomogeneousSubmodule K (multiplicity_weight p dep) γ) c h

theorem multiplicity_weight_eq_multi_index_weight {ι : Type} {dep : ι → ℕ} (a : Mat_100 dep) :
    Finsupp.weight (multiplicity_weight p dep) a = (relation_term_weight_2 p a : ℤ) := by
  rw [relation_term_weight_2, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [multiplicity_weight]

theorem witt_condition_of_prime_power_weights {ι : Type} (dep : ι → ℕ) (l : ι) (m : ℕ) :
    MultivariatePolynomial_2.witt_coefficient_condition (depth_filtration p K dep) 1 m (exists_universal_support_polynomial p dep K l) := fun j _ => by
  by_cases h : j < dep l
  · rw [MultivariatePolynomialTheory.coeff_universal_polynomial_of_lt h, one_mul]
    exact (mem_depth_iff_weighted_homogeneous p K dep).2 (isWeightedHomogeneous_X K _ _)
  · have h0 : (exists_universal_support_polynomial p dep K l).coeff j = 0 := by simp [exists_universal_support_polynomial, WittVector.coeff_mk, h]
    rw [h0]; exact zero_mem _

end Grading

section local_section_analytic_derivative_condition
variable {S : Type} [CommRing S]

theorem pow_mem_complexity (Φ : MultivariatePolynomial_2.Mri_100 S) {x : S} {γ : ℤ} (hx : x ∈ Φ.F γ) (e : ℕ) : x ^ e ∈ Φ.F (e * γ) := by
  induction e with
  | zero => simpa using Φ.one
  | succ e ih =>
    rw [pow_succ]
    have h := Φ.mul ih hx
    rwa [show (e : ℤ) * γ + γ = ((e + 1 : ℕ) : ℤ) * γ by push_cast; ring] at h

theorem prod_pow_mem_filtration (Φ : MultivariatePolynomial_2.Mri_100 S) {σ : Type*} (s : Finset σ) (f : σ → S) (e : σ → ℕ) (γ : σ → ℤ)
    (h : ∀ i ∈ s, f i ∈ Φ.F (γ i)) : ∏ i ∈ s, f i ^ e i ∈ Φ.F (∑ i ∈ s, (e i : ℤ) * γ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact Φ.mul (pow_mem_complexity Φ (h i (Finset.mem_insert_self _ _)) _)
      (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

end local_section_analytic_derivative_condition

section filtration_extension_condition
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K]

theorem eval_monomial_mem_weight_filtration {κ : Type} {dep : κ → ℕ} {S : Type} [CommRing S] [Algebra K S] (Φ : MultivariatePolynomial_2.Mri_100 S) {γ : ℤ}
    (z : WittCoordinateLift p κ S) (hz : ∀ l j, (z l).coeff j ∈ Φ.F (γ * (p : ℤ) ^ j)) (a : Mat_100 dep) :
    ev K dep z (monomial a 1) ∈ Φ.F (γ * relation_term_weight_2 p a) := by
  have height_bound_prod := prod_pow_mem_filtration Φ a.support (fun v : RelationTerm dep => (z v.1.1).coeff v.1.2) a
    (fun v => γ * (p : ℤ) ^ v.1.2) (fun v _ => hz _ _)
  have e : γ * (relation_term_weight_2 p a : ℤ) = ∑ v ∈ a.support, (a v : ℤ) * (γ * (p : ℤ) ^ v.1.2) := by
    rw [relation_term_weight_2, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [smul_eq_mul, Nat.cast_mul, Nat.cast_pow]; ring
  rw [e]
  show aeval (fun v : RelationTerm dep => (z v.1.1).coeff v.1.2) (monomial a 1) ∈ _
  rw [aeval_monomial, map_one, one_mul]
  exact height_bound_prod

theorem eval_teichmuller_smul_monomial {ι : Type} {dep : ι → ℕ} {S : Type} [CommRing S] [Algebra K S] (c : S)
    (y : WittCoordinateLift p ι S) (a : Mat_100 dep) :
    ev K dep (fun l => WittVector.teichmuller p c * y l) (monomial a 1) =
      c ^ relation_term_weight_2 p a * ev K dep y (monomial a 1) := by
  simp only [ev, aeval_monomial, map_one, one_mul, MultivariatePolynomial_2.teichmuller_mul_coeff_2, mul_pow, Finsupp.prod,
    Finset.prod_mul_distrib]
  congr 1
  rw [relation_term_weight_2, Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [← pow_mul, smul_eq_mul, mul_comm]

variable {n : ℕ}

theorem weight_eq_head_add_sum {ι : Type} (a : Mat_100 fun _ : ι => n) :
    finrank_adjoin_le_card_of_galois_labels p 1 a = (relation_term_weight_2 p a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by
  rw [finrank_adjoin_le_card_of_galois_labels, relation_term_weight_2, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [exists_monic_division_degree_bound, Pi.one_apply, one_mul, nsmul_eq_mul, smul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  ring

theorem multi_index_weight_le_pow_mul {ι : Type} (hn : 0 < n) {a : Mat_100 fun _ : ι => n} {k : ℕ} (h : finrank_adjoin_le_card_of_galois_labels p 1 a ≤ k) :
    relation_term_weight_2 p a ≤ p ^ (n - 1) * k := by
  rw [weight_eq_head_add_sum] at h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp0 : (p : ℝ) ≠ 0 := hp.ne'
  simp only [Nat.add_sub_cancel]
  have e : (relation_term_weight_2 p a : ℝ) * ((p : ℝ) / (p : ℝ) ^ (m + 1)) = (relation_term_weight_2 p a : ℝ) / (p : ℝ) ^ m := by
    rw [pow_succ]; field_simp
  rw [e, div_le_iff₀ (by positivity)] at h
  exact_mod_cast (by linarith : (relation_term_weight_2 p a : ℝ) ≤ (p : ℝ) ^ m * k)

theorem mem_weighted_subspace_of_depth {ι : Type} {P : AnalyticCoordinateData K n ι} {W : ℕ}
    (hP : P ∈ (depth_filtration p K (fun _ : ι => n)).F (W : ℤ)) :
    P ∈ weighted_polynomial_subspace p _ K 1 ((W : ℝ) * ((p : ℝ) / (p : ℝ) ^ n)) := by
  show P ∈ restrictSupport K {a | finrank_adjoin_le_card_of_galois_labels p 1 a = _}
  rw [mem_restrictSupport_iff]
  intro a ha
  have hw : Finsupp.weight (multiplicity_weight p _) a = (W : ℤ) := (mem_depth_iff_weighted_homogeneous p K _).1 hP (mem_support_iff.1 ha)
  rw [multiplicity_weight_eq_multi_index_weight] at hw
  have hW : relation_term_weight_2 p a = W := by exact_mod_cast hw
  show finrank_adjoin_le_card_of_galois_labels p 1 a = _
  rw [weight_eq_head_add_sum, hW]

theorem cancel_prime_power_weight (hn : 0 < n) (k : ℕ) :
    ((n * (p ^ (n - 1) * k) : ℕ) : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) = ((n * k : ℕ) : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [Nat.add_sub_cancel]
  push_cast
  field_simp
  ring

end filtration_extension_condition

section Clear
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)

theorem lift_mem_depth_filtration {ζ : Type} (k : ℕ) (R : AnalyticCoordinateData K n ζ) (hn : 0 < n) (hR : R ∈ weight_filtration_1 p _ K 1 k) :
    extend_analytic_coordinates p K n k R ∈ (depth_filtration p K (fun _ : Option ζ => n)).F ((n * (p ^ (n - 1) * k) : ℕ) : ℤ) := by
  have hR' : R ∈ restrictSupport K {a | finrank_adjoin_le_card_of_galois_labels p 1 a ≤ (k : ℝ)} := hR
  rw [mem_restrictSupport_iff] at hR'
  have hz : ∀ (w : ζ) (j : ℕ), (exists_universal_support_polynomial p (fun _ : Option ζ => n) K (some w) *
      witt_vector_shift n (exists_universal_support_polynomial p (fun _ : Option ζ => n) K none)).coeff j ∈
        (depth_filtration p K (fun _ : Option ζ => n)).F ((n : ℤ) * (p : ℤ) ^ j) := by
    intro w j
    have h := ((witt_condition_of_prime_power_weights p K (fun _ : Option ζ => n) (some w) j).mul
      (witt_coeff_condition_shift n (witt_condition_of_prime_power_weights p K (fun _ : Option ζ => n) none j))) j le_rfl
    rwa [show (1 : ℤ) + ((n : ℤ) - 1) = n by ring] at h
  have h0 : (exists_universal_support_polynomial p (fun _ : Option ζ => n) K none).coeff 0 ∈ (depth_filtration p K (fun _ : Option ζ => n)).F 1 := by
    simpa using witt_condition_of_prime_power_weights p K (fun _ : Option ζ => n) none 0 0 le_rfl
  refine AddSubgroup.sum_mem _ fun a ha => depth_filtration_smul_mem p K _ _ ?_
  have hL : relation_term_weight_2 p a ≤ p ^ (n - 1) * k := multi_index_weight_le_pow_mul p hn (hR' ha)
  have hm := eval_monomial_mem_weight_filtration p K (depth_filtration p K (fun _ : Option ζ => n))
    (fun w => exists_universal_support_polynomial p (fun _ : Option ζ => n) K (some w) * witt_vector_shift n (exists_universal_support_polynomial p (fun _ : Option ζ => n) K none)) hz a
  have h := (depth_filtration p K (fun _ : Option ζ => n)).mul (pow_mem_complexity _ h0 (n * (p ^ (n - 1) * k - relation_term_weight_2 p a))) hm
  have e : ((n * (p ^ (n - 1) * k - relation_term_weight_2 p a) : ℕ) : ℤ) * 1 + (n : ℤ) * (relation_term_weight_2 p a : ℤ) =
      ((n * (p ^ (n - 1) * k) : ℕ) : ℤ) := by
    rw [mul_one, ← Nat.cast_mul, ← Nat.cast_add, ← Nat.mul_add, Nat.sub_add_cancel hL]
  rwa [e] at h

theorem witt_lift_scaling {ζ : Type} (k : ℕ) (R : AnalyticCoordinateData K n ζ) (hn : 0 < n) (hR : R ∈ weight_filtration_1 p _ K 1 k)
    (S : Type) [CommRing S] [CharP S p] [Algebra K S] (x : WittCoordinateLift p (Option ζ) S) (y : WittCoordinateLift p ζ S)
    (hxy : ∀ w, x (some w) = x none * y w) :
    ev K _ x (extend_analytic_coordinates p K n k R) = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R := by
  have hR' : R ∈ restrictSupport K {a | finrank_adjoin_le_card_of_galois_labels p 1 a ≤ (k : ℝ)} := hR
  rw [mem_restrictSupport_iff] at hR'
  have hu : ∀ l, WittVector.truncate n (WittVector.map (ev K (fun _ : Option ζ => n) x : AnalyticCoordinateData K n (Option ζ) →+* S)
      (exists_universal_support_polynomial p (fun _ : Option ζ => n) K l)) = WittVector.truncate n (x l) := fun l =>
    truncate_eval_universal_witt (K := K) (dep := fun _ : Option ζ => n) x l
  have has_matrix_derivative_at_ratio : ev K _ x ((exists_universal_support_polynomial p (fun _ : Option ζ => n) K none).coeff 0) = (x none).coeff 0 := by
    have h := MultivariatePolynomialTheory.truncate_eq_iff_coeff_eq.1 (hu none) 0 hn
    simpa only [WittVector.map_coeff, AlgHom.coe_toRingHom, RingHom.coe_coe] using h
  have hz : ∀ w : ζ, WittVector.truncate n (WittCoordinateLift.map (ev K (fun _ : Option ζ => n) x : AnalyticCoordinateData K n (Option ζ) →+* S)
      (fun w => exists_universal_support_polynomial p (fun _ : Option ζ => n) K (some w) * witt_vector_shift n (exists_universal_support_polynomial p (fun _ : Option ζ => n) K none)) w) =
        WittVector.truncate n (WittVector.teichmuller p ((x none).coeff 0 ^ n) * y w) := by
    intro w
    show WittVector.truncate n (WittVector.map _ (_ * _)) = _
    rw [map_mul, map_witt_shift, map_mul, hu, truncate_witt_shift_eq hn n (hu none), ← map_mul, hxy,
      show x none * y w * witt_vector_shift n (x none) = y w * (x none * witt_vector_shift n (x none)) by ring, map_mul,
      truncate_witt_shift_eq_teichmuller_pow, ← map_mul, ← map_pow, mul_comm]
  have hmono : ∀ a : Mat_100 fun _ : ζ => n, ev K _ x (ev K _ (fun w => exists_universal_support_polynomial p (fun _ : Option ζ => n) K (some w) *
      witt_vector_shift n (exists_universal_support_polynomial p (fun _ : Option ζ => n) K none)) (monomial a 1)) =
        (x none).coeff 0 ^ (n * relation_term_weight_2 p a) * ev K _ y (monomial a 1) := by
    intro a
    rw [map_coordinate_eval, ev_eq_of_truncate_eq (z := WittCoordinateLift.map (ev K (fun _ : Option ζ => n) x : AnalyticCoordinateData K n (Option ζ) →+* S) (fun w => exists_universal_support_polynomial p (fun _ : Option ζ => n) K
      (some w) * witt_vector_shift n (exists_universal_support_polynomial p (fun _ : Option ζ => n) K none)))
      (z' := fun w => WittVector.teichmuller p ((x none).coeff 0 ^ n) * y w) hz,
      eval_teichmuller_smul_monomial, ← pow_mul]
  rw [extend_analytic_coordinates, map_sum]
  conv_rhs => rw [R.as_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hL : relation_term_weight_2 p a ≤ p ^ (n - 1) * k := multi_index_weight_le_pow_mul p hn (hR' ha)
  have e : n * (p ^ (n - 1) * k - relation_term_weight_2 p a) + n * relation_term_weight_2 p a = p ^ (n - 1) * (n * k) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hL]; ring
  rw [map_smul, map_mul, map_pow, has_matrix_derivative_at_ratio, hmono a,
    show monomial a (R.coeff a) = R.coeff a • monomial a (1 : K) by rw [smul_monomial, smul_eq_mul, mul_one],
    map_smul, mul_smul_comm, ← mul_assoc, ← pow_add, e, ← pow_mul]

theorem weighted_lift_ne_zero {ζ : Type} (k : ℕ) (R : AnalyticCoordinateData K n ζ) (hn : 0 < n) (hR : R ∈ weight_filtration_1 p _ K 1 k) (h0 : R ≠ 0) :
    extend_analytic_coordinates p K n k R ≠ 0 := by
  intro hc
  letI : Algebra K (FractionRing (AnalyticCoordinateData K n ζ)) :=
    ((algebraMap (AnalyticCoordinateData K n ζ) (FractionRing (AnalyticCoordinateData K n ζ))).comp (algebraMap K (AnalyticCoordinateData K n ζ))).toAlgebra
  haveI : CharP (FractionRing (AnalyticCoordinateData K n ζ)) p :=
    charP_of_injective_algebraMap (algebraMap K (FractionRing (AnalyticCoordinateData K n ζ))).injective p
  let φ : AnalyticCoordinateData K n ζ →ₐ[K] FractionRing (AnalyticCoordinateData K n ζ) :=
    { algebraMap (AnalyticCoordinateData K n ζ) (FractionRing (AnalyticCoordinateData K n ζ)) with commutes' := fun _ => rfl }
  have h := witt_lift_scaling p K n k R hn hR (FractionRing (AnalyticCoordinateData K n ζ))
    (fun o => o.elim 1 (WittCoordinateLift.map (φ : AnalyticCoordinateData K n ζ →+* FractionRing (AnalyticCoordinateData K n ζ)) (exists_universal_support_polynomial p _ K)))
    (WittCoordinateLift.map (φ : AnalyticCoordinateData K n ζ →+* FractionRing (AnalyticCoordinateData K n ζ)) (exists_universal_support_polynomial p _ K)) (fun w => (one_mul _).symm)
  rw [hc, map_zero, ← map_coordinate_eval, eval_elimination_coordinate] at h
  simp only [Option.elim, WittVector.one_coeff_zero, one_pow, one_mul] at h
  have h' : algebraMap (AnalyticCoordinateData K n ζ) (FractionRing (AnalyticCoordinateData K n ζ)) R =
      algebraMap (AnalyticCoordinateData K n ζ) (FractionRing (AnalyticCoordinateData K n ζ)) 0 := by
    rw [map_zero]; exact h.symm
  exact h0 (IsFractionRing.injective _ _ h')

end Clear

theorem clear : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), w_arith.exists_symplectic_action_with_shift.cartier_image_condition.chart_good_locus p K n := by
  intro p _ K _ _ n
  unfold w_arith.exists_symplectic_action_with_shift.cartier_image_condition.chart_good_locus
  intro ζ _ k R hn hR
  refine ⟨extend_analytic_coordinates p K n k R, ?_, weighted_lift_ne_zero p K n k R hn hR, ?_⟩
  · have h := mem_weighted_subspace_of_depth p K (lift_mem_depth_filtration p K n k R hn hR)
    rwa [cancel_prime_power_weight p hn] at h
  · intro S _ _ x y _ hxy
    haveI : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
    exact witt_lift_scaling p K n k R hn hR S x y hxy

end w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition
