import P.ExistsValuationAdaptedCoordinates_M37040
import P.NestedCoeffEq_M83573
import P.HouseTransformLe_M94622
import P.PolynomialSizeNonneg_M85779

noncomputable section
namespace w_arith.IntegralPoints_1
open NumberField Polynomial

theorem ValuativeRankOneBounds.coeff_eq_one_of_rank_one_bounds {R : Type} [CommRing R] {a N : ℕ} {G : R[X][X]} (hG : ValuativeRankOneBounds a N G) : G.coeff N = 1 := by
  have h := hG.monic.leadingCoeff
  rwa [leadingCoeff, hG.deg] at h

namespace number_field_polynomial_hypothesis_2
variable {R : Type} [CommRing R]

def gram_form_eq_quadratic_of_sum (d : ℕ) (c : R[X]) : MvPolynomial (Fin 2) R :=
  ∑ j ∈ Finset.range (d + 1), MvPolynomial.monomial (Finsupp.single 0 (d - j) + Finsupp.single 1 j) (c.coeff j)

def exists_homogeneous_substitution (a N : ℕ) (H : R[X][X]) : (MvPolynomial (Fin 2) R)[X] :=
  ∑ i ∈ Finset.range (N + 1), monomial i (gram_form_eq_quadratic_of_sum (a * (N - i)) (H.coeff i))

theorem coeff_paired_exponent (a N : ℕ) (H : R[X][X]) (i : ℕ) :
    (exists_homogeneous_substitution a N H).coeff i = if i ≤ N then gram_form_eq_quadratic_of_sum (a * (N - i)) (H.coeff i) else 0 := by
  simp only [exists_homogeneous_substitution, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq']
  simp [Finset.mem_range]

theorem gram_minor_homogeneous (d : ℕ) (c : R[X]) : (gram_form_eq_quadratic_of_sum d c).IsHomogeneous d := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j hj => MvPolynomial.isHomogeneous_monomial _ ?_
  rw [D.degree_fin_pair]; simp at hj ⊢; omega

theorem weighted_monomial_formula (d : ℕ) (c : R[X]) (m : Fin 2 →₀ ℕ) :
    (gram_form_eq_quadratic_of_sum d c).coeff m = 0 ∨ (gram_form_eq_quadratic_of_sum d c).coeff m = c.coeff (m 1) := by
  have h : (gram_form_eq_quadratic_of_sum d c).coeff m = ∑ j ∈ Finset.range (d + 1),
      if j = m 1 then (if Finsupp.single 0 (d - j) + Finsupp.single 1 j = m then c.coeff j else 0) else 0 := by
    simp only [gram_form_eq_quadratic_of_sum, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j = m 1
    · rw [ite_eq_left hj]
    · rw [ite_eq_right hj, ite_eq_right]
      intro he
      apply hj
      rw [← he]
      simp
  rw [h, Finset.sum_ite_eq']
  split_ifs <;> simp

theorem eval_binary_monomial_one_variable (m : Fin 2 →₀ ℕ) (c : R) :
    MvPolynomial.aeval ![(1 : R[X]), (X : R[X])] (MvPolynomial.monomial m c) = C c * X ^ m 1 := by
  simp [MvPolynomial.aeval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two]

theorem combined_theta_values_eval {d : ℕ} {c : R[X]} (hc : c.natDegree ≤ d) :
    MvPolynomial.aeval ![(1 : R[X]), (X : R[X])] (gram_form_eq_quadratic_of_sum d c) = c := by
  have e : MvPolynomial.aeval ![(1 : R[X]), (X : R[X])] (gram_form_eq_quadratic_of_sum d c) =
      ∑ j ∈ Finset.range (d + 1), C (c.coeff j) * X ^ j := by
    simp only [gram_form_eq_quadratic_of_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [eval_binary_monomial_one_variable]
    simp
  rw [e]
  conv_rhs => rw [c.as_sum_range' (d + 1) (by omega)]
  simp [C_mul_X_pow_eq_monomial]

theorem homogeneous_substitution_coeff_1 (a N : ℕ) (H : R[X][X]) (i : ℕ) :
    ((exists_homogeneous_substitution a N H).coeff i).IsHomogeneous (a * (N - i)) := by
  rw [coeff_paired_exponent]
  split_ifs
  · exact gram_minor_homogeneous _ _
  · exact MvPolynomial.isHomogeneous_zero _ _ _

theorem homogeneous_substitution_coeff_cases (a N : ℕ) (H : R[X][X]) (i : ℕ) (m : Fin 2 →₀ ℕ) :
    ((exists_homogeneous_substitution a N H).coeff i).coeff m = 0 ∨ ((exists_homogeneous_substitution a N H).coeff i).coeff m = (H.coeff i).coeff (m 1) := by
  rw [coeff_paired_exponent]
  split_ifs
  · exact weighted_monomial_formula _ _ _
  · exact Or.inl (by simp)

theorem homogeneous_substitution_degree_le (a N : ℕ) (H : R[X][X]) : (exists_homogeneous_substitution a N H).natDegree ≤ N :=
  natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by rw [coeff_paired_exponent, ite_eq_right (by omega)]

theorem to_iterated_homogeneous_substitution {a N : ℕ} {H : R[X][X]} (hN : H.natDegree ≤ N)
    (hc : ∀ i, (H.coeff i).natDegree ≤ a * (N - i)) : D.to_iterated_polynomial (exists_homogeneous_substitution a N H) = H := by
  refine Polynomial.ext fun i => ?_
  rw [D.to_iterated_polynomial, Polynomial.coeff_map, coeff_paired_exponent]
  split_ifs with hi
  · exact combined_theta_values_eval (hc i)
  · rw [map_zero, coeff_eq_zero_of_natDegree_lt (by omega)]

theorem ramification_form_expansion {S : Type} [CommRing S] (f : R →+* S) (d : ℕ) (c : R[X]) :
    MvPolynomial.map f (gram_form_eq_quadratic_of_sum d c) = gram_form_eq_quadratic_of_sum d (c.map f) := by
  simp [gram_form_eq_quadratic_of_sum, map_sum, MvPolynomial.map_monomial, Polynomial.coeff_map]

theorem eval_homogenization_eq_scaled_aeval_1 {S : Type} [CommRing S] (f : R →+* S) (a N : ℕ) (H : R[X][X]) :
    (exists_homogeneous_substitution a N H).map (MvPolynomial.map f) = exists_homogeneous_substitution a N (H.map (mapRingHom f)) := by
  refine Polynomial.ext fun i => ?_
  rw [Polynomial.coeff_map, coeff_paired_exponent, coeff_paired_exponent, Polynomial.coeff_map, coe_mapRingHom]
  split_ifs
  · exact ramification_form_expansion f _ _
  · exact map_zero _

theorem weighted_monic_of_rank_one_bounds [Nontrivial R] {a N : ℕ} {G : R[X][X]} (hG : ValuativeRankOneBounds a N G) : D.WeightedMonicPolynomial a N (exists_homogeneous_substitution a N G) := by
  have h1 : (exists_homogeneous_substitution a N G).coeff N = 1 := by
    rw [coeff_paired_exponent, ite_eq_left le_rfl, hG.coeff_eq_one_of_rank_one_bounds, Nat.sub_self, Nat.mul_zero]
    simp [gram_form_eq_quadratic_of_sum]
  refine ⟨monic_of_natDegree_le_of_coeff_eq_one N (homogeneous_substitution_degree_le a N G) h1,
    natDegree_eq_of_le_of_coeff_ne_zero (homogeneous_substitution_degree_le a N G) (by rw [h1]; exact one_ne_zero),
    fun i _ => homogeneous_substitution_coeff_1 a N G i⟩

theorem coeff_aeval_one_x_of_homogeneous {P : MvPolynomial (Fin 2) R} {n : ℕ} (hP : P.IsHomogeneous n) (j : ℕ) :
    (MvPolynomial.aeval ![(1 : R[X]), (X : R[X])] P).coeff j =
      P.coeff (Finsupp.single 0 (n - j) + Finsupp.single 1 j) := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum, finsetSum_coeff]
  simp only [eval_binary_monomial_one_variable, coeff_C_mul_X_pow]
  have h1 : (Finsupp.single 0 (n - j) + Finsupp.single 1 j : Fin 2 →₀ ℕ) 1 = j := by simp
  rw [Finset.sum_eq_single (Finsupp.single 0 (n - j) + Finsupp.single 1 j)]
  · rw [h1, ite_eq_left rfl]
  · intro m hm eva_108
    rw [ite_eq_right]
    intro hj
    apply eva_108
    have hsum := hP (MvPolynomial.mem_support_iff.mp hm)
    rw [w_arith.D.weight_one_fin_two_2] at hsum
    ext k
    fin_cases k <;> simp <;> omega
  · intro hm
    rw [MvPolynomial.notMem_support_iff.mp hm]
    simp

end number_field_polynomial_hypothesis_2

theorem ValuativeRankOneBounds.map {R S : Type} [CommRing R] [CommRing S] [Nontrivial S] (f : R →+* S) {a N : ℕ} {G : R[X][X]}
    (hG : ValuativeRankOneBounds a N G) : ValuativeRankOneBounds a N (G.map (mapRingHom f)) where
  monic := hG.monic.map _
  deg := by rw [hG.monic.natDegree_map, hG.deg]
  wt i := by rw [Polynomial.coeff_map, coe_mapRingHom]; exact natDegree_map_le.trans (hG.wt i)

theorem has_normalized_inverse_data.nonneg_of_invariant_approximation {F : Type} [Field F] [NumberField F] {K : (NumberField.RingOfIntegers F)[X][X]} {Λ : ℝ}
    (hK : has_normalized_inverse_data K Λ) : 0 ≤ Λ := by
  have h := hK 0 0
  unfold translated_modular_norm.lie_hom_of_commutator at h
  exact (Real.log_nonneg (le_max_left _ _)).trans h

theorem has_normalized_inverse_data.exists_homogeneous_substitution {F : Type} [Field F] [NumberField F] {K : (NumberField.RingOfIntegers F)[X][X]} {Λ : ℝ}
    (hK : has_normalized_inverse_data K Λ) (a N : ℕ) (i : ℕ) (m : Fin 2 →₀ ℕ) :
    Real.log (max 1 (house ((((number_field_polynomial_hypothesis_2.exists_homogeneous_substitution a N K).coeff i).coeff m : NumberField.RingOfIntegers F) : F))) ≤ Λ := by
  rcases number_field_polynomial_hypothesis_2.homogeneous_substitution_coeff_cases a N K i m with h | h
  · rw [h, w_arith.D.house_coe_zero]
    simpa using hK.nonneg_of_invariant_approximation
  · rw [h]
    exact hK i (m 1)

end w_arith.IntegralPoints_1

