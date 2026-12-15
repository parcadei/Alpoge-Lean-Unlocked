import P.BinaryWeights_M49390

section

noncomputable section
namespace ExplicitBounds_1.PolynomialGrowthBounds
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

section Grading
variable (p : ℕ) [Fact p.Prime] (n : ℕ)

omit [Fact p.Prime] in
def relation_coefficient_1 (v : RelationTerm (constant_pair n)) : ℤ := (p : ℤ) ^ v.1.2

def weighted_polynomial_grading : MultivariatePolynomial_2.Mri_100 (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n)) where
  F N := (weightedHomogeneousSubmodule (PrimeLocalAnalysis.padic_matrix_set_transform p) (relation_coefficient_1 p n) N).toAddSubgroup
  one := show IsWeightedHomogeneous (relation_coefficient_1 p n) (1 : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n)) 0 from
    isWeightedHomogeneous_one _ _
  mul := fun {_ _ _ _} ha hb => show IsWeightedHomogeneous _ _ _ from
      IsWeightedHomogeneous.mul ha hb

theorem mem_grade_iff_weighted_homogeneous_1 {P : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n)} {N : ℤ} :
    P ∈ (weighted_polynomial_grading p n).F N ↔ IsWeightedHomogeneous (relation_coefficient_1 p n) P N := Iff.rfl

omit [Fact p.Prime] in
theorem weight_eq_scaled_finsupp_weight (a : Mat_100 (constant_pair n)) :
    finrank_adjoin_le_card_of_galois_labels p 1 a = (Finsupp.weight (relation_coefficient_1 p n) a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by
  rw [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Int.cast_sum,
      Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only
      [exists_monic_division_degree_bound, relation_coefficient_1, Pi.one_apply, one_mul, nsmul_eq_mul, smul_eq_mul, Int.cast_mul,
      Int.cast_pow,
    Int.cast_natCast, constant_pair]
  ring

theorem witt_weighted_degree_bound {P : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n)} {N : ℤ}
    (hP : P ∈ (weighted_polynomial_grading p n).F N) :
    P ∈ weighted_polynomial_subspace p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 ((N : ℝ) * ((p : ℝ) / (p : ℝ) ^ n)) := by
  show P ∈ restrictSupport (PrimeLocalAnalysis.padic_matrix_set_transform p) {a | finrank_adjoin_le_card_of_galois_labels p 1 a = _}
  rw [mem_restrictSupport_iff]
  intro a ha
  show finrank_adjoin_le_card_of_galois_labels p 1 a = _
  rw [weight_eq_scaled_finsupp_weight, (mem_grade_iff_weighted_homogeneous_1 p n).1 hP (mem_support_iff.1 ha)]

theorem const_mem_filtration_zero (c : PrimeLocalAnalysis.padic_matrix_set_transform p) :
    algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n)) c ∈ (weighted_polynomial_grading p n).F 0 := by
  rw [mem_grade_iff_weighted_homogeneous_1, MvPolynomial.algebraMap_eq]
  exact isWeightedHomogeneous_C _ _

theorem witt_substitution_universal_support (l : Fin 2) (m : ℕ) :
    MultivariatePolynomial_2.witt_coefficient_condition (weighted_polynomial_grading p n) 1 m (exists_universal_support_polynomial p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) l) := fun j _ => by
  by_cases h : j < n
  · have e : (exists_universal_support_polynomial p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) l).coeff j = X ⟨(l, j), h⟩ := by
      simp only [exists_universal_support_polynomial, WittVector.coeff_mk]; exact dif_pos h
    rw [e, one_mul]
    exact (mem_grade_iff_weighted_homogeneous_1 p n).2 (isWeightedHomogeneous_X _ _ _)
  · have e : (exists_universal_support_polynomial p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) l).coeff j = 0 := by
      simp only [exists_universal_support_polynomial, WittVector.coeff_mk]; exact dif_neg h
    rw [e]; exact zero_mem _

end Grading

section Substitution
variable (p : ℕ) [Fact p.Prime] (n : ℕ)

def witt_matrix_substitution (B : Matrix (Fin 2) (Fin 2) (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))) :
    Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n) →ₐ[PrimeLocalAnalysis.padic_matrix_set_transform p] Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n) :=
  aeval fun v => (MultivariatePolynomial_2.arithmeticAction_1 B (exists_universal_support_polynomial p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p)) v.1.1).coeff v.1.2

variable {p n}

theorem witt_matrix_coordinate_coeff (B : Matrix (Fin 2) (Fin 2) (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)))
    (v : RelationTerm (constant_pair n)) :
    witt_matrix_substitution p n B (X v) = (MultivariatePolynomial_2.arithmeticAction_1 B (exists_universal_support_polynomial p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p)) v.1.1).coeff v.1.2 := by
  rw [witt_matrix_substitution, aeval_X]

theorem relation_coeff_eq_variable_1 (l : Fin 2) {j : ℕ} (h : j < n) :
    (exists_universal_support_polynomial p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) l).coeff j = X ⟨(l, j), h⟩ := by
  simp only [exists_universal_support_polynomial, WittVector.coeff_mk]; exact dif_pos h

theorem witt_matrix_substitution_comp (B C : Matrix (Fin 2) (Fin 2) (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))) :
    (witt_matrix_substitution p n B).comp (witt_matrix_substitution p n C) = witt_matrix_substitution p n (C * B) := by
  refine MvPolynomial.algHom_ext fun v => ?_
  rw [AlgHom.comp_apply, witt_matrix_coordinate_coeff, witt_matrix_coordinate_coeff, ← MultivariatePolynomial_2.matrix_action_comp_1]
  have is_unit_of_matrix_base_change : witt_matrix_substitution p n B ((MultivariatePolynomial_2.arithmeticAction_1 C (exists_universal_support_polynomial p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p)) v.1.1).coeff v.1.2) =
      (WittVector.map
          (witt_matrix_substitution p n B : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n) →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n))
        (MultivariatePolynomial_2.arithmeticAction_1 C (exists_universal_support_polynomial p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p)) v.1.1)).coeff v.1.2 := by
    rw [WittVector.map_coeff]; rfl
  rw [is_unit_of_matrix_base_change, MultivariatePolynomial_2.witt_map_action]
  have ht : ∀ i, WittVector.truncate n
      (WittVector.map
          (witt_matrix_substitution p n B : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n) →+* Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n))
        (exists_universal_support_polynomial p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) i)) =
      WittVector.truncate n (MultivariatePolynomial_2.arithmeticAction_1 B (exists_universal_support_polynomial p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p)) i) := fun i => by
    refine TruncatedWittVector.ext fun j => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff,
        relation_coeff_eq_variable_1 i j.2]
    exact witt_matrix_coordinate_coeff B _
  have h := congrArg (TruncatedWittVector.coeff (⟨v.1.2, v.2⟩ : Fin n))
      (MultivariatePolynomial_2.truncate_action_congr C ht v.1.1)
  rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at h

theorem witt_matrix_substitution_identity : witt_matrix_substitution p n (1 : Matrix (Fin 2) (Fin 2) (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))) =
    AlgHom.id (PrimeLocalAnalysis.padic_matrix_set_transform p) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n)) := by
  refine MvPolynomial.algHom_ext fun v => ?_
  rw [witt_matrix_coordinate_coeff, MultivariatePolynomial_2.one_matrix_action, AlgHom.id_apply, relation_coeff_eq_variable_1 v.1.1 v.2]
  rfl

theorem witt_matrix_substitution_injective {B : Matrix (Fin 2) (Fin 2) (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))}
    (hB : IsUnit B.det) :
    Function.Injective (witt_matrix_substitution p n B) := by
  have h : (witt_matrix_substitution p n B⁻¹).comp (witt_matrix_substitution p n B) =
      AlgHom.id (PrimeLocalAnalysis.padic_matrix_set_transform p) (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n)) := by
    rw [witt_matrix_substitution_comp, Matrix.mul_nonsing_inv _ hB, witt_matrix_substitution_identity]
  exact Function.LeftInverse.injective (g := witt_matrix_substitution p n B⁻¹) fun Q => by
    simpa using DFunLike.congr_fun h Q

theorem universal_coeff_mem_filtration (B : Matrix (Fin 2) (Fin 2) (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)))
    (v : RelationTerm (constant_pair n)) :
    (MultivariatePolynomial_2.arithmeticAction_1 B (exists_universal_support_polynomial p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p)) v.1.1).coeff v.1.2 ∈
      (weighted_polynomial_grading p n).F (relation_coefficient_1 p n v) := by
  have h := MultivariatePolynomial_2.witt_coefficient_condition.arithmeticAction_1 (const_mem_filtration_zero p n) B
    (fun i => witt_substitution_universal_support p n i v.1.2) v.1.1 v.1.2 le_rfl
  rw [one_mul] at h
  exact h

theorem witt_substitution_monomial_weight
    (B : Matrix (Fin 2) (Fin 2) (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)))
    (a : Mat_100 (constant_pair n)) (c : PrimeLocalAnalysis.padic_matrix_set_transform p) :
    IsWeightedHomogeneous (relation_coefficient_1 p n) (witt_matrix_substitution p n B (monomial a c))
      (Finsupp.weight (relation_coefficient_1 p n) a) := by
  have height_bound_prod := IsWeightedHomogeneous.prod a.support
    (fun v => (MultivariatePolynomial_2.arithmeticAction_1 B (exists_universal_support_polynomial p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p)) v.1.1).coeff v.1.2 ^ a v)
    (fun v => a v • relation_coefficient_1 p n v)
    fun v _ => ((mem_grade_iff_weighted_homogeneous_1 p n).1 (universal_coeff_mem_filtration B v)).pow (a v)
  have h := (isWeightedHomogeneous_C (relation_coefficient_1 p n) c).mul height_bound_prod
  rw [zero_add] at h
  rw [witt_matrix_substitution, aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.weight_apply]
  exact h

theorem witt_substitution_mem_weighted_subspace (B : Matrix (Fin 2) (Fin 2) (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))) {γ : ℝ}
    {Q : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n)} (hQ : Q ∈ weighted_polynomial_subspace p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 γ) :
    witt_matrix_substitution p n B Q ∈ weighted_polynomial_subspace p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 γ := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have exists_weighted_homogeneous_monic_relation : finrank_adjoin_le_card_of_galois_labels p 1 a = γ := ((mem_restrictSupport_iff _).1 hQ) ha
  have h := witt_weighted_degree_bound p n
    ((mem_grade_iff_weighted_homogeneous_1 p n).2 (witt_substitution_monomial_weight B a (Q.coeff a)))
  rwa [← weight_eq_scaled_finsupp_weight, exists_weighted_homogeneous_monic_relation] at h

theorem witt_substitution_eval (B : Matrix (Fin 2) (Fin 2) (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))) :
    (witt_matrix_substitution p n B).comp
        (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Unit => n) (fun _ => exists_universal_support_polynomial p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 0)) =
      ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Unit => n)
          (fun _ => MultivariatePolynomial_2.arithmeticAction_1 B (exists_universal_support_polynomial p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p)) 0) := by
  refine MvPolynomial.algHom_ext fun w => ?_
  simp only [AlgHom.comp_apply, ev, aeval_X]
  rw [relation_coeff_eq_variable_1 0 w.2]
  exact witt_matrix_coordinate_coeff B _

theorem witt_substitution_eq_pair_lift (B : Matrix (Fin 2) (Fin 2) (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))) :
    MultivariatePolynomial_2.arithmeticAction_1 B (exists_universal_support_polynomial p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p)) 0 = witt_pair_lift p n (B 0 0) (B 0 1) := by
  simp only [MultivariatePolynomial_2.arithmeticAction_1, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply, MultivariatePolynomial_2.algebraic_relation_of_cofinite_specializations, witt_pair_lift]

theorem witt_substitution_ideal_bound (B : Matrix (Fin 2) (Fin 2) (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))) {t : ℝ}
    {Q : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n)}
    (hQ : Q ∈ witt_coordinate_ideal p (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n) n (exists_universal_support_polynomial p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 0) t) :
    witt_matrix_substitution p n B Q ∈ witt_coordinate_ideal p (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n) n (witt_pair_lift p n (B 0 0) (B 0 1)) t := by
  have hle : witt_coordinate_ideal p (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n) n (exists_universal_support_polynomial p (constant_pair n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 0) t ≤
      (witt_coordinate_ideal p (PrimeLocalAnalysis.padic_matrix_set_transform p) (constant_pair n) n (witt_pair_lift p n (B 0 0) (B 0 1)) t).comap
          (witt_matrix_substitution p n B) := by
    refine Ideal.span_le.2 fun g hg => ?_
    obtain ⟨P, hP, rfl⟩ := hg
    rw [SetLike.mem_coe, Ideal.mem_comap]
    refine Ideal.subset_span (Submodule.mem_map.2 ⟨P, hP, ?_⟩)
    have e := DFunLike.congr_fun (witt_substitution_eval (n := n) B) P
    rw [AlgHom.comp_apply, witt_substitution_eq_pair_lift] at e
    simpa using e.symm
  exact hle hQ

end Substitution

theorem witt_pair_ideal_transport_holds : witt_pair_ideal_transport := by
  intro p _ n α β h
  obtain ⟨B, hB, h0, h1⟩ : ∃ B : Matrix (Fin 2) (Fin 2) (WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)),
      IsUnit B.det ∧ B 0 0 = α ∧ B 0 1 = β := by
    rcases h with hα | hβ
    · refine ⟨!![α, β; 0, 1], ?_, rfl, rfl⟩
      rw [Matrix.det_fin_two_of, mul_one, mul_zero, sub_zero]
      exact WittVector.isUnit_of_coeff_zero_ne_zero α hα
    · refine ⟨!![α, β; 1, 0], ?_, rfl, rfl⟩
      rw [Matrix.det_fin_two_of, mul_zero, mul_one, zero_sub]
      exact (WittVector.isUnit_of_coeff_zero_ne_zero β hβ).neg
  subst h0 h1
  exact ⟨witt_matrix_substitution p n B, witt_matrix_substitution_injective hB, fun γ Q hQ => witt_substitution_mem_weighted_subspace B hQ,
    fun t Q hQ => witt_substitution_ideal_bound B hQ⟩

end ExplicitBounds_1.PolynomialGrowthBounds
