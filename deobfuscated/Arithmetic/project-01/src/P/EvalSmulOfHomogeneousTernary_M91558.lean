import Mathlib
import P.AnalyticCriterionOfFieldTower_M84265
set_option autoImplicit false

noncomputable section
namespace SiegelGeometry.holds_for_admissible_forms
open MvPolynomial

private lemma eval_smul_of_homogeneous_ternary {σ : Type*} {P : MvPolynomial σ ℂ} {k : ℕ}
    (hP : P.IsHomogeneous k) (r : ℂ) (x : σ → ℂ) : eval (r • x) P = r ^ k * eval x P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← hP.degree_eq_sum_deg_support hd]
  ring

variable {g M : ℕ}

private def relation_polynomial (T : Finset (FiniteRelationWitnesses g M)) : MvPolynomial (FiniteRelationWitnesses g M) ℂ := ∏ i ∈ T, X i

private lemma relation_product_homogeneous (T : Finset (FiniteRelationWitnesses g M)) :
    (relation_polynomial T).IsHomogeneous T.card := by
  have h := IsHomogeneous.prod T (fun i => (X i : MvPolynomial (FiniteRelationWitnesses g M) ℂ)) (fun _ => 1)
    (fun i _ => isHomogeneous_X ℂ i)
  simpa [relation_polynomial] using h

private lemma eval_relation_product (T : Finset (FiniteRelationWitnesses g M)) (τ : WittCoordinateLift g) :
    eval (number_field_evaluation_estimate M τ) (relation_polynomial T) = exists_bounded_eliminant_of_invariant_family M T τ := by
  simp [relation_polynomial, exists_bounded_eliminant_of_invariant_family, map_prod]

private def witness_monomial_polynomial (c₀ : FiniteRelationWitnesses g M) (T : Finset (FiniteRelationWitnesses g M)) (K : ℕ) (d : Option (FiniteRelationWitnesses g M) →₀ ℕ) :
    MvPolynomial (FiniteRelationWitnesses g M) ℂ :=
  X c₀ ^ (K + 4 ^ g * d none - ∑ c, d (some c)) * relation_polynomial T ^ (K - d none) *
    ∏ c, X c ^ d (some c)

private lemma witness_monomial_is_homogeneous (c₀ : FiniteRelationWitnesses g M) {T : Finset (FiniteRelationWitnesses g M)} (hT : T.card = 4 ^ g)
    {K : ℕ} {d : Option (FiniteRelationWitnesses g M) →₀ ℕ} (ha : d none ≤ K) (hb : ∑ c, d (some c) ≤ K) :
    (witness_monomial_polynomial c₀ T K d).IsHomogeneous ((4 ^ g + 1) * K) := by
  have h := (((isHomogeneous_X_pow c₀ (K + 4 ^ g * d none - ∑ c, d (some c))).mul
    ((relation_product_homogeneous T).pow (K - d none))).mul
    (IsHomogeneous.prod Finset.univ (fun c => (X c : MvPolynomial (FiniteRelationWitnesses g M) ℂ) ^ d (some c))
      (fun c => d (some c)) (fun c _ => isHomogeneous_X_pow c _)))
  rw [witness_monomial_polynomial]
  convert h using 1
  rw [hT, Nat.mul_sub]
  have h1 : 4 ^ g * d none ≤ 4 ^ g * K := Nat.mul_le_mul_left _ ha
  generalize 4 ^ g * d none = u at h1 ⊢
  generalize ∑ c, d (some c) = b at hb ⊢
  generalize 4 ^ g = N at h1 ⊢
  rw [Nat.add_mul, one_mul]
  omega

private lemma eval_witness_monomial (c₀ : FiniteRelationWitnesses g M) (T : Finset (FiniteRelationWitnesses g M)) {K : ℕ}
    {d : Option (FiniteRelationWitnesses g M) →₀ ℕ} (ha : d none ≤ K) (hb : ∑ c, d (some c) ≤ K) {v : invariant_forms_submodule g}
    (h₀ : number_field_evaluation_estimate M (sym v) c₀ ≠ 0) (hχ : exists_bounded_eliminant_of_invariant_family M T (sym v) ≠ 0) :
    eval (number_field_evaluation_estimate M (sym v)) (witness_monomial_polynomial c₀ T K d) =
      (number_field_evaluation_estimate M (sym v) c₀ * exists_bounded_eliminant_of_invariant_family M T (sym v)) ^ K * ∏ j, invariant_form_coefficient M c₀ T v j ^ d j := by
  have hb' : ∑ c, d (some c) ≤ K + 4 ^ g * d none := le_add_right hb
  simp only [witness_monomial_polynomial, map_mul, map_pow, map_prod, eval_X, eval_relation_product,
    Fintype.prod_option, invariant_form_coefficient, Option.elim, tangent_minor_cross_identity, div_pow, Finset.prod_div_distrib,
    Finset.prod_pow_eq_pow_sum]
  rw [pow_sub₀ _ h₀ hb', pow_sub₀ _ hχ ha]
  rw [pow_add, pow_mul]
  field_simp
  ring

private def relation_polynomial_transform (c₀ : FiniteRelationWitnesses g M) (T : Finset (FiniteRelationWitnesses g M)) (f : MvPolynomial (Option (FiniteRelationWitnesses g M)) ℂ) :
    MvPolynomial (FiniteRelationWitnesses g M) ℂ :=
  ∑ d ∈ f.support, C (f.coeff d) * witness_monomial_polynomial c₀ T f.totalDegree d

private lemma support_exponents_le_total_degree {f : MvPolynomial (Option (FiniteRelationWitnesses g M)) ℂ} {d : Option (FiniteRelationWitnesses g M) →₀ ℕ}
    (hd : d ∈ f.support) : d none ≤ f.totalDegree ∧ ∑ c, d (some c) ≤ f.totalDegree := by
  have h := le_totalDegree hd
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_option] at h
  omega

private lemma witness_polynomial_is_homogeneous (c₀ : FiniteRelationWitnesses g M) {T : Finset (FiniteRelationWitnesses g M)} (hT : T.card = 4 ^ g)
    (f : MvPolynomial (Option (FiniteRelationWitnesses g M)) ℂ) :
    (relation_polynomial_transform c₀ T f).IsHomogeneous ((4 ^ g + 1) * f.totalDegree) :=
  IsHomogeneous.sum _ _ _ fun _ hd =>
    (witness_monomial_is_homogeneous c₀ hT (support_exponents_le_total_degree hd).1 (support_exponents_le_total_degree hd).2).C_mul _

private lemma eval_witness_polynomial (c₀ : FiniteRelationWitnesses g M) (T : Finset (FiniteRelationWitnesses g M))
    (f : MvPolynomial (Option (FiniteRelationWitnesses g M)) ℂ) {v : invariant_forms_submodule g}
    (h₀ : number_field_evaluation_estimate M (sym v) c₀ ≠ 0) (hχ : exists_bounded_eliminant_of_invariant_family M T (sym v) ≠ 0) :
    eval (number_field_evaluation_estimate M (sym v)) (relation_polynomial_transform c₀ T f) =
      (number_field_evaluation_estimate M (sym v) c₀ * exists_bounded_eliminant_of_invariant_family M T (sym v)) ^ f.totalDegree * eval (invariant_form_coefficient M c₀ T v) f := by
  rw [relation_polynomial_transform, map_sum, eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [map_mul, eval_C, eval_witness_monomial c₀ T (support_exponents_le_total_degree hd).1 (support_exponents_le_total_degree hd).2 h₀ hχ]
  ring

theorem analytic_polynomial_condition_holds : analytic_polynomial_hypothesis_1 := by
  intro g M c₀ T hT
  refine ⟨fun f => ?_, fun F hF => ?_⟩
  · refine ⟨fun τ => eval (number_field_evaluation_estimate M τ) (X c₀ * relation_polynomial T * relation_polynomial_transform c₀ T f),
      ⟨_, _, (((isHomogeneous_X ℂ c₀).mul (relation_product_homogeneous T)).mul
        (witness_polynomial_is_homogeneous c₀ hT f)), fun _ => Set.mem_univ _, rfl⟩, fun v wed_100 => ?_⟩
    simp only [map_mul, eval_X, eval_relation_product]
    by_cases h : number_field_evaluation_estimate M (sym v) c₀ ≠ 0 ∧ exists_bounded_eliminant_of_invariant_family M T (sym v) ≠ 0
    · have hv' : v ∈ characteristic_locus M c₀ T := ⟨wed_100, h⟩
      rw [eval_witness_polynomial c₀ T f h.1 h.2]
      simp [hv', h.1, h.2]
    · have hv' : v ∉ characteristic_locus M c₀ T := fun hO => h hO.2
      rw [not_and_or, not_not, not_not] at h
      rcases h with h | h <;> simp [h, hv']
  · obtain ⟨k, P, hP, -, rfl⟩ := hF
    refine ⟨rename some P, fun v wed_100 => ?_⟩
    have h₀ : number_field_evaluation_estimate M (sym v) c₀ ≠ 0 := wed_100.2.1
    have hx : invariant_form_coefficient M c₀ T v ∘ some = (number_field_evaluation_estimate M (sym v) c₀)⁻¹ • number_field_evaluation_estimate M (sym v) := by
      funext c
      simp [invariant_form_coefficient, tangent_minor_cross_identity, div_eq_inv_mul]
    rw [eval_rename, hx, eval_smul_of_homogeneous_ternary hP]
    simp [h₀]

end SiegelGeometry.holds_for_admissible_forms
