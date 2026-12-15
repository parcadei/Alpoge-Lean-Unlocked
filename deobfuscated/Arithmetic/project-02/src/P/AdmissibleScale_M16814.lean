import P.ModelLiftingPrinciples_M83199
import P.DirectionalDerivativeMulVariable_M73469
import P.RestrictSeriesDegreeIsHomogeneous_M90990
import P.ValueMapOfDerivationCompatibility_M61102
import P.ExistsArithmeticThreshold_M01441

noncomputable section

open MvPolynomial

namespace w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1
open PolynomialCoordinates MvPolynomialSpecialization_1 PolynomialExpansion_10 PolynomialEvaluation

namespace MvPolynomialToPolynomial

abbrev AdmissibleScale : Type := MvPolynomial (Option projective_monomial_index) ℤ

def admissible_scale_chart (i : Fin 3) (δ : ℕ) : CommonFormallyEtaleHypersurfaceChart AdmissibleScale :=
  map (rename (some : projective_monomial_index → Option projective_monomial_index)).toRingHom (singular_chart δ - restrict_series_degree i δ (singular_chart δ) (sum_variables_witt_coordinate_lift i))

def coordinate_scales (i : Fin 3) (u : Fin 3 → ℤ) : Fin 3 → AdmissibleScale :=
  fun j => rename some (sum_variables_witt_coordinate_lift i j) + X none * (u j : AdmissibleScale)

def exists_full_root_presentation (i : Fin 3) (δ : ℕ) (u : Fin 3 → ℤ) : real_matrix_finite_family_condition →+* AdmissibleScale :=
  eval₂Hom (Int.castRingHom AdmissibleScale) (Sum.elim (fun j => X (some (Sum.inl j)))
    fun m => rename some (exists_arithmetic_threshold i δ (X (Sum.inr m))) - (restrict_series_degree i δ (admissible_scale_chart i δ) (coordinate_scales i u)).coeff m)

private lemma map_eval_1 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (x : Fin 3 → R)
    (p : MvPolynomial (Fin 3) R) : φ (eval x p) = eval (φ ∘ x) (map φ p) := by
  rw [eval_map, MvPolynomial.eval, coe_eval₂Hom, eval₂_comp_left, RingHom.comp_id]

private lemma coeff_singular_chart (δ : ℕ) (m : Fin 3 →₀ ℕ) :
    (singular_chart δ).coeff m = if m ∈ Finset.finsuppAntidiag Finset.univ δ then X (Sum.inr m) else 0 := by
  simp [singular_chart, coeff_monomial]

private lemma coeff_mul_monomial_eq_zero {A : Type} [CommRing A] {δ : ℕ} {p : MvPolynomial (Fin 3) A}
    (hp : p.IsHomogeneous δ) {m : Fin 3 →₀ ℕ} (hm : m ∉ Finset.finsuppAntidiag Finset.univ δ) :
    p.coeff m = 0 := by
  apply hp.coeff_eq_zero
  intro h
  apply hm
  rw [Finset.mem_finsuppAntidiag]
  refine ⟨?_, by simp⟩
  rw [← h, Finsupp.degree_eq_sum]

private lemma compose_witt_lift_eq_rename (i : Fin 3) (δ : ℕ) (u : Fin 3 → ℤ) :
    (exists_full_root_presentation i δ u : real_matrix_finite_family_condition → AdmissibleScale) ∘ sum_variables_witt_coordinate_lift i = fun j => rename some (sum_variables_witt_coordinate_lift i j) := by
  funext j
  by_cases h : j = i <;> simp [sum_variables_witt_coordinate_lift, h, exists_full_root_presentation]

private lemma pivot_eq_one_of_eq_zero {i : Fin 3} {u : Fin 3 → ℤ} (hu : u i = 0) : coordinate_scales i u i = 1 := by
  simp [coordinate_scales, sum_variables_witt_coordinate_lift, hu]

private lemma coordinate_add_smul (i : Fin 3) (u : Fin 3 → ℤ) :
    coordinate_scales i u = (fun j => rename some (sum_variables_witt_coordinate_lift i j)) + (X none : AdmissibleScale) • fun j => (u j : AdmissibleScale) := by
  funext j
  simp [coordinate_scales]

private lemma eval_witt_lift_eq_zero (i : Fin 3) (δ : ℕ) :
    eval (fun j => rename some (sum_variables_witt_coordinate_lift i j)) (admissible_scale_chart i δ) = 0 := by
  have h := map_eval_1 (rename (some : projective_monomial_index → Option projective_monomial_index)).toRingHom (sum_variables_witt_coordinate_lift i)
    (singular_chart δ - restrict_series_degree i δ (singular_chart δ) (sum_variables_witt_coordinate_lift i))
  rw [eval_sub_restriction_eq_zero δ (singular_chart δ) (by simp [sum_variables_witt_coordinate_lift]), map_zero] at h
  exact h.symm

private lemma eval_partial_witt_lift_eq_zero {i k : Fin 3} (δ : ℕ) (hk : k ≠ i) :
    eval (fun j => rename some (sum_variables_witt_coordinate_lift i j)) (pderiv k (admissible_scale_chart i δ)) = 0 := by
  have h := map_eval_1 (rename (some : projective_monomial_index → Option projective_monomial_index)).toRingHom (sum_variables_witt_coordinate_lift i)
    (pderiv k (singular_chart δ - restrict_series_degree i δ (singular_chart δ) (sum_variables_witt_coordinate_lift i)))
  rw [eval_pderiv_sub_restriction_eq_zero δ (singular_chart δ) (by simp [sum_variables_witt_coordinate_lift]) hk, map_zero, ← pderiv_map] at h
  exact h.symm

private lemma is_homogeneous_coordinate (i : Fin 3) {δ : ℕ} (hδ : 1 ≤ δ) : (admissible_scale_chart i δ).IsHomogeneous δ :=
  ((singular_chart_is_homogeneous δ).sub (restrict_series_degree_is_homogeneous i _ _ hδ)).map _

theorem singular_chart_restriction {i : Fin 3} {δ : ℕ} (hδ : 1 ≤ δ) (u : Fin 3 → ℤ) :
    map (exists_full_root_presentation i δ u) (singular_chart δ) =
      admissible_scale_chart i δ - restrict_series_degree i δ (admissible_scale_chart i δ) (coordinate_scales i u) := by
  ext m
  have hB : (admissible_scale_chart i δ).coeff m = rename some ((singular_chart δ).coeff m -
      (restrict_series_degree i δ (singular_chart δ) (sum_variables_witt_coordinate_lift i)).coeff m) := by
    simp [admissible_scale_chart, coeff_map]
  rw [coeff_map, coeff_sub, hB, coeff_singular_chart]
  split_ifs with hm
  · simp [exists_full_root_presentation, exists_arithmetic_threshold]
  · rw [coeff_mul_monomial_eq_zero (restrict_series_degree_is_homogeneous _ _ _ hδ) hm,
      coeff_mul_monomial_eq_zero (restrict_series_degree_is_homogeneous _ _ _ hδ) hm]
    simp

theorem singular_chart_value_eq_zero {i : Fin 3} {δ : ℕ} {Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ} (hδ : 1 ≤ δ)
    (hΔ : ternary_form_condition δ Δ) {u : Fin 3 → ℤ} (hu : u i = 0) : exists_full_root_presentation i δ u (value_1 Δ (singular_chart δ)) = 0 := by
  rw [← value_map_of_derivation_compatibility, singular_chart_restriction hδ]
  exact homogeneous_singular_point_condition hΔ _ (coordinate_scales i u) i
    ((is_homogeneous_coordinate i hδ).sub (restrict_series_degree_is_homogeneous i _ _ hδ)) (pivot_eq_one_of_eq_zero hu)
    (eval_sub_restriction_eq_zero δ _ (pivot_eq_one_of_eq_zero hu)) fun k hk => eval_pderiv_sub_restriction_eq_zero δ _ (pivot_eq_one_of_eq_zero hu) hk

private lemma eval_mem_span_variable {i : Fin 3} (u : Fin 3 → ℤ) (p : CommonFormallyEtaleHypersurfaceChart AdmissibleScale)
    (hp : eval (fun j => rename some (sum_variables_witt_coordinate_lift i j)) p = 0) :
    eval (coordinate_scales i u) p ∈ Ideal.span {(X none : AdmissibleScale)} := by
  have h := eval_add_smul_sub_mem_span p (fun j => rename some (sum_variables_witt_coordinate_lift i j)) (fun j => (u j : AdmissibleScale)) (X none)
  rwa [← coordinate_add_smul, hp, sub_zero] at h

theorem sub_rename_mem_span (i : Fin 3) (δ : ℕ) (u : Fin 3 → ℤ) (p : real_matrix_finite_family_condition) :
    exists_full_root_presentation i δ u p - rename some (exists_arithmetic_threshold i δ p) ∈ Ideal.span {(X none : AdmissibleScale)} := by
  set J : Ideal AdmissibleScale := Ideal.span {(X none : AdmissibleScale)}
  have hcoeff : ∀ m, (restrict_series_degree i δ (admissible_scale_chart i δ) (coordinate_scales i u)).coeff m ∈ J := by
    intro m
    rw [restrict_series_degree, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
    simp only [MvPolynomial.coeff_C_mul]
    refine J.add_mem (J.mul_mem_right _ (eval_mem_span_variable u _ (eval_witt_lift_eq_zero i δ)))
      (J.sum_mem fun j hj => J.mul_mem_right _ (eval_mem_span_variable u _ ?_))
    exact eval_partial_witt_lift_eq_zero δ (by simpa using hj)
  have key : (Ideal.Quotient.mk J).comp (exists_full_root_presentation i δ u) =
      (Ideal.Quotient.mk J).comp (((rename (some : projective_monomial_index → Option projective_monomial_index)).toRingHom).comp (exists_arithmetic_threshold i δ)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · rintro (j | m)
      · simp [exists_full_root_presentation, exists_arithmetic_threshold]
      · simp only [RingHom.comp_apply]
        rw [Ideal.Quotient.eq]
        simpa [exists_full_root_presentation, exists_arithmetic_threshold] using J.neg_mem (hcoeff m)
  have := congrArg (fun f => f p) key
  simp only [RingHom.comp_apply] at this
  rw [← Ideal.Quotient.eq]
  simpa using this

theorem directional_pderiv_sum {i : Fin 3} {δ : ℕ} (hδ : 1 ≤ δ) {u : Fin 3 → ℤ} (hu : u i = 0) :
    exists_full_root_presentation i δ u (eval (sum_variables_witt_coordinate_lift i) (singular_chart δ)) = - eval (coordinate_scales i u) (admissible_scale_chart i δ) +
      X none * ∑ j, (u j : AdmissibleScale) * eval (coordinate_scales i u) (pderiv j (admissible_scale_chart i δ)) := by
  rw [map_eval_1, compose_witt_lift_eq_rename, singular_chart_restriction hδ, map_sub, eval_witt_lift_eq_zero, homogeneous_linearization_formula,
    ← Finset.sum_compl_add_sum {i}]
  simp only [Finset.sum_singleton, hu, Int.cast_zero, zero_mul, add_zero, Finset.mul_sum]
  have h1 : rename some (sum_variables_witt_coordinate_lift i i) = (1 : AdmissibleScale) := by simp [sum_variables_witt_coordinate_lift]
  rw [h1, one_pow, mul_one]
  have h2 : ∀ j, rename some (sum_variables_witt_coordinate_lift i j) - coordinate_scales i u j * 1 = -(X none * (u j : AdmissibleScale)) := by
    intro j; simp [coordinate_scales]
  simp only [one_pow, one_mul, h2]
  rw [zero_sub, neg_add, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem eval_chart_partial_eq_neg {i k : Fin 3} {δ : ℕ} (hδ : 1 ≤ δ) (u : Fin 3 → ℤ) (hk : k ≠ i) :
    exists_full_root_presentation i δ u (eval (sum_variables_witt_coordinate_lift i) (pderiv k (singular_chart δ))) =
      - eval (coordinate_scales i u) (pderiv k (admissible_scale_chart i δ)) := by
  rw [map_eval_1, compose_witt_lift_eq_rename, ← pderiv_map, singular_chart_restriction hδ, map_sub, map_sub,
    eval_partial_witt_lift_eq_zero δ hk, eval_restriction_partial δ _ _ _ hk]
  simp [sum_variables_witt_coordinate_lift]

end MvPolynomialToPolynomial

end w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1
