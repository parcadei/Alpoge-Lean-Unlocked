import P.ModelLiftingPrinciples_M83199
import P.RestrictSeriesDegreeIsHomogeneous_M90990
import P.ValueMapOfDerivationCompatibility_M61102

noncomputable section

open MvPolynomial

namespace w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1
open MvPolynomialSpecialization_1 PolynomialExpansion_10

namespace PolynomialEvaluation

abbrev projective_monomial_index : Type := Fin 3 ⊕ (Fin 3 →₀ ℕ)

abbrev real_matrix_finite_family_condition : Type := MvPolynomial projective_monomial_index ℤ

def sum_variables_witt_coordinate_lift (i : Fin 3) : Fin 3 → real_matrix_finite_family_condition := fun j => if j = i then 1 else X (Sum.inl j)

def singular_chart (δ : ℕ) : CommonFormallyEtaleHypersurfaceChart real_matrix_finite_family_condition :=
  ∑ m ∈ Finset.finsuppAntidiag Finset.univ δ, monomial m (X (Sum.inr m))

def indexed_equation_ideal (i : Fin 3) (δ : ℕ) : Ideal real_matrix_finite_family_condition :=
  Ideal.span (insert (eval (sum_variables_witt_coordinate_lift i) (singular_chart δ))
    (Set.range fun j => eval (sum_variables_witt_coordinate_lift i) (pderiv j (singular_chart δ))))

def specialize {R : Type} [CommRing R] (G : CommonFormallyEtaleHypersurfaceChart R) (x : Fin 3 → R) : real_matrix_finite_family_condition →+* R :=
  eval₂Hom (Int.castRingHom R) (Sum.elim x fun m => G.coeff m)

private theorem mem_finsupp_antidiag_iff_degree {δ : ℕ} {m : Fin 3 →₀ ℕ} :
    m ∈ Finset.finsuppAntidiag Finset.univ δ ↔ m.degree = δ := by
  simp [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]

private theorem sum_monomials_of_homogeneous {R : Type} [CommRing R] {δ : ℕ} {P : CommonFormallyEtaleHypersurfaceChart R}
    (hP : P.IsHomogeneous δ) :
    ∑ m ∈ Finset.finsuppAntidiag Finset.univ δ, monomial m (P.coeff m) = P := by
  conv_rhs => rw [P.as_sum]
  symm
  apply Finset.sum_subset
  · intro m hm
    rw [mem_finsupp_antidiag_iff_degree]
    by_contra h
    exact (mem_support_iff.mp hm) (hP.coeff_eq_zero h)
  · intro m _ hm
    rw [notMem_support_iff.mp hm, monomial_zero]

private theorem map_singular_chart {R : Type} [CommRing R] {δ : ℕ} (φ : real_matrix_finite_family_condition →+* R) {P : CommonFormallyEtaleHypersurfaceChart R}
    (hP : P.IsHomogeneous δ) (hφ : ∀ m, m.degree = δ → φ (X (Sum.inr m)) = P.coeff m) :
    map φ (singular_chart δ) = P := by
  conv_rhs => rw [← sum_monomials_of_homogeneous hP]
  simp only [singular_chart, map_sum, map_monomial]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [hφ m (mem_finsupp_antidiag_iff_degree.mp hm)]

private theorem coeff_singular_chart {δ : ℕ} {m : Fin 3 →₀ ℕ} (hm : m.degree = δ) :
    (singular_chart δ).coeff m = X (Sum.inr m) := by
  classical
  rw [singular_chart, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  simp [mem_finsupp_antidiag_iff_degree.mpr hm]

private theorem map_eval_1 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (x : Fin 3 → R)
    (p : CommonFormallyEtaleHypersurfaceChart R) : φ (eval x p) = eval (φ ∘ x) (map φ p) := by
  rw [eval_map]
  show φ (eval₂ (RingHom.id R) x p) = _
  rw [eval₂_comp_left, RingHom.comp_id]

theorem specialize_singular_chart {R : Type} [CommRing R] {δ : ℕ} {G : CommonFormallyEtaleHypersurfaceChart R} (x : Fin 3 → R)
    (hG : G.IsHomogeneous δ) : map (specialize G x) (singular_chart δ) = G :=
  map_singular_chart _ hG fun m _ => by simp [specialize]

theorem specialize_eval_lift {R : Type} [CommRing R] {i : Fin 3} (G : CommonFormallyEtaleHypersurfaceChart R) {x : Fin 3 → R}
    (hx : x i = 1) (p : CommonFormallyEtaleHypersurfaceChart real_matrix_finite_family_condition) :
    specialize G x (eval (sum_variables_witt_coordinate_lift i) p) = eval x (map (specialize G x) p) := by
  have hc : specialize G x ∘ sum_variables_witt_coordinate_lift i = x := by
    funext j
    by_cases h : j = i
    · subst h; simp [sum_variables_witt_coordinate_lift, hx]
    · simp [sum_variables_witt_coordinate_lift, h, specialize]
  rw [map_eval_1, hc]

def exists_arithmetic_threshold (i : Fin 3) (δ : ℕ) : real_matrix_finite_family_condition →+* real_matrix_finite_family_condition :=
  eval₂Hom (Int.castRingHom real_matrix_finite_family_condition) (Sum.elim (fun j => X (Sum.inl j))
    fun m => X (Sum.inr m) - (restrict_series_degree i δ (singular_chart δ) (sum_variables_witt_coordinate_lift i)).coeff m)

theorem singular_chart_is_homogeneous (δ : ℕ) : (singular_chart δ).IsHomogeneous δ :=
  IsHomogeneous.sum _ _ _ fun _ hm => isHomogeneous_monomial _ (mem_finsupp_antidiag_iff_degree.mp hm)

theorem map_singular_chart_1 (i : Fin 3) {δ : ℕ} (hδ : 1 ≤ δ) :
    map (exists_arithmetic_threshold i δ) (singular_chart δ) = singular_chart δ - restrict_series_degree i δ (singular_chart δ) (sum_variables_witt_coordinate_lift i) :=
  map_singular_chart _ ((singular_chart_is_homogeneous δ).sub (restrict_series_degree_is_homogeneous i _ _ hδ)) fun m hm => by
    simp [exists_arithmetic_threshold, coeff_singular_chart hm]

theorem chart_map_fixes_coordinate (i j : Fin 3) (δ : ℕ) : exists_arithmetic_threshold i δ (sum_variables_witt_coordinate_lift i j) = sum_variables_witt_coordinate_lift i j := by
  by_cases h : j = i
  · simp [sum_variables_witt_coordinate_lift, h]
  · simp only [sum_variables_witt_coordinate_lift, h, ↓reduceIte, exists_arithmetic_threshold, coe_eval₂Hom, eval₂_X, Sum.elim_inl]

private theorem chart_map_comp_coordinates (i : Fin 3) (δ : ℕ) : exists_arithmetic_threshold i δ ∘ sum_variables_witt_coordinate_lift i = sum_variables_witt_coordinate_lift i := by
  funext j
  exact chart_map_fixes_coordinate i j δ

private theorem chart_coeff_mem_ideal (i : Fin 3) (δ : ℕ) (m : Fin 3 →₀ ℕ) :
    (restrict_series_degree i δ (singular_chart δ) (sum_variables_witt_coordinate_lift i)).coeff m ∈ indexed_equation_ideal i δ := by
  have log_height_add_le_of_finrank_le : ∀ p q : CommonFormallyEtaleHypersurfaceChart real_matrix_finite_family_condition, (p + q).coeff m = p.coeff m + q.coeff m := fun p q => by simp
  rw [restrict_series_degree, log_height_add_le_of_finrank_le, coeff_sum]
  refine Ideal.add_mem _ ?_ (Ideal.sum_mem _ fun j _ => ?_)
  · rw [coeff_C_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _))
  · rw [coeff_C_mul]
    exact Ideal.mul_mem_right _ _
      (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨j, rfl⟩))

theorem sub_truncation_mem_ideal (i : Fin 3) (δ : ℕ) (p : real_matrix_finite_family_condition) : p - exists_arithmetic_threshold i δ p ∈ indexed_equation_ideal i δ := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [exists_arithmetic_threshold]
  | add p q hp hq =>
    rw [map_add, add_sub_add_comm]
    exact Ideal.add_mem _ hp hq
  | mul_X p v hp =>
    rw [map_mul, show p * X v - exists_arithmetic_threshold i δ p * exists_arithmetic_threshold i δ (X v) =
      (p - exists_arithmetic_threshold i δ p) * X v + exists_arithmetic_threshold i δ p * (X v - exists_arithmetic_threshold i δ (X v)) by ring]
    refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ ?_)
    rcases v with j | m
    · simp [exists_arithmetic_threshold]
    · simpa [exists_arithmetic_threshold] using chart_coeff_mem_ideal i δ m

theorem second_partial_singular_chart_eval {i j k : Fin 3} {δ : ℕ} (hδ : 1 ≤ δ) (hj : j ≠ i) (hk : k ≠ i) :
    exists_arithmetic_threshold i δ (eval (sum_variables_witt_coordinate_lift i) (pderiv j (pderiv k (singular_chart δ)))) =
      eval (sum_variables_witt_coordinate_lift i) (pderiv j (pderiv k (singular_chart δ))) := by
  rw [map_eval_1, chart_map_comp_coordinates, ← pderiv_map, ← pderiv_map, map_singular_chart_1 i hδ, map_sub, map_sub,
    second_partial_restriction_eq_zero δ _ _ hj hk, sub_zero]

theorem chart_invariant_eq_zero {i : Fin 3} {δ : ℕ} {Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ} (hδ : 1 ≤ δ)
    (hΔ : ternary_form_condition δ Δ) : exists_arithmetic_threshold i δ (value_1 Δ (singular_chart δ)) = 0 := by
  rw [← value_map_of_derivation_compatibility, map_singular_chart_1 i hδ]
  have hp : sum_variables_witt_coordinate_lift i i = 1 := by simp [sum_variables_witt_coordinate_lift]
  exact homogeneous_singular_point_condition hΔ _ (sum_variables_witt_coordinate_lift i) i
    ((singular_chart_is_homogeneous δ).sub (restrict_series_degree_is_homogeneous i _ _ hδ)) hp
    (eval_sub_restriction_eq_zero δ _ hp) fun k hk => eval_pderiv_sub_restriction_eq_zero δ _ hp hk

private def singular_etale_chart_1 (i : Fin 3) (δ : ℕ) : CommonFormallyEtaleHypersurfaceChart ℤ := X i ^ (δ - 2) * (X (i + 1) ^ 2 + X (i + 2) ^ 2)

theorem chart_second_partial_identity (i : Fin 3) {δ : ℕ} (hδ : 2 ≤ δ) :
    eval (sum_variables_witt_coordinate_lift i) (pderiv (i + 1) (pderiv (i + 1) (singular_chart δ))) *
        eval (sum_variables_witt_coordinate_lift i) (pderiv (i + 2) (pderiv (i + 2) (singular_chart δ))) -
      eval (sum_variables_witt_coordinate_lift i) (pderiv (i + 1) (pderiv (i + 2) (singular_chart δ))) *
        eval (sum_variables_witt_coordinate_lift i) (pderiv (i + 2) (pderiv (i + 1) (singular_chart δ))) ≠ 0 := by
  intro h
  let ψ : real_matrix_finite_family_condition →+* ℤ := eval₂Hom (RingHom.id ℤ)
    (Sum.elim (fun _ => 0) fun m => (singular_etale_chart_1 i δ).coeff m)
  have hT : (singular_etale_chart_1 i δ).IsHomogeneous δ := by
    have h2 : δ = (δ - 2) + 2 := by omega
    rw [singular_etale_chart_1]; conv_rhs => rw [h2]
    exact ((isHomogeneous_X_pow _ _).mul
      (((isHomogeneous_X_pow _ _)).add (isHomogeneous_X_pow _ _)))
  have is_unit_of_matrix_base_change : map ψ (singular_chart δ) = singular_etale_chart_1 i δ := map_singular_chart ψ hT fun m _ => by simp [ψ]
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ψ ∘ sum_variables_witt_coordinate_lift i = fun j => if j = i then 1 else 0 := by
    funext j; by_cases hj : j = i
    · simp [sum_variables_witt_coordinate_lift, hj]
    · simp [sum_variables_witt_coordinate_lift, hj, ψ]
  have key : ∀ j k, ψ (eval (sum_variables_witt_coordinate_lift i) (pderiv j (pderiv k (singular_chart δ)))) =
      eval (fun l => if l = i then 1 else 0) (pderiv j (pderiv k (singular_etale_chart_1 i δ))) := by
    intro j k
    rw [map_eval_1, exists_ad_nilpotent_eigenvector_of_row_pairings, ← pderiv_map, ← pderiv_map, is_unit_of_matrix_base_change]
  have e := congrArg ψ h
  rw [map_sub, map_mul, map_mul, key, key, key, key, map_zero] at e
  have h1 : i + 1 ≠ i := by fin_cases i <;> decide
  have h2 : i + 2 ≠ i := by fin_cases i <;> decide
  have h12 : i + 1 ≠ i + 2 := by fin_cases i <;> decide
  simp [singular_etale_chart_1, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X, h1, h2, h12,
    h1.symm, h2.symm, h12.symm] at e

theorem singular_chart_derivative_relation {i : Fin 3} {δ : ℕ} {p : real_matrix_finite_family_condition} (hp : p ∈ indexed_equation_ideal i δ) :
    ∃ (a : real_matrix_finite_family_condition) (b : Fin 3 → real_matrix_finite_family_condition), p = eval (sum_variables_witt_coordinate_lift i) (singular_chart δ) * a +
      ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), eval (sum_variables_witt_coordinate_lift i) (pderiv j (singular_chart δ)) * b j := by
  obtain ⟨a, z, hz, rfl⟩ := Ideal.mem_span_insert.mp hp
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hz
  have hi : sum_variables_witt_coordinate_lift i i = 1 := by simp [sum_variables_witt_coordinate_lift]
  have euler : eval (sum_variables_witt_coordinate_lift i) (pderiv i (singular_chart δ)) + ∑ j ∈ ({i}ᶜ : Finset (Fin 3)),
      sum_variables_witt_coordinate_lift i j * eval (sum_variables_witt_coordinate_lift i) (pderiv j (singular_chart δ)) = δ * eval (sum_variables_witt_coordinate_lift i) (singular_chart δ) := by
    have e := congrArg (eval (sum_variables_witt_coordinate_lift i)) (singular_chart_is_homogeneous δ).sum_X_mul_pderiv
    rw [map_sum, Fintype.sum_eq_add_sum_compl i, map_nsmul, nsmul_eq_mul] at e
    simp only [map_mul, eval_X, hi, one_mul] at e
    exact e
  refine ⟨a + c i * δ, fun j => c j - c i * sum_variables_witt_coordinate_lift i j, ?_⟩
  have hs : ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), eval (sum_variables_witt_coordinate_lift i) (pderiv j (singular_chart δ)) *
      (c j - c i * sum_variables_witt_coordinate_lift i j) = ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), c j * eval (sum_variables_witt_coordinate_lift i) (pderiv j (singular_chart δ)) -
      c i * ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), sum_variables_witt_coordinate_lift i j * eval (sum_variables_witt_coordinate_lift i) (pderiv j (singular_chart δ)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [Fintype.sum_eq_add_sum_compl i, hs]
  linear_combination (c i) * euler

end PolynomialEvaluation

end w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1
