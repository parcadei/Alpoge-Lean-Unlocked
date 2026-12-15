import Mathlib
import P.WittMatrixEstimate_M56801
import P.WeightedAuxiliaryEvaluation_M70358
import P.AevalNeZeroOfIndependentVars_M93317

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.X.ModularValuationData

open MvPolynomial residue_matrix_condition_6.E residue_matrix_condition_6.G

theorem exists_minor_with_bounded_coordinates : residue_matrix_condition_6.X.exists_minor_with_bounded_coordinates_1 := by
  intro F _ _ z δ ξ lam m hδ CyclotomicBaseField _ _ η hG w hw is_compatible_lie_extension h_loc_17401 exists_weighted_homogeneous_monic_relation ht h_loc_17350
  classical
  obtain ⟨-, hind, -, -, hfd, hrk, -⟩ := hG
  have trace_bound_of_entry_bounds : Transcendental (cyclotomic_coordinate_field_2 z η) (η w) := ValuedPolynomial_3.transcendental_over_cyclotomic_coordinates z η w hw hind
  have hfr : Module.finrank (IntermediateField.adjoin (cyclotomic_coordinate_field_2 z η) {η w}) CyclotomicBaseField ≤ δ ^ 10 := by
    rw [ValuedPolynomial_3.cyclotomic_coordinate_finrank_eq z η w hw]
    simpa [lie_representation_of_adjoint_generation] using hrk
  have hfin : FiniteDimensional (IntermediateField.adjoin (cyclotomic_coordinate_field_2 z η) {η w}) CyclotomicBaseField := by
    apply FiniteDimensional.of_finrank_pos
    rw [ValuedPolynomial_3.cyclotomic_coordinate_finrank_eq z η w hw]
    exact Module.finrank_pos
  have h_mem_558 : is_compatible_lie_extension.vars ⊆ digit_indices z := by
    intro i hi
    have h1 := h_loc_17401.1.1 hi
    simp only [rank_preserving_evaluation_bound, digit_indices, Finset.mem_filter, Finset.mem_univ, true_and] at h1 ⊢
    have h2 : i.val ≤ w.val := h1
    omega
  have h_ne_zero_1062 : is_compatible_lie_extension ≠ 0 := by
    intro h
    apply h_loc_17401.1.2
    rw [h]
    simp
  set N := aeval (ValuedPolynomial_3.cyclotomic_coordinate_polynomials z η w) is_compatible_lie_extension with hN
  have h_loc_388 : Polynomial.aeval (η w) N = aeval η is_compatible_lie_extension := ValuedPolynomial_3.aeval_cyclotomic_substitution z η w hw is_compatible_lie_extension h_mem_558
  have hNe : aeval η is_compatible_lie_extension ≠ 0 := ValuedPolynomial_3.aeval_ne_zero_of_independent_vars z η hind is_compatible_lie_extension h_mem_558 h_ne_zero_1062
  have lie_103 : N ≠ 0 := by
    intro h
    apply hNe
    rw [← h_loc_388, h, map_zero]
  have h_loc_1758 : N.natDegree ≤ δ ^ 14 := (ValuedPolynomial_3.nat_degree_cyclotomic_substitution_le z η w is_compatible_lie_extension).trans exists_weighted_homogeneous_monic_relation
  let ι := {nu : AddValuation CyclotomicBaseField (WithTop ℤ) //
    (∃ π, uniformizer_condition_2 (κ := cyclotomic_coordinate_field_2 z η) (η w) nu π) ∧ 0 < nu (aeval η is_compatible_lie_extension)}
  have hbound : ∀ s : Finset ι, s.card ≤ δ ^ 24 := by
    intro s
    have h := intermediate_field_valuation_criterion_2 (cyclotomic_coordinate_field_2 z η) CyclotomicBaseField (η w) trace_bound_of_entry_bounds hfin N (δ ^ 10) (δ ^ 14) lie_103 h_loc_1758 hfr s
      (fun j => j.1.1) (fun j => j.1.2.1.choose) (fun a b h => Subtype.ext (Subtype.ext h))
      (fun j => j.1.2.1.choose_spec) (fun j => by rw [h_loc_388]; exact j.1.2.2)
    rw [Fintype.card_coe] at h
    calc s.card ≤ δ ^ 14 * δ ^ 10 := h
      _ = δ ^ 24 := by ring
  have hfinite : Finite ι := by
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq ι (δ ^ 24 + 1)
    have := hbound s
    omega
  have : Fintype ι := Fintype.ofFinite ι
  have h_le_1564 : Fintype.card ι ≤ δ ^ 24 := by simpa using hbound Finset.univ
  set x : Fin 10 → CyclotomicBaseField := fun i => aeval η (lam i) with hx
  have exi_115 : ∀ P : MvPolynomial (Fin 10) ℤ, aeval η (bind₁ lam P) = aeval x P := fun P => by
    rw [aeval_bind₁]
  have htx : cyclotomic_polynomial_value lam η = aeval x local_scale_system := by simp [cyclotomic_polynomial_value, cyclotomic_coordinate_vector, cyclotomic_coordinate_map, local_scale_system, fin_five_int_polynomial_family, integral_coordinate_polynomial, hx]
  have log_height_nat_cast_le_finrank_mul : ∀ j : ι, ∀ r : ℕ, r ≠ 0 → j.1 (r : CyclotomicBaseField) = 0 := by
    intro j r hr
    obtain ⟨π, hπ⟩ := j.2.1
    have h := hπ.1 (r : cyclotomic_coordinate_field_2 z η) (by exact_mod_cast hr)
    simpa using h
  obtain ⟨c, hc, height_cons_one_le_sum, nor_101⟩ := finite_valuation_polynomial_bound_2 CyclotomicBaseField ι (fun j => j.1) log_height_nat_cast_le_finrank_mul x (valuation_degree_cutoff δ)
    (by rw [← htx]; exact ht) (by
      intro j hj
      obtain ⟨π, hπ⟩ := j.2.1
      obtain ⟨i, hi, hgi⟩ := h_loc_17350 j.1 π hπ (by rw [htx]; exact hj)
      refine ⟨i, hi, ?_⟩
      rw [AddValuation.map_div, log_height_nat_cast_le_finrank_mul j _ (Nat.factorial_ne_zero _), sub_zero, exi_115] at hgi
      exact hgi)
  refine ⟨c, hc.trans (by omega), by rw [exi_115]; exact height_cons_one_le_sum, ?_⟩
  intro nu π hπ hpos
  obtain ⟨h1, h2⟩ := nor_101 ⟨nu, ⟨π, hπ⟩, hpos⟩
  simp only [exi_115, htx]
  exact ⟨h1, h2⟩

end residue_matrix_condition_6.X.ModularValuationData

namespace residue_matrix_condition_6.X

theorem exists_minor_bounded_coordinates : exists_minor_with_bounded_coordinates_1 := ModularValuationData.exists_minor_with_bounded_coordinates

end residue_matrix_condition_6.X
