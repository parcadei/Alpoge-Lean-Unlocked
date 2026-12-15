module
public import P.HomogeneousKernelPresentationCondition_M15964

public section

namespace w_arith.AbelianHeights_1.curve_open_pair_data

open MvPolynomial GradedFreeComplex

variable {ι B : Type*} [CommRing B]

private lemma support_sum_subset_union {κ : Type*} {s : Finset κ}
    {g : κ → polynomial_algebra_2 ι B} {a : ι → ℤ} (ha : a ∈ (∑ l ∈ s, g l).coeff.support) :
    ∃ l ∈ s, a ∈ (g l).coeff.support := by
  classical
  rw [AddMonoidAlgebra.coeff_sum] at ha
  simpa using Finsupp.support_finsetSum ha

private lemma exists_exponent_of_mem_support {p : MvPolynomial ι B}
    {a : ι → ℤ} (ha : a ∈ (polynomial_ring_hom ι B p).coeff.support) :
    ∃ e ∈ p.support, exponent_to_int ι e = a := by
  classical
  simpa [polynomial_ring_hom] using Finsupp.mapDomain_support ha

private lemma support_product_exponent_decomposition {p : MvPolynomial ι B} {f : polynomial_algebra_2 ι B}
    {a : ι → ℤ} (ha : a ∈ (polynomial_ring_hom ι B p * f).coeff.support) :
    ∃ e ∈ p.support, ∃ b ∈ f.coeff.support, exponent_to_int ι e + b = a := by
  classical
  obtain ⟨c, hc, b, hb, rfl⟩ := Finset.mem_add.1 (AddMonoidAlgebra.support_coeff_mul_subset _ _ ha)
  obtain ⟨e, he, rfl⟩ := exists_exponent_of_mem_support hc
  exact ⟨e, he, b, hb, rfl⟩

private lemma supported_on_variables_polynomial_mul {J : Finset ι} (p : MvPolynomial ι B) {f : polynomial_algebra_2 ι B}
    (hf : supported_on_variables J f) : supported_on_variables J (polynomial_ring_hom ι B p * f) := by
  intro a ha i hi
  obtain ⟨e, -, b, hb, rfl⟩ := support_product_exponent_decomposition ha
  exact add_nonneg (Int.natCast_nonneg (e i)) (hf b hb i hi)

private lemma homogeneous_polynomial_mul [Fintype ι] {p : MvPolynomial ι B} {n : ℕ}
    (hp : p.IsHomogeneous n) {f : polynomial_algebra_2 ι B} {d : ℤ} (hf : is_homogeneous_degree d f) :
    is_homogeneous_degree (n + d) (polynomial_ring_hom ι B p * f) := by
  intro a ha
  obtain ⟨e, he, b, hb, rfl⟩ := support_product_exponent_decomposition ha
  have hn : ∑ i, e i = n := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact hp (mem_support_iff.1 he)
  simp only [Pi.add_apply, Finset.sum_add_distrib, hf b hb, ← hn]
  simp [exponent_to_int]

namespace GradedFreeComplex

variable (C : GradedFreeComplex ι B)

private lemma graded_boundary_apply (j : ℕ) (c : Finset ι → Fin (C.rank (j + 1)) → polynomial_algebra_2 ι B)
    (J : Finset ι) (k : Fin (C.rank j)) :
    C.graded_boundary j c J k = ∑ l, polynomial_ring_hom ι B (C.diff j k l) * c J l := by
  simp [graded_boundary, Matrix.mulVec, dotProduct]

end GradedFreeComplex

theorem finite_polynomial_family_criterion_1 : differential_preserves_cochain_conditions := by
  intro ι B _ _ _ C j n m c
  refine ⟨fun hc => ⟨fun J blo_104 => hc.card_eq J fun h0 => blo_104 ?_, fun J k => ?_⟩, fun hc J k => ?_⟩
  · simp [graded_boundary, h0]
  · intro a ha i hi
    rw [C.graded_boundary_apply] at ha
    obtain ⟨l, -, hl⟩ := support_sum_subset_union ha
    exact supported_on_variables_polynomial_mul _ (hc.supported_on_of_depends_on J l) a hl i hi
  · intro a ha
    rw [C.graded_boundary_apply] at ha
    obtain ⟨l, -, hl⟩ := support_sum_subset_union ha
    by_cases h0 : C.diff j k l = 0
    · simp [h0] at hl
    obtain ⟨d, hd, hh⟩ := C.homogeneous j k l h0
    have := homogeneous_polynomial_mul hh (hc J l) a hl
    simp only [GradedFreeComplex.polynomial_bound_of_radial_contraction] at this ⊢
    omega

end w_arith.AbelianHeights_1.curve_open_pair_data
