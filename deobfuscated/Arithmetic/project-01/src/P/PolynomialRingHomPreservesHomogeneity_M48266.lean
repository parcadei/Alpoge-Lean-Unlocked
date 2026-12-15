module
public import P.HomogeneousKernelPresentationCondition_M15964
import Mathlib.Algebra.MonoidAlgebra.Grading

public section

noncomputable section

namespace w_arith.AbelianHeights_1.curve_open_pair_data

open GradedFreeComplex DirectSum

variable {ι B : Type*} [Fintype ι] [CommRing B]

private def sum_coordinates_hom (ι : Type*) [Fintype ι] : (ι → ℤ) →+ ℤ where
  toFun a := ∑ i, a i
  map_zero' := by simp
  map_add' _ _ := by simp [Finset.sum_add_distrib]

private lemma mem_grade_iff_homogeneous {m : ℤ} {f : polynomial_algebra_2 ι B} :
    f ∈ AddMonoidAlgebra.gradeBy B (sum_coordinates_hom ι) m ↔ is_homogeneous_degree m f :=
  Iff.rfl

private lemma coeff_decompose_grade (f : polynomial_algebra_2 ι B) (d : ℤ) (a : ι → ℤ) :
    (decompose (AddMonoidAlgebra.gradeBy B (sum_coordinates_hom ι)) f d : polynomial_algebra_2 ι B).coeff a =
      if sum_coordinates_hom ι a = d then f.coeff a else 0 := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg =>
    simp only [decompose_add, add_apply, Submodule.coe_add, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, hf, hg]
    split_ifs <;> simp
  | single b r =>
    rw [AddMonoidAlgebra.GradesBy.decompose_single, of_apply]
    by_cases hb : sum_coordinates_hom ι b = d
    · subst hb
      by_cases hab : b = a
      · subst hab
        simp
      · simp [hab]
    · simp only [hb, dite_false, ZeroMemClass.coe_zero, AddMonoidAlgebra.coeff_zero,
        Finsupp.coe_zero, Pi.zero_apply]
      split_ifs with ha
      · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
        split_ifs with h
        · exact absurd (h ▸ ha) hb
        · rfl
      · rfl

private lemma supported_decompose_grade {J : Finset ι} {f : polynomial_algebra_2 ι B} (hf : supported_on_variables J f) (d : ℤ) :
    supported_on_variables J
      (decompose (AddMonoidAlgebra.gradeBy B (sum_coordinates_hom ι)) f d : polynomial_algebra_2 ι B) := by
  intro a ha
  rw [Finsupp.mem_support_iff, coeff_decompose_grade] at ha
  split_ifs at ha
  · exact hf a (Finsupp.mem_support_iff.2 ha)
  · exact absurd rfl ha

private lemma polynomial_ring_hom_preserves_homogeneity {p : MvPolynomial ι B} {n : ℕ} (hp : p.IsHomogeneous n) :
    is_homogeneous_degree n (polynomial_ring_hom ι B p) := by
  intro a ha
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support ha)
  have hn : (e.degree : ℤ) = n := by
    rw [Finsupp.degree_eq_weight_one]
    exact_mod_cast hp (Finsupp.mem_support_iff.1 he)
  rw [Finsupp.degree_eq_sum] at hn
  simpa [exponent_to_int] using hn

theorem finite_family_result : projective_flatness_condition_1 := by
  intro ι B _ _ C j J m u hu hw
  set 𝒢 := AddMonoidAlgebra.gradeBy B (sum_coordinates_hom ι)
  set D := (C.diff j).map (polynomial_ring_hom ι B)
  have hD : ∀ k l, D k l ∈ 𝒢 (C.twist (j + 1) l - C.twist j k) := by
    intro k l
    by_cases h0 : C.diff j k l = 0
    · simp [D, h0]
    obtain ⟨n, hn, hh⟩ := C.homogeneous j k l h0
    rw [← hn]
    exact polynomial_ring_hom_preserves_homogeneity hh
  refine ⟨fun l => decompose 𝒢 (u l) (C.polynomial_bound_of_radial_contraction (j + 1) m l),
    fun l => supported_decompose_grade (hu l) _, fun l => (decompose 𝒢 (u l) _).2, ?_⟩
  ext k : 1
  have key : ∀ l, (decompose 𝒢 (D k l * u l) (C.polynomial_bound_of_radial_contraction j m k) : polynomial_algebra_2 ι B) =
      D k l * decompose 𝒢 (u l) (C.polynomial_bound_of_radial_contraction (j + 1) m l) := by
    intro l
    have exists_weighted_homogeneous_monic_relation : C.polynomial_bound_of_radial_contraction j m k = (C.twist (j + 1) l - C.twist j k) + C.polynomial_bound_of_radial_contraction (j + 1) m l := by
      simp only [polynomial_bound_of_radial_contraction]
      ring
    rw [exists_weighted_homogeneous_monic_relation, coe_decompose_mul_add_of_left_mem 𝒢 (hD k l)]
  rw [← decompose_of_mem_same 𝒢 (mem_grade_iff_homogeneous.2 (hw k))]
  simp only [Matrix.mulVec, dotProduct, decompose_sum, DirectSum.sum_apply,
    Submodule.coe_sum, key]

end w_arith.AbelianHeights_1.curve_open_pair_data
