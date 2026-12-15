import P.BinaryFormShearLaws_M99866

noncomputable section
namespace w_arith.ridout_form_condition
open MvPolynomial

namespace has_bounded_height_point

theorem bivariate_specialization_eq_sum {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) :
    bivariate_specialization G = ∑ m ∈ G.support, Polynomial.C (G.coeff m) * Polynomial.X ^ (m 1) := by
  rw [bivariate_specialization, aeval_def, eval₂_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [Fin.prod_univ_two]

theorem specialization_coeff_eq_fiber_sum {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) (i : ℕ) :
    (bivariate_specialization G).coeff i = ∑ m ∈ G.support, if m 1 = i then G.coeff m else 0 := by
  rw [bivariate_specialization_eq_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with h₁ h₂ h₂ <;> first | rfl | (exfalso; omega)

theorem binary_exponent_decomposition {q : ℕ} (m : Fin 2 →₀ ℕ) (h : m 0 + m 1 = q) :
    m = Finsupp.single 0 (q - m 1) + Finsupp.single 1 (m 1) := by
  ext j
  fin_cases j
  · simp; omega
  · simp

theorem bivariate_specialization_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (G : MvPolynomial (Fin 2) R) :
    bivariate_specialization (map f G) = (bivariate_specialization G).map f := by
  rw [bivariate_specialization, bivariate_specialization, aeval_def, aeval_def, eval₂_map, ← Polynomial.coe_mapRingHom, hom_eval₂]
  congr 1
  · ext a
    simp
  · funext j
    fin_cases j <;> simp

end has_bounded_height_point

open has_bounded_height_point in
theorem bounded_height_point_exists : has_bounded_height_point := by
  intro R _ q G hG
  refine ⟨fun i => ?_, fun S _ f => bivariate_specialization_map f G⟩
  have exists_weighted_homogeneous_monic_relation : ∀ m ∈ G.support, m 0 + m 1 = q := fun m hm => by
    have := hG (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
  rw [specialization_coeff_eq_fiber_sum]
  split_ifs with hi
  · have key : ∀ m ∈ G.support, (if m 1 = i then G.coeff m else 0) =
        if Finsupp.single 0 (q - i) + Finsupp.single 1 i = m then G.coeff m else 0 := fun m hm => by
      refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
      · rw [binary_exponent_decomposition m (exists_weighted_homogeneous_monic_relation m hm), h]
      · simp [← h]
    rw [Finset.sum_congr rfl key, Finset.sum_ite_eq]
    split_ifs with hmem
    · rfl
    · exact (notMem_support_iff.mp hmem).symm
  · refine Finset.sum_eq_zero fun m hm => ?_
    have := exists_weighted_homogeneous_monic_relation m hm
    simp [show m 1 ≠ i by omega]

end w_arith.ridout_form_condition
