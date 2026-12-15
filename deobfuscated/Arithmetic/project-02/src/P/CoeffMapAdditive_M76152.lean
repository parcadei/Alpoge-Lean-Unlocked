import P.ExistsColumnChoiceForDetProduct_M90629
import P.ModelLiftingPrinciples_M43019

noncomputable section

namespace w_arith.ValuedFieldExtensions_1

open w_arith.V.SchemeSetting_1

namespace polynomial_specialization_holds

open MvPolynomial

variable {L : Type} [Field L] {N : ℕ}

def map_additive_coeffs (ψ : L →+ L) (P : MvPolynomial (Fin N) L) : MvPolynomial (Fin N) L :=
  ∑ d ∈ P.support, monomial d (ψ (P.coeff d))

theorem coeff_map_additive (ψ : L →+ L) (P : MvPolynomial (Fin N) L) (d : Fin N →₀ ℕ) :
    (map_additive_coeffs ψ P).coeff d = ψ (P.coeff d) := by
  classical
  simp only [map_additive_coeffs, coeff_sum, coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
  by_cases h : P.coeff d = 0 <;> simp [h]

theorem map_additive_coeffs_sum (ψ : L →+ L) {ι : Type} (s : Finset ι)
    (f : ι → MvPolynomial (Fin N) L) :
    map_additive_coeffs ψ (∑ i ∈ s, f i) = ∑ i ∈ s, map_additive_coeffs ψ (f i) := by
  ext d
  simp only [coeff_map_additive, coeff_sum, map_sum]

theorem map_additive_coeffs_mul_right (ψ : L →+ L) (S : Set L) (hψ : ∀ c a, a ∈ S → ψ (c * a) = ψ c * a)
    (P g : MvPolynomial (Fin N) L) (hg : ∀ d, g.coeff d ∈ S) :
    map_additive_coeffs ψ (P * g) = map_additive_coeffs ψ P * g := by
  ext d
  rw [coeff_map_additive, coeff_mul, coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [coeff_map_additive, hψ _ _ (hg _)]

end polynomial_specialization_holds

theorem polynomial_specialization_holds : finite_descent_of_polynomial_relations := by
  intro L K _ _ _ N x
  classical
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian
    (RingHom.ker (MvPolynomial.aeval x : MvPolynomial (Fin N) L →ₐ[L] K))
  refine ⟨s.biUnion fun g => g.support.image g.coeff, ?_⟩
  intro F _ _ hA φ G G' hG' hG
  let ψ : L →+ L := (algebraMap F L).toAddMonoidHom.comp φ.toAddMonoidHom
  have hψ : ∀ c a, a ∈ Set.range (algebraMap F L) → ψ (c * a) = ψ c * a := by
    rintro c _ ⟨a, rfl⟩
    have h1 : c * algebraMap F L a = a • c := by rw [Algebra.smul_def, mul_comm]
    simp only [ψ, AddMonoidHom.coe_comp, Function.comp_apply, RingHom.toAddMonoidHom_eq_coe,
      AddMonoidHom.coe_coe, LinearMap.toAddMonoidHom_coe, h1, map_smul, smul_eq_mul, map_mul]
    ring
  have is_unit_of_matrix_base_change : MvPolynomial.map (algebraMap F L) G' = polynomial_specialization_holds.map_additive_coeffs ψ G := by
    ext d
    rw [MvPolynomial.coeff_map, polynomial_specialization_holds.coeff_map_additive, hG']
    rfl
  have hmem : G ∈ Submodule.span (MvPolynomial (Fin N) L) (s : Set _) := by
    rw [hs]; exact (RingHom.mem_ker).2 hG
  obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.1 hmem
  rw [is_unit_of_matrix_base_change, ← hc, polynomial_specialization_holds.map_additive_coeffs_sum, map_sum]
  refine Finset.sum_eq_zero fun g hg => ?_
  have co_mul_vec_eq_map_of_real_mul_vec : ∀ d, g.coeff d ∈ Set.range (algebraMap F L) := by
    intro d
    by_cases h0 : g.coeff d = 0
    · exact ⟨0, by rw [h0, map_zero]⟩
    · exact hA _ (Finset.mem_biUnion.2 ⟨g, hg, Finset.mem_image.2
        ⟨d, (MvPolynomial.mem_support_iff).2 h0, rfl⟩⟩)
  have hg0 : MvPolynomial.aeval x g = 0 := by
    have h : g ∈ Submodule.span (MvPolynomial (Fin N) L) (s : Set _) := Submodule.subset_span hg
    rw [hs] at h
    exact (RingHom.mem_ker).1 h
  rw [smul_eq_mul, polynomial_specialization_holds.map_additive_coeffs_mul_right ψ _ hψ _ _ co_mul_vec_eq_map_of_real_mul_vec, map_mul, hg0, mul_zero]

end w_arith.ValuedFieldExtensions_1
