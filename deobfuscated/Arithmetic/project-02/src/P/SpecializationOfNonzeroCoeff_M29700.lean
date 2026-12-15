module
public import P.HeightAlgebraMap_M68954
public import P.ExtensionBoundOfAnnihilatingPolynomial_M97108

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.number_field_valuation_bound_8
open NumberField Height Module MvPolynomial w_arith.V.EffectiveForm_1

namespace OrderedRootData

theorem specialization_of_nonzero_coeff {F E : Type} [Field F] [Field E] [Algebra F E] (F₁ : IntermediateField F E) {κ : Type}
    (t : κ → F₁) {directional_data_of_sequence : ℕ} (x : E) (R : Polynomial (MvPolynomial κ ℤ)) (hRb : height_polynomial_bound directional_data_of_sequence R)
    (h_loc_23653 : ∃ k, aeval t (R.coeff k) ≠ 0) (h_loc_23339 : R.eval₂ (aeval fun q => (t q : E)).toRingHom x = 0) :
    ∃ p : Polynomial F₁, p ≠ 0 ∧ p.natDegree ≤ directional_data_of_sequence ∧ Polynomial.aeval x p = 0 := by
  obtain ⟨k, hk⟩ := h_loc_23653
  refine ⟨R.map (aeval t).toRingHom, fun h0 => hk ?_, Polynomial.natDegree_map_le.trans hRb.1, ?_⟩
  · have h := congrArg (fun p => Polynomial.coeff p k) h0
    simpa [Polynomial.coeff_map] using h
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have e1 : (algebraMap F₁ E).comp (aeval (R := ℤ) t).toRingHom = (aeval fun q => (t q : E)).toRingHom := by
      refine RingHom.ext fun p => ?_
      show algebraMap F₁ E (aeval t p) = aeval (fun q => (t q : E)) p
      rw [← aeval_algebraMap_apply]
      rfl
    rw [e1]
    exact h_loc_23339

end OrderedRootData

theorem monomial_family_arithmetic_bound {G : ℕ → ℕ} (h_loc_1282 : Lang_1.specialized_root_height_bound G) {F E : Type} [Field F] [NumberField F] [Field E]
    [Algebra F E] (F₁ : IntermediateField F E) [NumberField F₁] {κ : Type} [Fintype κ] (t : κ → F₁) {r directional_data_of_sequence : ℕ}
    (e : Fin (r + 1) → E) (R : Fin (r + 1) → Polynomial (MvPolynomial κ ℤ)) (hRb : ∀ l, height_polynomial_bound directional_data_of_sequence (R l))
    (h_loc_23653 : ∀ l, ∃ k, aeval t ((R l).coeff k) ≠ 0)
    (h_loc_23339 : ∀ l, (R l).eval₂ (aeval fun q => (t q : E)).toRingHom (e l) = 0) :
    ∃ (F' : IntermediateField F E) (_ : NumberField F') (y : Fin (r + 1) → F'), (∀ l, (y l : E) = e l) ∧
      finrank F F' ≤ finrank F F₁ * directional_data_of_sequence ^ (r + 1) ∧
      logHeight y ≤ finrank ℚ F' * ((r + 1) * (G directional_data_of_sequence * (1 + ∑ q, AbcStatement_1.ht (t q)))) := by
  classical
  obtain ⟨F', hF', hle, hmem, exists_weighted_homogeneous_monic_relation⟩ := extension_bound_of_annihilating_polynomials F₁ e (fun _ => directional_data_of_sequence) fun l =>
    OrderedRootData.specialization_of_nonzero_coeff F₁ t (e l) (R l) (hRb l) (h_loc_23653 l) (h_loc_23339 l)
  have := hF'
  let _ : Algebra F₁ F' := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  let y : Fin (r + 1) → F' := fun l => ⟨e l, hmem l⟩
  let w : κ → F' := fun q => algebraMap F₁ F' (t q)
  have hw : ∀ c : MvPolynomial κ ℤ, aeval w c = algebraMap F₁ F' (aeval t c) := fun c =>
    aeval_algebraMap_apply _ _ _
  have h_loc_19600 : ∀ l, AbcStatement_1.ht (y l) ≤ G directional_data_of_sequence * (1 + ∑ q, AbcStatement_1.ht (t q)) := by
    intro l
    have h := h_loc_1282 directional_data_of_sequence F' κ w (y l) (R l) (hRb l) ?_ ?_
    · simpa only [w, growth_duality_local_valuation_bound.height_algebra_map] using h
    · obtain ⟨k, hk⟩ := h_loc_23653 l
      exact ⟨k, by rw [hw]; exact (map_ne_zero _).2 hk⟩
    · apply (algebraMap F' E).injective
      rw [Polynomial.hom_eval₂, map_zero]
      have e1 : (algebraMap F' E).comp (aeval (R := ℤ) w).toRingHom = (aeval fun q => (t q : E)).toRingHom := by
        refine RingHom.ext fun p => ?_
        show algebraMap F' E (aeval w p) = aeval (fun q => (t q : E)) p
        rw [← aeval_algebraMap_apply]
        rfl
      rw [e1]
      exact h_loc_23339 l
  refine ⟨F', hF', y, fun l => rfl, ?_, ?_⟩
  · simpa [Finset.prod_const] using exists_weighted_homogeneous_monic_relation
  · calc logHeight y ≤ finrank ℚ F' * ∑ l, AbcStatement_1.ht (y l) := growth_duality_local_valuation_bound.log_height_le_sum_heights y
      _ ≤ finrank ℚ F' * ((r + 1) * (G directional_data_of_sequence * (1 + ∑ q, AbcStatement_1.ht (t q)))) := by
        gcongr
        calc ∑ l, AbcStatement_1.ht (y l) ≤ ∑ _l : Fin (r + 1), (G directional_data_of_sequence * (1 + ∑ q, AbcStatement_1.ht (t q)) : ℝ) :=
              Finset.sum_le_sum fun l _ => h_loc_19600 l
          _ = _ := by simp

end Corollaries_1.LogCotangent_1.number_field_valuation_bound_8
