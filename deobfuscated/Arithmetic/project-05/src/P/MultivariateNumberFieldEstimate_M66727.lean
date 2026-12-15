module
public import P.NumberFieldExtensionCondition_M22139

@[expose] public section

namespace w_arith.V.SchemeSetting_1

open MvPolynomial

private theorem exists_finset_span_eq_1 {R : Type*} [CommRing R] [IsNoetherianRing R]
    (S : Set R) : ∃ T : Finset R, ↑T ⊆ S ∧ Ideal.span S = Ideal.span (T : Set R) :=
  (Submodule.fg_span_iff_fg_span_finset_subset S).1 (IsNoetherian.noetherian _)

private theorem exists_homogeneous_generators {σ : Type*} {P : MvPolynomial σ ℤ → Prop}
    (T : Finset (MvPolynomial σ ℤ)) (hT : ∀ G ∈ T, ∃ e, G.IsHomogeneous e ∧ P G) :
    ∃ (r : ℕ) (g : Fin r → MvPolynomial σ ℤ) (deg : Fin r → ℕ),
      (∀ j, (g j).IsHomogeneous (deg j)) ∧ (∀ j, P (g j)) ∧ Set.range g = (T : Set _) := by
  refine ⟨T.card, fun j => (T.equivFin.symm j : MvPolynomial σ ℤ),
    fun j => Classical.choose (hT _ (T.equivFin.symm j).2),
    fun j => (Classical.choose_spec (hT _ (T.equivFin.symm j).2)).1,
    fun j => (Classical.choose_spec (hT _ (T.equivFin.symm j).2)).2, ?_⟩
  ext G
  constructor
  · rintro ⟨j, rfl⟩
    exact (T.equivFin.symm j).2
  · intro hG
    exact ⟨T.equivFin ⟨G, hG⟩, by simp⟩

theorem multivariate_number_field_estimate : homogeneous_ideal_sheaf_generators := by
  intro k _ _ V D θ
  obtain ⟨T, hTS, hlo_136⟩ := exists_finset_span_eq_1
    {G : MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ |
      ∃ e, G.IsHomogeneous e ∧ V.ideal_sheaf_polynomial_condition θ D G}
  obtain ⟨r, g, deg, hhom, h_mem_816, hrange⟩ :=
    exists_homogeneous_generators (P := V.ideal_sheaf_polynomial_condition θ D) T fun G hG => hTS hG
  refine ⟨r, g, deg, hhom, h_mem_816, fun G e hG wed_100 => ?_⟩
  rw [hrange, ← hlo_136]
  exact Ideal.subset_span ⟨e, hG, wed_100⟩

end w_arith.V.SchemeSetting_1
