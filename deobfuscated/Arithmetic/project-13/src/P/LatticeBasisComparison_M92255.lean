import P.DetEqOneOfNormalized_M64966

noncomputable section
namespace w_arith.AllDegreesForm_1
open NumberField NumberField.mixedEmbedding Module
open scoped Classical nonZeroDivisors

variable {F : Type} [Field F] [NumberField F]

theorem lattice_basis_comparison {M E : Type} [AddCommGroup M] [AddCommGroup E]
    [Module ℝ E] {n : ℕ}
    (ψ : M →+ E) (hψ : Function.Injective ψ) (v : Basis (Fin n) ℤ M)
    (wed_100 : LinearIndependent ℝ (ψ ∘ v))
    (b' : Fin n → E) (hlo_136 : Submodule.span ℤ (Set.range b') =
        Submodule.span ℤ (Set.range (ψ ∘ v))) :
    ∃ e : Basis (Fin n) ℤ M, ∀ j, ψ (e j) = b' j := by
  have hR : Submodule.span ℝ (Set.range b') = Submodule.span ℝ (Set.range (ψ ∘ v)) := by
    rw [← Submodule.span_span_of_tower ℤ ℝ (Set.range b'), hlo_136, Submodule.span_span_of_tower]
  have hb : LinearIndependent ℝ b' := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, hR, ← Set.finrank]
    exact (linearIndependent_iff_card_eq_finrank_span.1 wed_100)
  have hU : matrix_normalization_condition (1 : Matrix (Fin n) (Fin n) ℤ) :=
    ⟨fun i => Matrix.one_apply_eq i, fun i j hij => Matrix.one_apply_ne hij.ne⟩
  obtain ⟨e, he⟩ := lattice_bound_of_linear_independent ψ hψ v b' hb hlo_136 1 hU
  refine ⟨e, fun j => ?_⟩
  rw [he j]
  simp [Matrix.one_apply]

end w_arith.AllDegreesForm_1
