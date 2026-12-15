import P.SumSqNormInnerMatrixMulVecEq_M26794

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.valued_extension_condition

open Module NumberField DynamicalSetting_1
open scoped Classical

namespace absolute_value_bound_on_finset

theorem sum_infinite_places_eq_sum_embeddings_1 (K : Type) [Field K] [NumberField K] (g : InfinitePlace K → ℝ) :
    ∑ w : InfinitePlace K, (w.mult : ℝ) * g w =
      ∑ σ : K →+* ℂ, g (InfinitePlace.mk σ) := by
  rw [← Finset.univ.sum_fiberwise (fun σ : K →+* ℂ => InfinitePlace.mk σ)]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => g w) (fun σ hσ => by
    rw [(Finset.mem_filter.mp hσ).2]), Finset.sum_const, InfinitePlace.card_filter_mk_eq,
    nsmul_eq_mul]

def embedding_extension_equiv (F E : Type) [Field F] [Field E] [Algebra F E] (τ : F →+* ℂ) :
    letI := τ.toAlgebra
    (E →ₐ[F] ℂ) ≃ {σ : E →+* ℂ // σ.comp (algebraMap F E) = τ} :=
  letI := τ.toAlgebra
  { toFun := fun f => ⟨f.toRingHom, by
      ext x
      exact f.commutes x⟩
    invFun := fun σ =>
      { σ.1 with
        commutes' := fun x => by
          exact congrArg (fun h : F →+* ℂ => h x) σ.2 }
    left_inv := fun f => by ext; rfl
    right_inv := fun σ => by ext; rfl }

theorem card_embedding_extensions_eq_finrank_2 (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] (τ : F →+* ℂ) :
    (Finset.univ.filter fun σ : E →+* ℂ => σ.comp (algebraMap F E) = τ).card =
      Module.finrank F E := by
  let _ := τ.toAlgebra
  have : FiniteDimensional F E := Module.Finite.of_restrictScalars_finite ℚ F E
  rw [← Fintype.card_subtype, ← Fintype.card_congr (embedding_extension_equiv F E τ)]
  exact AlgHom.card F E ℂ

end absolute_value_bound_on_finset

theorem absolute_value_bound_on_finset : factorial_number_field_height_bound := by
  intro F E _ _ _ _ _ φ
  rw [absolute_value_bound_on_finset.sum_infinite_places_eq_sum_embeddings_1 E, absolute_value_bound_on_finset.sum_infinite_places_eq_sum_embeddings_1 F, Finset.mul_sum]
  simp_rw [InfinitePlace.comap_mk]
  rw [← Finset.univ.sum_fiberwise (fun σ : E →+* ℂ => σ.comp (algebraMap F E))]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => φ (InfinitePlace.mk τ)) (fun σ hσ => by
    rw [(Finset.mem_filter.mp hσ).2]), Finset.sum_const, absolute_value_bound_on_finset.card_embedding_extensions_eq_finrank_2, nsmul_eq_mul]

end w_arith.ValuedFieldExtensions_5.valued_extension_condition
