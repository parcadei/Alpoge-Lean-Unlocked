import P.ExistsChartForParameterFiber_M53953
import P.ResidueCongrMul_M67842

noncomputable section

namespace w_arith.ExtensionMatrices
namespace subfield_condition

open MvPolynomial Matrix w_arith.V w_arith.V.EffectiveForm_1 w_arith.Variants_1.residue_model_polynomial_vector_condition.Field.SiegelGeneratorStep

theorem integral_subset_monomials_matrix_transform {ι F : Type} [Fintype ι] [Field F] {n g g₀ e e₀ : ℕ} {x : ι → F}
    {v : Fin 0 ⊕ Fin n → ι → F} (M : Matrix (Fin n) (Fin n) F) (hM : M.det ≠ 0) (h : IntegralSubsetMonomials g₀ e₀ x v)
    (hg : g ≤ g₀) (he : e₀ ≤ e) : IntegralSubsetMonomials g e x fun a l => ∑ b, M a b * v (.inr b) l := by
  intro k hk T
  rcases h k (hk.trans hg) T with hE | hL
  · obtain ⟨H, hH, hb, hz⟩ := hE
    exact Or.inl ⟨H, hH, EffectiveHeightBounds.Moc_101.height_discriminant_specialization_criterion.polynomial_bounded_mono_2 he hb, hz⟩
  right
  let f : (Fin 0 ⊕ Fin n → F) →ₗ[F] (Fin n → F) := M.mulVecLin ∘ₗ LinearMap.funLeft F F Sum.inr
  have hinj : Function.Injective f := by
    intro w w' hw
    have h0 : M *ᵥ (w ∘ Sum.inr - w' ∘ Sum.inr) = 0 := by
      rw [Matrix.mulVec_sub]
      exact sub_eq_zero.2 hw
    have h1 : w ∘ Sum.inr - w' ∘ Sum.inr = 0 := by
      by_contra eva_108
      exact hM (Matrix.exists_mulVec_eq_zero_iff.1 ⟨_, eva_108, h0⟩)
    funext i
    rcases i with i | i
    · exact i.elim0
    · exact sub_eq_zero.1 (congrFun h1 i)
  convert hL.map' f (LinearMap.ker_eq_bot.2 hinj) using 1
  funext t a
  simp [f, Matrix.mulVec, dotProduct, LinearMap.funLeft]


end subfield_condition
end w_arith.ExtensionMatrices
