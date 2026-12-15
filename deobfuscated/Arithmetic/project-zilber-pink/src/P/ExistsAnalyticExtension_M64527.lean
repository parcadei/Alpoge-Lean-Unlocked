module

public import P.TensorGrowthSum_M00329
import P.ExistsBoundedGermFunctional_M78498

@[expose] public section

open Finset Filter Topology

namespace Ari_102

section
variable {P Z Ω : Type} [Fintype P] [DecidableEq P] [Nonempty P] [Fintype Z] [DecidableEq Z]
  [Fintype Ω] {F : MonotoneTensorFunctional P} {O : GrowthScale} {w : Ω → ℝ} {σ : Ω → Z → P} {X : P → Type}
  [∀ p, Fintype (X p)]
  {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → P ⊕ Z → Type} [∀ i v, Fintype (W i v)]

end

theorem MonotoneTensorFunctional.exists_analytic_extension_1 {P Z Ω : Type} [Fintype Ω] (F : MonotoneTensorFunctional P) (O : GrowthScale)
    (hF : F.dist_le_of_observable_family_close O) (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (σ : Ω → Z → P) :
    ∃ G : MonotoneTensorFunctional (P ⊕ Z), G.dist_le_of_observable_family_close O ∧ G.exi_108 Sum.inl = F ∧
      ∀ x : IsCompatibleSplitIndex (P ⊕ Z), G.val x ≤ ∑ ω, w ω * (F.exi_108 (Sum.elim id (σ ω))).val x := by
  rcases isEmpty_or_nonempty P with hP | hP
  · obtain ⟨G, hG, h1, h2⟩ := bombieri_lang_height_hypothesis.exists_dominated_extension F σ hw1
    exact ⟨G, hG O hF, h1, h2⟩
  · have h𝒞 : bombieri_lang_height_hypothesis.TensorFunctionalClosure w fun H => H.dist_le_of_observable_family_close O :=
      ⟨fun f h => h.exi_108 f,
        fun F' σ' hF' => FiniteIntegralSum.ResidueDerivationData.exists_extension_le_projection_coloring ⟨O, F', w, σ', hF', hw, hw1⟩⟩
    obtain ⟨G, hG, h1, h2⟩ := h𝒞.exists_bounded_tensor_extension F σ hF
    exact ⟨G, hG O fun _ h => h, h1, h2⟩

end Ari_102
