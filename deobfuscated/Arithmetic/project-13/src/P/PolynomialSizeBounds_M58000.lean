import P.ProjectivePointFieldCondition_M65388
import P.ProjectiveImageCriterion_M02031
import P.InvariantSiegelFamily_M82205
import P.CommonFormallyEtaleHypersurfaceChart_M47699
import P.EtaleSolutionCombinedBound_M98778

section

noncomputable section
namespace w_arith.V.EffectiveForm_1
open AbcStatement_1 NumberField Height MvPolynomial Module
open w_arith.exists_symplectic_action_with_shift.Core (ProjectiveImageCriterion)

def projective_coset_condition (g : ℕ) {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s : ℕ}
    (𝓜 : ProjectiveImageCriterion γ s Φ B) : Prop :=
  s + Fintype.card γ + Fintype.card Φ + Fintype.card B ≤ g ∧ Bounded_1 g 𝓜.dl ∧ height_polynomial_bound g 𝓜.W ∧
    (∀ f, height_polynomial_bound g (𝓜.el f)) ∧ ∀ β, Bounded_1 g (𝓜.P β)

structure RationalShadowApproximation (σ : Type) : Type 1 where
  γ : Type
  [fintype : Fintype γ]
  U : Finset γ
  H : γ → MvPolynomial γ ℤ
  T : Finset σ
  R : σ → MvPolynomial (γ ⊕ σ) ℤ

attribute [instance] RationalShadowApproximation.fintype

def RationalShadowApproximation.Pol_100 {σ : Type} (S : RationalShadowApproximation σ) (g : ℕ) : Prop :=
  Fintype.card S.γ ≤ g ∧ (∀ j, Bounded_1 g (S.H j)) ∧ ∀ i, Bounded_1 g (S.R i)

def RationalShadowApproximation.exists_embedding_transcendental_image {σ F : Type} (S : RationalShadowApproximation σ) (c : S.γ → F) (t : σ → F) : S.U ⊕ S.T → F :=
  Sum.elim (fun j => c j) fun i => t i

def quot_of_size_height_bound (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (F ι : Type) [Field F] [NumberField F] [Fintype ι]
    (w : ι → F) (x : F),
  Quo_100 g w x → ht x ≤ G g * (1 + ∑ l, ht (w l))

end w_arith.V.EffectiveForm_1
