module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic

@[expose] public section

namespace ExtendedRiemannHypothesis_1

open NumberField

def dedekind_field_condition_4 : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L],
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      ∀ s : ℂ, 1 < s.re → dedekindZeta L s = f s * dedekindZeta K s

def dedekind_extension_condition_3 : Prop :=
  ∀ (M : Type) [Field M] [NumberField M] (K₁ K₂ : IntermediateField ℚ M),
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ s : ℂ, 1 < s.re →
      dedekindZeta ↥(K₁ ⊔ K₂) s * dedekindZeta ↥(K₁ ⊓ K₂) s =
        f s * (dedekindZeta ↥K₁ s * dedekindZeta ↥K₂ s)

end ExtendedRiemannHypothesis_1
