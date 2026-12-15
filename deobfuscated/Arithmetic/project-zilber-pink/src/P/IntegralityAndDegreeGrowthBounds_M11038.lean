import P.NormKroneckerEqMul_M76228

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods
open finite_scale_index

variable {n : ℕ} (L : IntegralLieBracket n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))

def bounded_family_complexity (C : ℕ) (𝒲 : Set (Set (Fin n → ℝ))) : Prop :=
  𝒲.Finite ∧ 𝒲.ncard ≤ C ∧ ∀ W ∈ 𝒲, ∃ Z, CutOutInWeight_1 L J₀ Γ C Z ∧ ValuationExtensionWithFrame L J₀ Γ W Z

def zilber_pink_bound (C : ℕ → ℕ) : Prop := ∀ δ V, CutOutInWeight_1 L J₀ Γ δ V →
  bounded_family_complexity L J₀ Γ (C δ) {Q | Maximal (fun S => dyadic_derivation_condition L J₀ Γ S ∧ S ⊆ V) Q} ∧
  ∀ S, matrix_domain_condition L J₀ Γ V → IsLeast {S | dyadic_derivation_condition L J₀ Γ S ∧ V ⊆ S} S →
    (∃ 𝒲, bounded_family_complexity L J₀ Γ (C δ) 𝒲 ∧ (∀ W ∈ 𝒲, W ⊂ V) ∧ ∀ T, dyadic_derivation_condition L J₀ Γ T →
      dim L J₀ Γ V + dim L J₀ Γ T < dim L J₀ Γ S → V ∩ T ⊆ ⋃₀ 𝒲) ∧
    (dim L J₀ Γ V = 1 → ∃ F : Finset (Fin n → ℝ), F.card ≤ C δ ∧ ∀ T, dyadic_derivation_condition L J₀ Γ T →
      dim L J₀ Γ T + 2 ≤ dim L J₀ Γ S → ∀ J ∈ V ∩ T, ∃ γ ∈ Γ, arithmeticAction_1 γ J ∈ F)

def IntegralityAndDegreeGrowthBounds : Prop := ∀ (n : ℕ) (L : IntegralLieBracket n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)) (s : ℕ),
  J₀ ∈ homogeneous_system_of_integral_extension L → projective_point_field_condition L s → sta_100 L J₀ Γ s → zilber_pink_bound L J₀ Γ fun δ => ack 22 (δ + s + 1)

end PolynomialMethods
