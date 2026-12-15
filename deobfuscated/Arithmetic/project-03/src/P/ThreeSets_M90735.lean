module
public import P.Prods_M81064
public import P.Tower_M26075

@[expose] public section

noncomputable section
namespace Corollaries_1.SumProduct_1.ExplicitConstantsForm_1
open Finset Module AbcStatement_1
open scoped Pointwise Classical

def SumProductWith_1 (N₀ : ℕ → ℕ → ℕ) : Prop := ∀ (d n : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
  ∀ (A B C : Finset F) (N : ℕ), A.Nonempty → B.Nonempty → C.Nonempty → (0 : F) ∉ A → (0 : F) ∉ C →
    #A ≤ N → #B ≤ N → #C ≤ N → N₀ d n ≤ N →
    (#A * #B : ℝ) * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) < #(A + B) ∨ (#A * #C : ℝ) * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) < #(A * C)

def ManyFoldWith_1 (c : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ h d n : ℕ, 2 ≤ h → ∀ (F : Type) [Field F] [NumberField F],
  finrank ℚ F ≤ d → ∀ A : Finset F, A.Nonempty →
    (#A : ℝ) ^ ((h : ℝ) - 1 / (n + 1)) ≤ c h d n * max (#(sums_1 h A) : ℝ) (#(prods_1 h A) : ℝ)

def ThreeSets_1 : Prop := SumProductWith_1 fun d n => tower_1 9 (10 ^ 9 * (n + 1) ^ 2 + d)

def ManyTerms_1 : Prop := ManyFoldWith_1 fun h d n => tower_1 9 (10 ^ 9 * h ^ 4 * (n + 1) ^ 2 + d + 1)

end Corollaries_1.SumProduct_1.ExplicitConstantsForm_1
