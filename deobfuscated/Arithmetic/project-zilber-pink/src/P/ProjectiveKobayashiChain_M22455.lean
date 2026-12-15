module
public import P.RationalUltrascale_M24752

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def galois_word (R : ℕ) (τ₀ τ₁ : L ≃ₐ[ℚ] L) (r : ℕ) : L ≃ₐ[ℚ] L := if r + 1 = R then τ₀ else τ₁

structure ProjectiveKobayashiChain (g : FiniteSetWithZeroAndFinset) (n R : ℕ) (τ₀ τ₁ : L ≃ₐ[ℚ] L) (ϑ : ℝ) where
  S : ℕ → (L ≃ₐ[ℚ] L) → ValuativeRankOneBounds g
  l : ℕ → ℕ
  Lw : ℕ → ℕ
  residue_field_map_factorization_1 : ∀ r τ' i, (S r τ').φ i = 1
  valuation_eval_le_one : ∀ r τ' i, (S r τ').f i ≤ n
  eq_zero_of_ne_nonzero : ∀ τ' i, (S 0 τ').f i = 0
  weight_sequence_bounds : ∀ r < R, Real.exp ((Lw r : ℝ) * g.η) ≤ ϑ
  siegel_generator_step_pow : ∀ r < R, ∀ i, (S (r + 1) (galois_word R τ₀ τ₁ r)).f i =
    (S r (galois_word R τ₀ τ₁ r)).f i + if l r ≤ i ∧ i < l r + Lw r then 1 else 0
  integer_data_eq_1 : ∀ r < R, ∀ τ', τ' ≠ galois_word R τ₀ τ₁ r → (S (r + 1) τ').f = (S r τ').f

def ProjectiveKobayashiChain.mono {g : FiniteSetWithZeroAndFinset} {n R : ℕ} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {ϑ h_loc_19482 : ℝ} (C : ProjectiveKobayashiChain g n R τ₀ τ₁ ϑ) (h : ϑ ≤ h_loc_19482) :
    ProjectiveKobayashiChain g n R τ₀ τ₁ h_loc_19482 :=
  { C with weight_sequence_bounds := fun r hr => (C.weight_sequence_bounds r hr).trans h }

end com_125.Field.Quantitative_1
