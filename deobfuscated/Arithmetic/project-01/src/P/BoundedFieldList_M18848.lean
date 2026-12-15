import P.IntermediateFieldListBound_M58520
import P.LatticeMatrixCondition_M54520

namespace NumberFieldEmbeddings_1

open Matrix Eff_100 NumberField IntermediateField

def bounded_field_list_1 (R : (Alg_100 × Alg_100) × ℕ → List intermediate_field_type) (b : ℕ) : Prop := intermediate_field_list_bound R b ∧
  ∀ (α δ : Alg_100) [NumberField ℚ⟮α⟯], Module.finrank ℚ ℚ⟮α⟯ ≤ b → δ ∈ ℚ⟮α⟯ → δ ≠ 0 → IsIntegral ℤ δ →
    (R ((α, δ), b)).Pairwise fun x y => ∀ A B : Abe_100 ℚ⟮α⟯, CompatiblePolynomialPresentation x A → CompatiblePolynomialPresentation y B → ¬ Isomorphic_1 A B

def number_field_extension_condition_138 : Prop := ∀ [Primcodable Alg_100], algebraic_numbers_coding_condition →
  (NumberFieldPolynomials_2.ValuationIntegralityCriterion → ∀ b, ∃ R, Computable R ∧ bounded_field_list_1 R b) ∧
    (NumberFieldPolynomials_2.number_field_polynomial_condition_19 → ∃ R, Computable R ∧ ∀ b, bounded_field_list_1 R b)

variable (β : ℕ → ℕ)

def intermediate_field_condition_44 : Prop := ∃ H : ℕ → ℕ → ℕ, Computable₂ H ∧ ∀ n k, uniformization_principle (β n) n fun {K A e g} F =>
  ∀ (B : Abe_100 K) (F' : Com_100 B e g) χ E E', equivariant_character_condition χ → IsPolarizationOfExponent F.complex E k.factorial →
    IsPolarizationOfExponent F'.complex E' k.factorial → (∀ s, integral_matrix_pair_condition (F.law s) (χ s) E E) →
    (∀ s, integral_matrix_pair_condition (F'.law s) (χ s) E' E') → Isomorphic_1 A B → ∃ a : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℤ, IsUnit a ∧
      matrix_correspondence F.complex F'.complex a ∧ (∀ s, mat_104 (F.law s) (F'.law s) a a) ∧
        (F.complexᵀ * (H n k • E - aᵀ * E' * a).map ((↑) : ℤ → ℝ)).PosSemidef

def algebraic_number_coding_condition [Primcodable Alg_100] : Prop := ∃ T : (Alg_100 × ℕ) × intermediate_field_type × intermediate_field_type → Bool, Computable T ∧
  ∀ (α : Alg_100) (n : ℕ) [NumberField ℚ⟮α⟯] x y (A B : Abe_100 ℚ⟮α⟯), 2 ≤ n → Module.finrank ℚ ℚ⟮α⟯ ≤ min (β n) n →
    (discr ℚ⟮α⟯).natAbs ≤ n → abelian_variety_bound (β n) n A → abelian_variety_bound (β n) n B → CompatiblePolynomialPresentation x A → CompatiblePolynomialPresentation y B →
      (T ((α, n), x, y) = true ↔ Isomorphic_1 A B)

end NumberFieldEmbeddings_1
