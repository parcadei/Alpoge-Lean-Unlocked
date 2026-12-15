import P.Value_M32958

namespace ArithmeticLattices

open NumberField Module

abbrev effective_faltings_data := ∀ {n}, (Fin n → Matrix (Fin n) (Fin n) ℤ) → (Fin n → ℚ) → ℕ → Finset (Sea_100 (Fin n → ℚ))

def effective_faltings_data_condition (Φ : effective_faltings_data) : Prop := ∃ F : (ℕ × List (List (List ℤ))) × List ℚ × ℕ → List (Sea_100 (List ℚ)),
  Computable F ∧ ∀ n T δ b x, x ∈ F ((n, .ofFn fun i => .ofFn fun j => .ofFn (T i j)), .ofFn δ, b) ↔
    ∃ y ∈ Φ (n := n) T δ b, (y.1.map .ofFn, y.2.map (·.map (Prod.map .ofFn id))) = x

def matrix_height_condition_1 (Φ : effective_faltings_data) : Prop := ∀ (K : Ground_1) n (β : Basis (Fin n) ℚ K) T (δ : 𝓞 K) b, integral_structure_matrices β T → δ ≠ 0 →
  (∀ x ∈ Φ T (β.equivFun δ) b, (∃ A : AbelianVariety_1 K, CompatiblePolynomialPresentation (β.equivFun.symm ·) x A) ∧
    ∀ A : AbelianVariety_1 K, CompatiblePolynomialPresentation (β.equivFun.symm ·) x A → A.ThetaValueCompatibility b δ ∧
      ∀ B : AbelianVariety_1 K, CategoryTheory.Iso B.toGrp A.toGrp → CompatiblePolynomialPresentation (β.equivFun.symm ·) x B) ∧
    ∀ A : AbelianVariety_1 K, A.ThetaValueCompatibility b δ → ∃! x, x ∈ Φ T (β.equivFun δ) b ∧ CompatiblePolynomialPresentation (β.equivFun.symm ·) x A

end ArithmeticLattices
