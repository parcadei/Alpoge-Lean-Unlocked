import P.PolynomialSizeBounds_M73592

namespace w_arith.ProjectiveHeights_1

open MvPolynomial NumberField Module Height V.SchemeSetting_1 V.EffectiveForm_1 HeightTransfer_1

def exceptional_tuples_or_log_height_bound (G : ℕ → ℕ) : Prop := ∀ (g t M N : ℕ) (π : Fin (N + 1) → Fin (M + 1)) (L : Type) [Field L] [CharZero L]
  (Y : Fin (M + 1) → L) (F : Type) [Field F] [NumberField F] (j : F →+* L) (y : Fin (N + 1) → F), M ≤ g → N ≤ g →
  t ≤ g → π 0 = 0 → Y 0 = 1 → j ∘ y = Y ∘ π →
  (∀ (K : Type) [Field K] [CharZero K] (Z : Fin (M + 1) → K), Specialises_1 Z Y →
    (∀ P, Bounded_1 g P → aeval Y P = 0 → aeval Z P = 0) → ∀ (X : EquivariantResidueModel N) (ι : X.K →+* K), ι ∘ X.x = Z ∘ π → t ≤ X.n →
      IsGeneralType_1 ℚ X.K X.n) →
  (∀ c : Fin t → Fin (N + 1), Exceptional_1 (G g) (y ∘ c)) ∨
    logHeight y ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def marked_label_condition : Prop := exceptional_tuples_or_log_height_bound fun g => ack 21 (g + 5)

end w_arith.ProjectiveHeights_1
