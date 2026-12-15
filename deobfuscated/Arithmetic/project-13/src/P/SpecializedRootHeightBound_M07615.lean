import P.Core_M72980

section

noncomputable section
namespace w_arith.V.EffectiveForm_1.Lang_1
open AbcStatement_1 NumberField Height MvPolynomial Module

variable (G : ℕ → ℕ)

def specialized_root_height_bound : Prop := ∀ (g : ℕ) (F τ : Type) [Field F] [NumberField F] [Fintype τ]
    (w : τ → F) (x : F)
  (R : Polynomial (MvPolynomial τ ℤ)), height_polynomial_bound g R → (∃ k, aeval w (R.coeff k) ≠ 0) →
    R.eval₂ (aeval w).toRingHom x = 0 → ht x ≤ G g * (1 + ∑ l, ht (w l))

def number_field_extension_condition_47 : Prop := ∀ G G', Lift G G' → quot_of_size_height_bound G → specialized_root_height_bound G'

end w_arith.V.EffectiveForm_1.Lang_1
